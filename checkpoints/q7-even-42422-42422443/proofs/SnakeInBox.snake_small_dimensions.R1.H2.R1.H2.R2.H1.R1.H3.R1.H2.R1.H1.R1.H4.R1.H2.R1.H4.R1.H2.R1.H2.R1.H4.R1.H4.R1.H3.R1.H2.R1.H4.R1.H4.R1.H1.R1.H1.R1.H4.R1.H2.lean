import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s33012 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13691543619) (lf 114359142121492) (lf 57349)) (node (lf 12282290311) (lf 83570400428056) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644899552838074382) (lf 801715506838388744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712130745) (lf 129756332286060) (lf 16712130745) (lf 16712130745))) (node (node (lf 83572078723204) (lf 963869287243235380) (lf 6936741474914936373286) (lf 83572078723204)) (node (lf 1482805) (lf 963883575726948398) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 1004400583371014164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067521) (lf 6936741458422261956616) (lf 8658067521) (lf 8658067521))) (node (node (lf 99516071190661) (lf 981897979403911246) (lf 1044949474705473586) (lf 99516071190661)) (node (lf 136901614297241) (lf 9298167918430513791028) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906676933) (lf 882796792805621798) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 7453151215494289850380) (lf 3326251) (lf 3326251))) (node (node (lf 6241624077) (lf 1135009369000722448) (lf 1044938474623041596) (lf 6241624077)) (node (lf 13758931077) (lf 1117015860944044096) (lf 13758931077) (lf 13758931077)) (node (lf 1657395039200723052) (lf 891820484734795844) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293523) (lf 1062926485121892364) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1204359) (lf 113260637044752) (lf 93464662720548) (lf 1204359)) (node (lf 10994520702000933650442) (lf 9298122867041077215256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15034097870) (lf 945830694914506760) (lf 15034097870) (lf 15034097870)) (node (lf 16846315739) (lf 129757338239064) (lf 16846315739) (lf 16846315739))) (node (node (lf 7453250302387237781643) (lf 100066497396790) (lf 1062940778773053478) (lf 7453250302387237781643)) (node (lf 12685058227) (lf 1135030259721961518) (lf 12685058227) (lf 12685058227)) (node (lf 778319) (lf 122609506353172) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 801715506637062152) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 123156241973344) (lf 7748515317645549535288) (lf 12282159251)) (node (lf 138001394393267) (lf 1008918478931623990) (lf 138001394393267) (lf 138001394393267)) (node (lf 15503777959) (lf 122606955724842) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 76971719819276) (lf 3424567) (lf 3424567))) (node (node (lf 1319067) (lf 1008923970718318608) (lf 945863679793578052) (lf 1319067)) (node (lf 7047159879) (lf 123158993436768) (lf 7047159879) (lf 7047159879)) (node (lf 16846315731) (lf 122608700588100) (lf 16846315731) (lf 16846315731)) (node (lf 3514795) (lf 7231871355800711905300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 963859940656201752) (lf 1062950674377408548) (lf 4630618117)) (node (lf 15906349197) (lf 1008905279020367918) (lf 15906349197) (lf 15906349197)) (node (lf 1728661) (lf 860280996711710732) (lf 1728661) (lf 1728661)) (node (lf 17249050813) (lf 7305541231908302716936) (lf 17249050813) (lf 17249050813))) (node (node (lf 13892706439) (lf 963872585778118714) (lf 8560172049193664806954) (lf 13892706439)) (node (lf 65424633159703) (lf 837768494254080052) (lf 65424633159703) (lf 65424633159703)) (node (lf 942181) (lf 105015708942372) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 8560136001704948105224) (lf 3522833) (lf 3522833))) (node (node (lf 84122774184073) (lf 963853888912556048) (lf 8707809059874974351416) (lf 84122774184073)) (node (lf 68723839311925) (lf 102262098100282) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906726059) (lf 122607492595762) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 7748461250260765179916) (lf 3473729) (lf 3473729))) (node (node (lf 270361) (lf 83570400280600) (lf 1062958370959065158) (lf 270361)) (node (lf 120410416455883) (lf 981902374027870294) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980418741) (lf 122608834773062) (lf 16980418741) (lf 16980418741)) (node (lf 3457393) (lf 801722103706828820) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4765048839) (lf 119857706909742) (lf 108857825738788) (lf 4765048839)) (node (lf 92487031319406406334308386) (lf 102262098051118) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951382) (lf 105012756414476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105567) (lf 666607517815701512) (lf 2105567) (lf 2105567))) (node (node (lf 10403094675) (lf 123156241842240) (lf 936852088531943474) (lf 10403094675)) (node (lf 66524279136309) (lf 1135019268364009524) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925315) (lf 12818513956) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 909801897694150664) (lf 3178789) (lf 3178789))) (node (node (lf 483355) (lf 136347495284752) (lf 7748524327043827548220) (lf 483355)) (node (lf 11806208975238779568160) (lf 13691125824) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 139104127590605) (lf 122607895248952) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162443) (lf 882782498953134092) (lf 3162443) (lf 3162443))) (node (node (lf 417827) (lf 918834389742698520) (lf 417827) (lf 417827)) (node (lf 130305886871693) (lf 107764958093380) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880279) (lf 122609103241290) (lf 16577880279) (lf 16577880279)) (node (lf 3391869) (lf 846758099712180244) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 90119) (lf 83565232717840) (lf 1044916484390453268) (lf 90119)) (node (lf 1368201) (lf 981896879154085912) (lf 1368201) (lf 1368201)) (node (lf 114912858267791) (lf 882780300131205128) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153058410315186360) (lf 115455097012306) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2885804043) (lf 1008905283517022260) (lf 828753596807315494) (lf 2885804043)) (node (lf 33538661834789) (lf 1117005965339246638) (lf 33538661834789) (lf 33538661834789)) (node (lf 1126021967331868826) (lf 882786895388991508) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8657969249) (lf 936842190108573704) (lf 8657969249) (lf 8657969249))) (node (node (lf 810731505810817156) (lf 1008923975214694486) (lf 1044932977064902706) (lf 810731505810817156)) (node (lf 16711622809) (lf 837769590544482358) (lf 16711622809) (lf 16711622809)) (node (lf 7047274535) (lf 945860936248999974) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 666609716838957068) (lf 3506479) (lf 3506479))) (node (node (lf 10478164998020239884300) (lf 123151745286160) (lf 891820484265033796) (lf 10478164998020239884300)) (node (lf 98531217821735768159698950) (lf 1135043453861691456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986896979) (lf 1004413780731969604) (lf 7986896979) (lf 7986896979)) (node (lf 3473751) (lf 828743699055018004) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1335435) (lf 10939662352) (lf 891810587452260388) (lf 1335435)) (node (lf 12550758539) (lf 9298140881439586730008) (lf 12550758539) (lf 12550758539)) (node (lf 12470404365078690807826) (lf 105012488011784) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846119099) (lf 129755190755420) (lf 16846119099) (lf 16846119099))) (node (node (lf 1206973497100812292) (lf 927841589735833654) (lf 7231952432688632627242) (lf 1206973497100812292)) (node (lf 12685058197) (lf 6863008549512073887796) (lf 12685058197) (lf 12685058197)) (node (lf 1827023) (lf 122605479329812) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 7305739390291907379208) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 1135030262339436640) (lf 8707746009480191049784) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 9150512902146787754038) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196226605860044900) (lf 846774592856358962) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277113) (lf 6936723446222775697420) (lf 3277113) (lf 3277113))) (node (node (lf 1826977) (lf 1135026961187029008) (lf 1044942872669519940) (lf 1826977)) (node (lf 5973254153) (lf 138552156323952) (lf 5973254153) (lf 5973254153)) (node (lf 2040051) (lf 1062957277017636932) (lf 2040051) (lf 2040051)) (node (lf 3228003) (lf 6936741465019331723284) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9463472261) (lf 89620399128600) (lf 103360267517988) (lf 9463472261)) (node (lf 61026049810447) (lf 100059853537326) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106587207) (lf 1004403881369075724) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056887) (lf 630578720796672008) (lf 1056887) (lf 1056887))) (node (node (lf 1224996691971784716) (lf 1008913531397734458) (lf 909820589123387434) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 927840484519837748) (lf 135802102669491) (lf 135802102669491)) (node (lf 942147) (lf 107758515421220) (lf 942147) (lf 942147)) (node (lf 3375385) (lf 936856483759947784) (lf 3375385) (lf 3375385))) (node (node (lf 101715631349909) (lf 1116976278524854288) (lf 1044936275599786040) (lf 101715631349909)) (node (lf 12685107381) (lf 112162669199418) (lf 12685107381) (lf 12685107381)) (node (lf 16846250155) (lf 1044957721042681906) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 8707691942095406694412) (lf 3178821) (lf 3178821))) (node (node (lf 2214797329) (lf 6862999526919656341528) (lf 111056849141834) (lf 2214797329)) (node (lf 120410282221707) (lf 9150593984532266614870) (lf 120410282221707) (lf 120410282221707)) (node (lf 2023543) (lf 1044943978019749958) (lf 2023543) (lf 2023543)) (node (lf 3506547) (lf 7231952420594004721684) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13355786375) (lf 136350381572142) (lf 1044946171204288548) (lf 13355786375)) (node (lf 102816619602099) (lf 113254932676654) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769431) (lf 76972190040076) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056415) (lf 846751500763168776) (lf 2056415) (lf 2056415))) (node (node (lf 14161207443) (lf 136347495432227) (lf 8707709977384637136946) (lf 14161207443)) (node (lf 35737953542169) (lf 9150512901047276126260) (lf 35737953542169) (lf 35737953542169)) (node (lf 8929278100447367282850) (lf 6376095780) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 74772965425160) (lf 3309861) (lf 3309861))) (node (node (lf 6107389979) (lf 98960341893136) (lf 8707755018878469062716) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 981897974504865856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1135037413930598604) (lf 882810542942093372) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293515) (lf 891789697939456012) (lf 3293515) (lf 3293515))) (node (node (lf 1315079680977813508) (lf 819738702581776408) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 130305886822541) (lf 630578720997998600) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577650871) (lf 1062972121162809418) (lf 16577650871) (lf 16577650871)) (node (lf 3539325) (lf 7305793440084505690132) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 98966985670672) (lf 8707908119275567382548) (lf 548875)) (node (lf 1515657) (lf 1135019266484961304) (lf 1515657) (lf 1515657)) (node (lf 8191291231262545068174) (lf 1004411577682149384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389615675) (lf 12818546776) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403029131) (lf 1116991671687872547) (lf 936852087726637094) (lf 10403029131)) (node (lf 33538930286613) (lf 1117010363385823278) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510321755) (lf 891817739512496148) (lf 6510321755) (lf 6510321755)) (node (lf 17249050849) (lf 6789203534629336137736) (lf 17249050849) (lf 17249050849))) (node (node (lf 3691175955) (lf 1135024764781297750) (lf 936852088934596664) (lf 3691175955)) (node (lf 67624059232307) (lf 927841584031465526) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040927463) (lf 105014501277734) (lf 16040927463) (lf 16040927463)) (node (lf 3227955) (lf 765688905285795852) (lf 3227955) (lf 3227955))) (node (node (lf 778273) (lf 117661435084816) (lf 909834882774548548) (lf 778273)) (node (lf 1035945575865442498) (lf 981902380201885782) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7718199347) (lf 945863686705791044) (lf 7718199347) (lf 7718199347)) (node (lf 3490139) (lf 909808493555646484) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 819744752580083736) (lf 1062947375842476068) (lf 7158066364012550996100)) (node (lf 1548459) (lf 1116976278525575192) (lf 1548459) (lf 1548459)) (node (lf 16309215443) (lf 1044957718224109576) (lf 16309215443) (lf 16309215443)) (node (lf 68727732019261) (lf 1062977062656868447) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1140973579) (lf 1008906383028650038) (lf 7231970447087142141994) (lf 1140973579)) (node (lf 31339772796951) (lf 7896026217641687826484) (lf 31339772796951) (lf 31339772796951)) (node (lf 12987084341976450662432) (lf 1044916484390510612) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3244301) (lf 828737104401334280) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846101) (lf 1135043456478969976) (lf 909828285704781880) (lf 48932092846101)) (node (lf 1548349) (lf 9150566945342316298294) (lf 1548349) (lf 1548349)) (node (lf 1925227) (lf 891817741525762098) (lf 1925227) (lf 1925227)) (node (lf 3473723) (lf 936846588423585804) (lf 3473723) (lf 3473723))) (node (node (lf 1826971) (lf 810731499300438040) (lf 8707908145663846449220) (lf 1826971)) (node (lf 1477237858288304136) (lf 963883577471844430) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1990837) (lf 909835982755938374) (lf 1990837) (lf 1990837)) (node (lf 3178861) (lf 765693306687799316) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13221601413) (lf 98966985670702) (lf 909834881834975268) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 100063074762798) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426781003847) (lf 891817738975625228) (lf 65426781003847) (lf 65426781003847)) (node (lf 1007727) (lf 6567707497755597504520) (lf 1007727) (lf 1007727))) (node (node (lf 1543675923) (lf 13691543616) (lf 6936804531906789441586) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 98963563216948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990885) (lf 122608834625572) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 8560172030501967134728) (lf 3473693) (lf 3473693))) (node (node (lf 720660063086346376) (lf 102258474074128) (lf 936856487249608764) (lf 720660063086346376)) (node (lf 138551150198964) (lf 8265105217603160948794) (lf 138551150198964) (lf 138551150198964)) (node (lf 68727060930667) (lf 882810542673657912) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 7748479264659274694668) (lf 3342661) (lf 3342661))) (node (node (lf 6509830161) (lf 7896017195049270280216) (lf 127557308317784) (lf 6509830161)) (node (lf 8634004080183119200394) (lf 9150593986731289870426) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896951) (lf 1062972120894373958) (lf 7986896951) (lf 7986896951)) (node (lf 3424633) (lf 828743701202665492) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7305658333200028598407) (lf 837768497676632116) (lf 115454627168292) (lf 7305658333200028598407)) (node (lf 133603213615283) (lf 7516717102) (lf 133603213615283) (lf 133603213615283)) (node (lf 66526426882073) (lf 1062926485121916940) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023615) (lf 114358336389128) (lf 2023615) (lf 2023615))) (node (node (lf 7748434236364146507923) (lf 138549404860480) (lf 882803389674061874) (lf 7748434236364146507923)) (node (lf 11511056563710617616408) (lf 9150548929844295155764) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 7047258149) (lf 127558314950692) (lf 7047258149) (lf 7047258149)) (node (lf 3227943) (lf 1062924286098636808) (lf 3227943) (lf 3227943))) (node (node (lf 14698111115) (lf 1008905279020367888) (lf 8560199080687033729084) (lf 14698111115)) (node (lf 680003) (lf 1008923970718318656) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 114362028621884) (lf 7449731119) (lf 7449731119)) (node (lf 3440975) (lf 945870280353005580) (lf 3440975) (lf 3440975))) (node (node (lf 10773348927598900822020) (lf 918836588765986840) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062963875027697804) (lf 1004384089891045384) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 66527500640313) (lf 13959422040) (lf 66527500640313) (lf 66527500640313)) (node (lf 3441023) (lf 882786896999645204) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 10939269136) (lf 91265370996772) (lf 1204357)) (node (lf 127555698213000) (lf 8043744270026546003992) (lf 127555698213000) (lf 127555698213000)) (node (lf 123709085573325) (lf 114362028195848) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980599027) (lf 127550328922200) (lf 16980599027) (lf 16980599027))) (node (node (lf 13624270987) (lf 1135006070465789987) (lf 882796792335859750) (lf 13624270987)) (node (lf 103916265447603) (lf 1117012562409111598) (lf 103916265447603) (lf 103916265447603)) (node (lf 1826911) (lf 909808494965243924) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 7453286321284087955464) (lf 3187075) (lf 3187075))) (node (node (lf 10268893331) (lf 119857707090010) (lf 8560136028093227171896) (lf 10268893331)) (node (lf 94905178124558541550665754) (lf 1116992771199598646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911047) (lf 882798991828877354) (lf 16040911047) (lf 16040911047)) (node (lf 3375413) (lf 891789696731217932) (lf 3375413) (lf 3375413))) (node (node (lf 188431) (lf 138552156323856) (lf 114362363347012) (lf 188431)) (node (lf 8486466157489704943750) (lf 1008926176989413466) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990867) (lf 107758515585092) (lf 1990867) (lf 1990867)) (node (lf 3408225) (lf 81370034765844) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483101701) (lf 83567380529176) (lf 114361557778468) (lf 2483101701)) (node (lf 15906201741) (lf 837768490630152238) (lf 15906201741) (lf 15906201741)) (node (lf 16309182611) (lf 666609717040283660) (lf 16309182611) (lf 16309182611)) (node (lf 114852675792889672121417788) (lf 6567671468958578475016) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154239499) (lf 102265520652346) (lf 7305793452179133595690) (lf 3154239499)) (node (lf 65424767508503) (lf 9297978767246163886132) (lf 65424767508503) (lf 65424767508503)) (node (lf 140752589668512) (lf 1062972117538930708) (lf 140752589668512) (lf 140752589668512)) (node (lf 3408145) (lf 7305757404690416893960) (lf 3408145) (lf 3408145))) (node (node (lf 84628054252200188107210772) (lf 837753097467133968) (lf 114361558040632) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 9298276005921082507318) (lf 4094124085) (lf 4094124085)) (node (lf 7181262891) (lf 122609506598962) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 7231952416195958210572) (lf 3350935) (lf 3350935))) (node (node (lf 1564815) (lf 927825091356901400) (lf 1044949476047650886) (lf 1564815)) (node (lf 12175256455500754599946) (lf 981897975981359182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040037) (lf 122609506762822) (lf 2040037) (lf 2040037)) (node (lf 3285391) (lf 7305712375291212873748) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 13086752814) (lf 1062957271447273508) (lf 2617319431)) (node (lf 63225878454323) (lf 112162668757038) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116164807) (lf 909804096918732812) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138689183988937637950) (lf 7305577260705321746440) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3422740499) (lf 117658683621440) (lf 8560118010396182773810) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 981896881033134132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 13959421988) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 891787499184635912) (lf 3408159) (lf 3408159))) (node (node (lf 828750302635262088) (lf 117653515911184) (lf 8560172059089269456956) (lf 828750302635262088)) (node (lf 516151) (lf 9298276008120105762874) (lf 516151) (lf 516151)) (node (lf 1639378441399517284) (lf 1004413779926663224) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342663) (lf 8707709956493916209164) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 9150395792063801491480) (lf 129749620588632) (lf 1335331)) (node (lf 130306155323595) (lf 1117015860944175200) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712130803) (lf 111063492919370) (lf 16712130803) (lf 16712130803)) (node (lf 3539321) (lf 7231970434992514236436) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1677860873) (lf 107214463828020) (lf 129749620555812) (lf 1677860873)) (node (lf 8929061901273753084066) (lf 123158993305646) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901657) (lf 860278798225293332) (lf 8120901657) (lf 8120901657)) (node (lf 2105473) (lf 1062924286098178056) (lf 2105473) (lf 2105473))) (node (node (lf 10182836929063844724740) (lf 123158993854560) (lf 909824987169898546) (lf 10182836929063844724740)) (node (lf 12416639157) (lf 9150566944242804670516) (lf 12416639157) (lf 12416639157)) (node (lf 15906709733) (lf 1004403883113906214) (lf 15906709733) (lf 15906709733)) (node (lf 3195179) (lf 6789068428839538032652) (lf 3195179) (lf 3195179))) (node (node (lf 2214764557) (lf 100059853537296) (lf 1044949475376562236) (lf 2214764557)) (node (lf 1728707) (lf 1008926169741606976) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 103360469106748) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162451) (lf 76971988680716) (lf 3162451) (lf 3162451))) (node (node (lf 56628003266567) (lf 927825091357048856) (lf 56628003266567) (lf 56628003266567)) (node (lf 61028197556295) (lf 860278797419986952) (lf 61028197556295) (lf 61028197556295)) (node (lf 13872496543862660726840) (lf 14966980700) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 10939293712) (lf 891794096254402580) (lf 10939293712) (lf 10939293712)))))) (node (node (node (node (node (lf 90117) (lf 113260637044803) (lf 114359142154260) (lf 90117)) (node (lf 15503646887) (lf 1116976278525181976) (lf 15503646887) (lf 15503646887)) (node (lf 114912858300615) (lf 828737104602660872) (lf 114912858300615) (lf 114912858300615)) (node (lf 17249018089) (lf 129756331606111) (lf 17249018089) (lf 17249018089))) (node (node (lf 1138699) (lf 963877534721294388) (lf 6936777503711955402790) (lf 1138699)) (node (lf 33538930286643) (lf 981897974504865838) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 860290892853379092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034801) (lf 7231889363602151653384) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268876933) (lf 113260637323342) (lf 97862709608498) (lf 10268876933)) (node (lf 12416622745) (lf 1116991671688364084) (lf 12416622745) (lf 12416622745)) (node (lf 1876165) (lf 1004410480183771174) (lf 1876165) (lf 1876165)) (node (lf 3359023) (lf 936830095748923404) (lf 3359023) (lf 3359023))) (node (node (lf 10478020867438598586380) (lf 13690732560) (lf 1062952873400959036) (lf 10478020867438598586380)) (node (lf 1026932878448541828) (lf 1135030259721961536) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1657395039200723048) (lf 1004411581708681284) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342675) (lf 8707908114877520871436) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335431) (lf 117658683621392) (lf 1044928579017981988) (lf 1335431)) (node (lf 10994736881380318601250) (lf 8265123213309972791320) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15034097868) (lf 1004418174752014344) (lf 15034097868) (lf 15034097868)) (node (lf 16846315707) (lf 127556167467100) (lf 16846315707) (lf 16846315707))) (node (node (lf 1155085) (lf 107214598045750) (lf 6936777505910978658346) (lf 1155085)) (node (lf 12148170901) (lf 136347495825454) (lf 12148170901) (lf 12148170901)) (node (lf 1843423) (lf 1004418175557320724) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 8560090965708674318344) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 123158389456992) (lf 882806687940509752) (lf 14429642899)) (node (lf 102816351084699) (lf 112162400763958) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076870068535266164902) (lf 1044940128319766570) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506487) (lf 76971988254732) (lf 3506487) (lf 3506487))) (node (node (lf 1319063) (lf 117655261069328) (lf 945863680062013508) (lf 1319063)) (node (lf 5973270537) (lf 1117015866581385312) (lf 5973270537) (lf 5973270537)) (node (lf 16846315699) (lf 1044942878508122180) (lf 16846315699) (lf 16846315699)) (node (lf 3539297) (lf 7453232284685629177876) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483200005) (lf 963877532842246168) (lf 882808885621522468) (lf 2483200005)) (node (lf 129754989936780) (lf 98963563118638) (lf 129754989936780) (lf 129754989936780)) (node (lf 1613973) (lf 765688908842614796) (lf 1613973) (lf 1613973)) (node (lf 16980484285) (lf 7453115184498247565320) (lf 16980484285) (lf 16980484285))) (node (node (lf 113259295359110) (lf 963877535123947578) (lf 7453376411968333201450) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 9150422829054728552500) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876647) (lf 105015977410596) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 8707709954294892953608) (lf 3178773) (lf 3178773))) (node (node (lf 101715094462613) (lf 981868287690473488) (lf 101161244491832) (lf 101715094462613)) (node (lf 8389140541) (lf 1116994970222854202) (lf 8389140541) (lf 8389140541)) (node (lf 16040943819) (lf 105015306584114) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 828739303156154380) (lf 3506497) (lf 3506497))) (node (node (lf 270353) (lf 1116976278525034520) (lf 1044943972181180486) (lf 270353)) (node (lf 129206509478091) (lf 9150566962934502342742) (lf 129206509478091) (lf 129206509478091)) (node (lf 2072757) (lf 108864469696582) (lf 2072757) (lf 2072757)) (node (lf 3482023) (lf 8560090972305744085012) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 123156241842222) (lf 1044943972181000228) (lf 9597689991)) (node (lf 92487031301390908245950482) (lf 1116994970222805038) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553853078) (lf 76972190007308) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105535) (lf 8559955857719852957704) (lf 2105535) (lf 2105535))) (node (node (lf 12013707411) (lf 123158389325888) (lf 846774592386596914) (lf 12013707411)) (node (lf 35737953558553) (lf 7896134304032744914996) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925283) (lf 6376063012) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 114358336815112) (lf 3195173) (lf 3195173))) (node (node (lf 745499) (lf 138546786975760) (lf 891816086218522684) (lf 745499)) (node (lf 11806492703664705601592) (lf 136353133035584) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980484325) (lf 101161244287032) (lf 16980484325) (lf 16980484325)) (node (lf 3195211) (lf 8560172032700990390284) (lf 3195211) (lf 3195211))) (node (node (lf 1368227) (lf 7600878297068635340824) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 13960208479) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880247) (lf 1044946177043005514) (lf 16577880247) (lf 16577880247)) (node (lf 3416479) (lf 846758099980615700) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 89620398407696) (lf 1062930883168370708) (lf 155655)) (node (lf 1908903) (lf 1008918476918358040) (lf 1908903) (lf 1908903)) (node (lf 131405532717255) (lf 1004410478170505224) (lf 131405532717255) (lf 131405532717255)) (node (lf 2056315) (lf 122609640112210) (lf 2056315) (lf 2056315))) (node (node (lf 2885902347) (lf 1008913530995081268) (lf 828753597075750950) (lf 2885902347)) (node (lf 33538661834773) (lf 1135020364117164078) (lf 33538661834773) (lf 33538661834773)) (node (lf 1126021967331803290) (lf 882810540257738772) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8657969217) (lf 765686709349597192) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237015) (lf 1008923977362178134) (lf 8707908135768241799218) (lf 1237015)) (node (lf 1116994424628740248) (lf 9150422830154240180278) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7986798663) (lf 105014501244966) (lf 7986798663) (lf 7986798663)) (node (lf 3522863) (lf 8559955859918876213260) (lf 3522863) (lf 3522863))) (node (node (lf 270363) (lf 7516717072) (lf 891820484533469252) (lf 270363)) (node (lf 127008023109831) (lf 963883583645859918) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986896947) (lf 114362363183167) (lf 7986896947) (lf 7986896947)) (node (lf 3342681) (lf 846758097832935444) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597579) (lf 136350381572112) (lf 114361155076132) (lf 1597579)) (node (lf 15772115115) (lf 1008889886931681304) (lf 15772115115) (lf 15772115115)) (node (lf 12470512451469747699730) (lf 74773166784520) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298289549712696230074) (lf 129749620613212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13758472331) (lf 963870386754863158) (lf 7453313361573549899818) (lf 13758472331)) (node (lf 846777897163571348) (lf 819754092523339828) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1843297) (lf 81370236551188) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 7453313342881852227592) (lf 3211529) (lf 3211529))) (node (node (lf 1253401) (lf 1135030264486920288) (lf 936857586492817464) (lf 1253401)) (node (lf 9224227824150620029082) (lf 8265105215404137693238) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16712016103) (lf 882810542271004722) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 8707610877302113878028) (lf 3359035) (lf 3359035))) (node (node (lf 1269911) (lf 1117015860944044048) (lf 1062957271447437380) (lf 1269911)) (node (lf 7046995977) (lf 1135043459230433400) (lf 7046995977) (lf 7046995977)) (node (lf 16712097973) (lf 1062957271447494724) (lf 16712097973) (lf 16712097973)) (node (lf 3309923) (lf 7231889370199221420052) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10000343173) (lf 1116982327987077144) (lf 1044938474622779428) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 112162400288814) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 65426915254355) (lf 846753702135431180) (lf 65426915254355) (lf 65426915254355)) (node (lf 1056879) (lf 8559919828922833928200) (lf 1056879) (lf 1056879))) (node (node (lf 1224996691971784712) (lf 102265521045562) (lf 114360618516522) (lf 1224996691971784712)) (node (lf 135802102669479) (lf 963869282075672628) (lf 135802102669479) (lf 135802102669479)) (node (lf 106994141370981130044981282) (lf 122608700391460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 7748515291257270468616) (lf 3424537) (lf 3424537))) (node (node (lf 101715094446217) (lf 1134990677302771728) (lf 1062950674377703480) (lf 101715094446217)) (node (lf 139100906021045) (lf 1117004870257147962) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772246187) (lf 1062954527366152242) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 7231970430594467725324) (lf 3227973) (lf 3227973))) (node (node (lf 4362346521) (lf 810731500105793560) (lf 1044946171204403274) (lf 4362346521)) (node (lf 120410416439435) (lf 9298167937122211463254) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121147479) (lf 1044943972181205062) (lf 8121147479) (lf 8121147479)) (node (lf 3252619) (lf 7305739396888977145876) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 138549404860462) (lf 13959364644) (lf 13355835527)) (node (lf 100617462112403) (lf 117653516058670) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287348761) (lf 1044940126306500620) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056383) (lf 882780298319003656) (lf 2056383) (lf 2056383))) (node (node (lf 12013756563) (lf 136350381572160) (lf 7305793456577180106802) (lf 12013756563)) (node (lf 66524816023605) (lf 9298086853637220974644) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876069) (lf 14966030372) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 1044909887320686600) (lf 3326245) (lf 3326245))) (node (node (lf 12550627475) (lf 112162266054672) (lf 936859785784541244) (lf 12550627475)) (node (lf 565315) (lf 1117005965339246656) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 882808887433527356) (lf 1957999) (lf 1957999)) (node (lf 3342667) (lf 8560181039900245147660) (lf 3342667) (lf 3342667))) (node (node (lf 1315106070263537698) (lf 9150404799263056248856) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1062963875027697860) (lf 1004379691844468744) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9150697582724241866934) (lf 115462681124946) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 3359103) (lf 7453367392674450538516) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98960543219728) (lf 801731996492808228) (lf 77978150488493595035746308)) (node (lf 1908921) (lf 7896134288639582126104) (lf 1908921) (lf 1908921)) (node (lf 8781650092566125297806) (lf 909832137216704520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255332411) (lf 6376095832) (lf 8255332411) (lf 8255332411))) (node (node (lf 11476770955) (lf 1116991674574110772) (lf 846767995585265702) (lf 11476770955)) (node (lf 31339638464533) (lf 1135024762163740718) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369947) (lf 891794096455729172) (lf 8389369947) (lf 8389369947)) (node (lf 17249018081) (lf 6936777487219280986120) (lf 17249018081) (lf 17249018081))) (node (node (lf 3691175943) (lf 1135024766928781398) (lf 7748479288848530505784) (lf 3691175943)) (node (lf 33539064422427) (lf 981884780365217846) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577798375) (lf 1044940128051331110) (lf 16577798375) (lf 16577798375)) (node (lf 3277107) (lf 828739301008506892) (lf 3277107) (lf 3277107))) (node (node (lf 221207) (lf 119860458373136) (lf 909834883042984004) (lf 221207)) (node (lf 963883583311200390) (lf 1008923977966157910) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13651140118578511626290) (lf 945863680263340100) (lf 13651140118578511626290) (lf 13651140118578511626290)) (node (lf 3293533) (lf 114359141695508) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1089541) (lf 837759151089598488) (lf 846777889042399268) (lf 1089541)) (node (lf 1400973) (lf 1134990677303492632) (lf 1400973) (lf 1400973)) (node (lf 14430134419) (lf 1062954524547579912) (lf 14430134419) (lf 14430134419)) (node (lf 68726792364093) (lf 1062977070374420584) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1140973575) (lf 1008913531129298998) (lf 936852087995072554) (lf 1140973575)) (node (lf 65424767508531) (lf 8264961099116549947444) (lf 65424767508531) (lf 65424767508531)) (node (lf 141302345375905) (lf 1044957719029415956) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293453) (lf 8560117987306438590472) (lf 3293453) (lf 3293453))) (node (node (lf 48932092846089) (lf 83565970915344) (lf 909828285973217336) (lf 48932092846089)) (node (lf 35738222026805) (lf 9150593966940080570422) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742795) (lf 1004411580500721714) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 801717705391882252) (lf 3506491) (lf 3506491))) (node (node (lf 1237135) (lf 819738698689396760) (lf 909835982286176326) (lf 1237135)) (node (lf 1663051) (lf 9150548944137946316878) (lf 1663051) (lf 1663051)) (node (lf 16980582629) (lf 1004413780866187334) (lf 16980582629) (lf 16980582629)) (node (lf 3244397) (lf 8560054943508725055508) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13221666949) (lf 100066497314862) (lf 114362363183140) (lf 13221666949)) (node (lf 1466419) (lf 1116992771199516718) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 891789698409218060) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007711) (lf 6789068426640514777096) (lf 1007711) (lf 1007711))) (node (node (lf 1812111379) (lf 13691805760) (lf 7231952437086679138354) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1116991671687970868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876163) (lf 111063492804644) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 8707745983091911983112) (lf 3490077) (lf 3490077))) (node (node (lf 828750302635278484) (lf 4295344144) (lf 7748515319844572790844) (lf 828750302635278484)) (node (lf 1564735) (lf 981886980865081402) (lf 1564735) (lf 1564735)) (node (lf 68727060930661) (lf 882806688410271800) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 846753701665669132) (lf 3162439) (lf 3162439))) (node (node (lf 6510092321) (lf 8043591147639215128600) (lf 129756331606104) (lf 6510092321)) (node (lf 8634058123378647646346) (lf 9298167939321234718810) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986798647) (lf 114362766843978) (lf 7986798647) (lf 7986798647)) (node (lf 3449251) (lf 828743701471100948) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 837768491234181172) (lf 115454895603748) (lf 1122313)) (node (lf 102816619585683) (lf 136347495432238) (lf 102816619585683) (lf 102816619585683)) (node (lf 8120967257) (lf 105013292859412) (lf 8120967257) (lf 8120967257)) (node (lf 1958111) (lf 74772696563720) (lf 1958111) (lf 1958111))) (node (node (lf 1220629) (lf 138551552344128) (lf 8560172053591711318066) (lf 1220629)) (node (lf 11511308769138242404404) (lf 9298122882434240004148) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 7315693637) (lf 129755190755364) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 8707908112678497615880) (lf 3309863) (lf 3309863))) (node (node (lf 14698373275) (lf 98963563118608) (lf 945870283574231100) (lf 14698373275)) (node (lf 1614019) (lf 117655261069376) (lf 1614019) (lf 1614019)) (node (lf 16040943823) (lf 114361826533436) (lf 16040943823) (lf 16040943823)) (node (lf 3457359) (lf 114358605250572) (lf 3457359) (lf 3457359))) (node (node (lf 1368103) (lf 9150422813661565763608) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 105012487553032) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13872528070710259417176) (lf 14966980696) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 3473791) (lf 8560172037099036901396) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1335429) (lf 13086752784) (lf 846770192460890148) (lf 1335429)) (node (lf 1400875) (lf 8265105198911463276568) (lf 1400875) (lf 1400875)) (node (lf 123159329751244) (lf 114358336872456) (lf 123159329751244) (lf 123159329751244)) (node (lf 16980599019) (lf 127558314950744) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476885643) (lf 1135006073083625524) (lf 8560172046994641551398) (lf 11476885643)) (node (lf 101716973740181) (lf 1135026961187029038) (lf 101716973740181) (lf 101716973740181)) (node (lf 794719) (lf 1004413777510744084) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 936846588155150344) (lf 3219847) (lf 3219847))) (node (node (lf 10268893319) (lf 1117012565295038554) (lf 7305793459875714990136) (lf 10268893319)) (node (lf 94905178124558541550600218) (lf 1135007169977516086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911015) (lf 1004410480452206634) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 909804095509135372) (lf 3424565) (lf 3424565))) (node (node (lf 778263) (lf 963883575726948368) (lf 114362363379780) (lf 778263)) (node (lf 5973270597) (lf 119860458553434) (lf 5973270597) (lf 5973270597)) (node (lf 1990835) (lf 122608700555332) (lf 1990835) (lf 1990835)) (node (lf 3440993) (lf 1044916484390027284) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630585349) (lf 107212584779800) (lf 101160975794212) (lf 4630585349)) (node (lf 1548429) (lf 98960341893166) (lf 1548429) (lf 1548429)) (node (lf 8929206034056095482002) (lf 105012755988492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599021) (lf 6789032397843495747592) (lf 16980599021) (lf 16980599021))) (node (node (lf 3154239495) (lf 107214866481210) (lf 936856486041649194) (lf 3154239495)) (node (lf 30239992635415) (lf 837768491032854580) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564843680) (lf 105014500835364) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3440913) (lf 936852085713371144) (lf 3440913) (lf 3440913))) (node (node (lf 84628054252196339615170568) (lf 83567178874896) (lf 114361558073400) (lf 84628054252196339615170568)) (node (lf 68723570860085) (lf 112162668806202) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040960235) (lf 945860937054306354) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 7305739392490930634764) (lf 3375425) (lf 3375425))) (node (node (lf 1826959) (lf 963853888912736280) (lf 945864779305205830) (lf 1826959)) (node (lf 12175328513094792527882) (lf 9150566958536455831630) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16711983285) (lf 945864779774967878) (lf 16711983285) (lf 16711983285)) (node (lf 3375473) (lf 7453286327881157722132) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4764803079) (lf 13691543598) (lf 909835981346619428) (lf 4764803079)) (node (lf 32439284424723) (lf 927843783054671918) (lf 32439284424723) (lf 32439284424723)) (node (lf 135804116066455) (lf 114358605307916) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105595) (lf 7453151213295266594824) (lf 2105595) (lf 2105595))) (node (node (lf 3422773267) (lf 117660831105088) (lf 8707691962986127622194) (lf 3422773267)) (node (lf 1515577) (lf 1008918478797406260) (lf 1515577) (lf 1515577)) (node (lf 1892547) (lf 14966980644) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 8560181037701221892104) (lf 3473695) (lf 3473695))) (node (node (lf 1269787) (lf 119852807602192) (lf 8707746011679214305340) (lf 1269787)) (node (lf 516143) (lf 117661435084864) (lf 516143) (lf 516143)) (node (lf 139104127639757) (lf 114362028589112) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457353) (lf 7305793435686459179020) (lf 3457353) (lf 3457353))) (node (node (lf 303139) (lf 9297969744653746339864) (lf 1062977062656868440) (lf 303139)) (node (lf 114912724082829) (lf 1135030259722092640) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130791) (lf 122609103208522) (lf 16712130791) (lf 16712130791)) (node (lf 3187075) (lf 7305757411287486660628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 112162266964020) (lf 127550328897572) (lf 9739988966106397196292)) (node (lf 8929043885775664726162) (lf 13691125806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691900407449987498008) (lf 1004393986301149204) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8658067577) (lf 7231871349203642138632) (lf 8658067577) (lf 8658067577))) (node (node (lf 99516071190675) (lf 13691543664) (lf 8560199075189475590194) (lf 99516071190675)) (node (lf 101717107974297) (lf 9298140896832749518900) (lf 101717107974297) (lf 101717107974297)) (node (lf 1908965) (lf 860290894061338662) (lf 1908965) (lf 1908965)) (node (lf 3244331) (lf 6936642381429482881036) (lf 3244331) (lf 3244331))) (node (node (lf 4093812749) (lf 1116992771199516688) (lf 103360267747388) (lf 4093812749)) (node (lf 1613893) (lf 1117012562409111616) (lf 1613893) (lf 1613893)) (node (lf 70926084186217) (lf 1044940129527726140) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195219) (lf 1044912086343942156) (lf 3195219) (lf 3195219))) (node (node (lf 10846928735012479320070) (lf 963853888912883736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435743043599) (lf 1004393985495842824) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445145505848) (lf 127557309030504) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 10939293742) (lf 8560181044298291658772) (lf 10939293742) (lf 10939293742)))))) (node (node (node (node (node (lf 155653) (lf 10939662403) (lf 1044949472692207636) (lf 155653)) (node (lf 1035927981061849222) (lf 1134990677303099416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967755) (lf 1004403881100640264) (lf 131405666967755) (lf 131405666967755)) (node (lf 17249018041) (lf 115461539430482) (lf 17249018041) (lf 17249018041))) (node (node (lf 2885787659) (lf 981883685752750132) (lf 6936804525309719674918) (lf 2885787659)) (node (lf 31339638579237) (lf 1008919572671741998) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021967331868874) (lf 846758100181942292) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8658034785) (lf 7305676339897124077576) (lf 8658034785) (lf 8658034785))) (node (node (lf 12147957909) (lf 1135020366734786638) (lf 1044932977064869938) (lf 12147957909)) (node (lf 16711622837) (lf 1135006070466281524) (lf 16711622837) (lf 16711622837)) (node (lf 1892455) (lf 891817740720455718) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 7748299120674179547148) (lf 3408175) (lf 3408175))) (node (node (lf 10478164998020239933460) (lf 117653516058640) (lf 8707908141265799938108) (lf 10478164998020239933460)) (node (lf 1630279) (lf 136347495825472) (lf 1630279) (lf 1630279)) (node (lf 1657395039200706664) (lf 909834889686761540) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359063) (lf 765693303332306964) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597575) (lf 119857706909712) (lf 828760191729549348) (lf 1597575)) (node (lf 10994736874783047434250) (lf 981868289167409176) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 74773166751752) (lf 1728595) (lf 1728595)) (node (lf 16846250203) (lf 127550328922204) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140957195) (lf 112162401181750) (lf 8560090984400371990570) (lf 1140957195)) (node (lf 12685090997) (lf 138546787516462) (lf 12685090997) (lf 12685090997)) (node (lf 1827035) (lf 105013293285396) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 6936804508817045258248) (lf 3318163) (lf 3318163))) (node (node (lf 12282159239) (lf 1117015863829921888) (lf 882806688208945208) (lf 12282159239)) (node (lf 138001260109995) (lf 1117004869988712502) (lf 138001260109995) (lf 138001260109995)) (node (lf 1908841) (lf 1004403883919212594) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 1044912086343516172) (lf 3522871) (lf 3522871))) (node (node (lf 1319055) (lf 1117010363385823248) (lf 8560235113882099269700) (lf 1319055)) (node (lf 7047012361) (lf 1135030265090900064) (lf 7047012361) (lf 7047012361)) (node (lf 16309182643) (lf 1044942872669577284) (lf 16309182643) (lf 16309182643)) (node (lf 3162467) (lf 747678908178284564) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630683653) (lf 1008895936929988632) (lf 114361826246692) (lf 4630683653)) (node (lf 25841409253391) (lf 1116991671687872558) (lf 25841409253391) (lf 25841409253391)) (node (lf 14094467220) (lf 860285394758287372) (lf 14094467220) (lf 14094467220)) (node (lf 1153060609606910140) (lf 936825697433911304) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10035172900632860393480) (lf 981886984287633466) (lf 891806190613872682) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 9297996781644673400884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942183) (lf 103360468844580) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 7305793433487435923464) (lf 3277077) (lf 3277077))) (node (node (lf 101715094462601) (lf 1008889885857349648) (lf 1044936275599753272) (lf 101715094462601)) (node (lf 8389107765) (lf 1135009369000771642) (lf 8389107765) (lf 8389107765)) (node (lf 16040943787) (lf 122607492628530) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 828739303424589836) (lf 3522881) (lf 3522881))) (node (node (lf 532513) (lf 1134990677302951960) (lf 8707908146763358076998) (lf 532513)) (node (lf 113813212455051) (lf 9298140915524447191126) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876149) (lf 108858027245638) (lf 1876149) (lf 1876149)) (node (lf 3506545) (lf 8707664924895688933396) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10134560903) (lf 123158389325870) (lf 1062958370958917668) (lf 10134560903)) (node (lf 92487031319405306755432466) (lf 1135009369000722478) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 122604942458892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 8707529810309797806088) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 10939662400) (lf 846774592655032370) (lf 14161191059)) (node (lf 66524816023607) (lf 8265069185507607035956) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 14965997604) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 114358336847880) (lf 3227941) (lf 3227941))) (node (node (lf 3959644179) (lf 819754091852234768) (lf 891816086486958140) (lf 3959644179)) (node (lf 96718788228421268288241696) (lf 138552156323904) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676941) (lf 1044940129259290680) (lf 15906676941) (lf 15906676941)) (node (lf 3244363) (lf 8707745985290935238668) (lf 3244363) (lf 3244363))) (node (node (lf 1400995) (lf 8043600154838469885976) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 12818571352) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781975) (lf 1044946171204460618) (lf 16577781975) (lf 16577781975)) (node (lf 3473789) (lf 8560136008302017871892) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548871) (lf 83567380201488) (lf 1044916484390486036) (lf 548871)) (node (lf 12416508041) (lf 112160387498008) (lf 12416508041) (lf 12416508041)) (node (lf 113813078204559) (lf 891817738707189768) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615731) (lf 1044957723190165586) (lf 8389615731) (lf 8389615731))) (node (node (lf 5033517067) (lf 98966986162228) (lf 7231970444888118886438) (lf 5033517067)) (node (lf 29140480991253) (lf 1008923970718318638) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956382669815962) (lf 882786897200971796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 765686709618032648) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691192343) (lf 117658683834454) (lf 7231970454783723536440) (lf 3691192343)) (node (lf 1531963) (lf 9297996782744185028662) (lf 1531963) (lf 1531963)) (node (lf 7986798631) (lf 91265841168422) (lf 7986798631) (lf 7986798631)) (node (lf 3162419) (lf 8707529812508821061644) (lf 3162419) (lf 3162419))) (node (node (lf 270359) (lf 136347495432208) (lf 8560181070686570725444) (lf 270359)) (node (lf 118211393151111) (lf 981897982155374670) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255332435) (lf 114362363404356) (lf 8255332435) (lf 8255332435)) (node (lf 3359067) (lf 882786895388770324) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335443) (lf 138549404860432) (lf 97862440861732) (lf 1335443)) (node (lf 15771984011) (lf 9150593950447406153752) (lf 15771984011) (lf 15771984011)) (node (lf 12470512453668770955282) (lf 1044940126038065160) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2072701) (lf 129757338239068) (lf 2072701) (lf 2072701))) (node (node (lf 13758472325) (lf 963877534855512118) (lf 828755795830571050) (lf 13758472325)) (node (lf 1499191) (lf 918834391621746740) (lf 1499191) (lf 1499191)) (node (lf 106390194929471084095537184) (lf 122605479362580) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293449) (lf 936849886690082824) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 136350381572208) (lf 891813887195267128) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 963870383332311094) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16712016101) (lf 882803389875388466) (lf 16712016101) (lf 16712016101)) (node (lf 3391803) (lf 7453250294686092181516) (lf 3391803) (lf 3391803))) (node (node (lf 1269903) (lf 1135030259721961488) (lf 1044942872669552708) (lf 1269903)) (node (lf 7047159817) (lf 8043744299713359953998) (lf 7047159817) (lf 7047159817)) (node (lf 2072819) (lf 1062972120760156228) (lf 2072819) (lf 2072819)) (node (lf 3342691) (lf 7453250299084138692628) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221568645) (lf 1116999920173121560) (lf 1062952873400696868) (lf 13221568645)) (node (lf 11142328850567594852390) (lf 963870381587218478) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106587159) (lf 882810539720867852) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056863) (lf 8707493781512778776584) (lf 1056863) (lf 1056863))) (node (node (lf 1224996691971768328) (lf 1116994973108994106) (lf 1044949474168602666) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 981883680853590068) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 108864469516324) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 882780299661443080) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349897) (lf 98959536537616) (lf 8707908139066776682552) (lf 101715631349897)) (node (lf 16980091067) (lf 1135019268766662714) (lf 16980091067) (lf 16980091067)) (node (lf 9224444023324234301610) (lf 1062972119552196658) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 7305757406889440149516) (lf 3260741) (lf 3260741))) (node (node (lf 6509830169) (lf 918833290231054360) (lf 115462680281170) (lf 6509830169)) (node (lf 8634058124478226456770) (lf 1117010363386036310) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8121147447) (lf 1044957722384859206) (lf 8121147447) (lf 8121147447)) (node (lf 3309943) (lf 7453313349478921994260) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13355901063) (lf 819754099167117364) (lf 13959397412) (lf 13355901063)) (node (lf 133602945179827) (lf 119852807749678) (lf 133602945179827) (lf 133602945179827)) (node (lf 8120901719) (lf 1044957718492545036) (lf 8120901719) (lf 8120901719)) (node (lf 2023663) (lf 891787497707962376) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 136347495456832) (lf 936856486578520114) (lf 14161240211)) (node (lf 66524279119897) (lf 8265105214304626065460) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315726437) (lf 127556167467044) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 1062924286098604040) (lf 3162407) (lf 3162407))) (node (node (lf 14698111123) (lf 927840484519739408) (lf 909830484728037436) (lf 14698111123)) (node (lf 581699) (lf 1135020364117164096) (lf 581699) (lf 581699)) (node (lf 7584211023) (lf 1004410481660166204) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 8707754992490189996044) (lf 3359055) (lf 3359055))) (node (node (lf 1315106069256880132) (lf 9297978751853001097240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 936861435992506508) (lf 860268901815189512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 115462680338514) (lf 2039929) (lf 2039929)) (node (lf 3383707) (lf 936856484565254164) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 100066497314832) (lf 846767993437601828) (lf 1106053)) (node (lf 1908873) (lf 8043708241229526974488) (lf 1908873) (lf 1908873)) (node (lf 8781650092566125265038) (lf 909801897895477256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255266875) (lf 14966030424) (lf 8255266875) (lf 8255266875))) (node (node (lf 13624254603) (lf 1116991671687995444) (lf 8707709970787567370278) (lf 13624254603)) (node (lf 33538661720085) (lf 1008926169741606958) (lf 33538661720085) (lf 33538661720085)) (node (lf 8389402717) (lf 1004411578487455764) (lf 8389402717) (lf 8389402717)) (node (lf 141304157634784) (lf 7231925392399170682888) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 5838659591) (lf 1008926174237950042) (lf 846777890921480248) (lf 5838659591)) (node (lf 32439015923739) (lf 1008906378532094006) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257863) (lf 1062954526560845862) (lf 15638257863) (lf 15638257863)) (node (lf 3309875) (lf 846753699786424332) (lf 3309875) (lf 3309875))) (node (node (lf 221199) (lf 13691125776) (lf 8560199085085080240196) (lf 221199)) (node (lf 1035941177349128326) (lf 117661435297878) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023667) (lf 1004418178778546244) (lf 2023667) (lf 2023667)) (node (lf 3318163) (lf 945837291111481364) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 83567178965016) (lf 882806686598234148) (lf 872488965)) (node (lf 1941675) (lf 9298275989428408090648) (lf 1941675) (lf 1941675)) (node (lf 16309248211) (lf 1062924286098661384) (lf 16309248211) (lf 16309248211)) (node (lf 14020102025499227553852) (lf 5460866824533992112136) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 3154255887) (lf 100066497790006) (lf 8560136020396645777450) (lf 3154255887)) (node (lf 31339772698647) (lf 819754095744565300) (lf 31339772698647) (lf 31339772698647)) (node (lf 140752589668560) (lf 1062954525352886292) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326221) (lf 8707691939896383438856) (lf 3326221) (lf 3326221))) (node (node (lf 84626873552489231146975240) (lf 810731499300257808) (lf 8560199078488010473528) (lf 84626873552489231146975240)) (node (lf 4362575931) (lf 9298167919530025418806) (lf 4362575931) (lf 4362575931)) (node (lf 7315742763) (lf 909832140035276850) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 8560090967907697573900) (lf 3522875) (lf 3522875))) (node (node (lf 1564823) (lf 83567179055128) (lf 114362497564742) (lf 1564823)) (node (lf 50033081278475) (lf 9298122896727891165262) (lf 50033081278475) (lf 50033081278475)) (node (lf 2072825) (lf 114362498408518) (lf 2072825) (lf 2072825)) (node (lf 3309933) (lf 6936777493816350752788) (lf 3309933) (lf 3309933)))) (node (node (node (lf 882786900221427845) (lf 102265520603182) (lf 107758045659172) (lf 882786900221427845)) (node (lf 32439284441139) (lf 1135007169977434158) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003799) (lf 1004411577950584844) (lf 65426781003799) (lf 65426781003799)) (node (lf 974959) (lf 6936642379230459625480) (lf 974959) (lf 974959))) (node (node (lf 3422724115) (lf 113260637044800) (lf 936849889508655154) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 1135006070465888308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876131) (lf 122609103093796) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 936857583271591944) (lf 3522845) (lf 3522845))) (node (node (lf 828746454143238280) (lf 13690585104) (lf 882808886963765308) (lf 828746454143238280)) (node (lf 532543) (lf 9298167921729048674362) (lf 532543) (lf 532543)) (node (lf 13429788193594314408036) (lf 1004410481391730744) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 846753701934104588) (lf 3211591) (lf 3211591))) (node (node (lf 15100813465) (lf 8264952076524132401176) (lf 127557308317788) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 1135026961187209306) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 114362766057546) (lf 7986667575) (lf 7986667575)) (node (lf 3473785) (lf 8560117993903508357140) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1140924423) (lf 98966985769012) (lf 6174736420) (lf 1140924423)) (node (lf 133603213598867) (lf 138546787123246) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288921) (lf 81370236092436) (lf 6510288921) (lf 6510288921)) (node (lf 1958079) (lf 74772964999176) (lf 1958079) (lf 1958079))) (node (node (lf 3556941843) (lf 117661435715670) (lf 891810588660383794) (lf 3556941843)) (node (lf 11511308765289750364184) (lf 8265123228703135580212) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 7315693605) (lf 860285396503117862) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 666609713080860684) (lf 3326247) (lf 3326247))) (node (node (lf 1812111373) (lf 1116991671687872528) (lf 114361826476092) (lf 1812111373)) (node (lf 1630403) (lf 1117010363385823296) (lf 1630403) (lf 1630403)) (node (lf 16040911055) (lf 1004418178241675324) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 114358605283340) (lf 3490127) (lf 3490127))) (node (node (lf 30239724199943) (lf 9297996766251510611992) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062963875027648652) (lf 74773166325768) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13872528070710259417144) (lf 13960208476) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 3506559) (lf 8707745989688981749780) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 13691543568) (lf 882798990016725028) (lf 1597573)) (node (lf 32438747488267) (lf 963853890657894424) (lf 32438747488267) (lf 32438747488267)) (node (lf 14027440332) (lf 122609506254856) (lf 14027440332) (lf 14027440332)) (node (lf 16980599003) (lf 129755190755416) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 1135006070465912884) (lf 891803991590617126) (lf 13624369291)) (node (lf 12416622771) (lf 123152819290158) (lf 12416622771) (lf 12416622771)) (node (lf 778331) (lf 114362028294164) (lf 778331) (lf 778331)) (node (lf 3227907) (lf 7748434226463977652232) (lf 3227907) (lf 3227907))) (node (node (lf 12282175639) (lf 1135026963804553306) (lf 7453367412465659838520) (lf 12282175639)) (node (lf 103916399648939) (lf 963882482657837110) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781959) (lf 114360618573866) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 114358604824588) (lf 3359031) (lf 3359031))) (node (node (lf 778255) (lf 981897974504865808) (lf 1044949475913433156) (lf 778255)) (node (lf 7047012421) (lf 1117012568046501978) (lf 7047012421) (lf 7047012421)) (node (lf 16577880275) (lf 107764958068804) (lf 16577880275) (lf 16577880275)) (node (lf 3473761) (lf 1062930883167944724) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1409392645) (lf 112161126023192) (lf 101161244229668) (lf 1409392645)) (node (lf 1941693) (lf 112162266054702) (lf 1941693) (lf 1941693)) (node (lf 1728709) (lf 76972189581324) (lf 1728709) (lf 1728709)) (node (lf 16980598973) (lf 6936606350433440595976) (lf 16980598973) (lf 16980598973))) (node (node (lf 5301985295) (lf 112162669617210) (lf 882798991359115306) (lf 5301985295)) (node (lf 65424633258023) (lf 918836590645035060) (lf 65424633258023) (lf 65424633258023)) (node (lf 843877) (lf 105014769303588) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 846751502642413576) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210760) (lf 112160386777104) (lf 1044949475108126776) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 981886979388473402) (lf 8389107771) (lf 8389107771)) (node (lf 16846266603) (lf 1004418177570586674) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 7453313345080875483148) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627507527822) (lf 981868287690653720) (lf 108857825886278) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 9150593980134220103758) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2039989) (lf 1004418178912763974) (lf 2039989) (lf 2039989)) (node (lf 3408241) (lf 936846588960456724) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2617368583) (lf 113260637044782) (lf 114362497417252) (lf 2617368583)) (node (lf 63225878470707) (lf 981886979388424238) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951430) (lf 945860934504169484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 936830095480487944) (lf 2105591) (lf 2105591))) (node (node (lf 5570453523) (lf 119857706909760) (lf 7231970451485188653106) (lf 5570453523)) (node (lf 35737953558581) (lf 112162266546228) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892515) (lf 115461539381284) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 8707754990291166740488) (lf 3490079) (lf 3490079))) (node (node (lf 221203) (lf 123151745138704) (lf 7453376421863937851452) (lf 221203)) (node (lf 1564859) (lf 119860458373184) (lf 1564859) (lf 1564859)) (node (lf 16980484331) (lf 1004418177973239864) (lf 16980484331) (lf 16980484331)) (node (lf 3490121) (lf 936856484028383244) (lf 3490121) (lf 3490121))) (node (node (lf 319523) (lf 6863008534118911098904) (lf 1062977062656868444) (lf 319523)) (node (lf 130305886871749) (lf 9298276029010826690656) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712130775) (lf 111063492952138) (lf 16712130775) (lf 16712130775)) (node (lf 3219847) (lf 7453331363877431509012) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10268778631) (lf 927840490224205876) (lf 129749620588580) (lf 10268778631)) (node (lf 8929061900174174208146) (lf 136353133035566) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1794139) (lf 1004396185324437524) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 747672310840082440) (lf 8658067569) (lf 8658067569))) (node (node (lf 10268876947) (lf 136353133387896) (lf 114361155387442) (lf 10268876947)) (node (lf 12416639129) (lf 1008905280094470196) (lf 12416639129) (lf 12416639129)) (node (lf 15638241477) (lf 846767995786592294) (lf 15638241477) (lf 15638241477)) (node (lf 3260715) (lf 7231790286609372577804) (lf 3260715) (lf 3260715))) (node (node (lf 6241296397) (lf 1135007169977434128) (lf 1044938474623008828) (lf 6241296397)) (node (lf 1459221259480481796) (lf 1135026961187029056) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13577380161132323242088) (lf 1044957721713770556) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227987) (lf 1062926485121859596) (lf 3227987) (lf 3227987))) (node (node (lf 10847144907794593103878) (lf 981868287690801176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339945998) (lf 765686709819359240) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13872528070709319761976) (lf 127557308317791) (lf 13872528070709319761976) (lf 13872528070709319761976)) (node (lf 100066497421366) (lf 909808494495481876) (lf 100066497421366) (lf 100066497421366)))))) (node (node (node (node (node (lf 286725) (lf 138549404860483) (lf 81370035191828) (lf 286725)) (node (lf 1515687) (lf 963882480644571160) (lf 1515687) (lf 1515687)) (node (lf 131405666967751) (lf 882810539452432392) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712016057) (lf 122609640079442) (lf 16712016057) (lf 16712016057))) (node (node (lf 5033271307) (lf 981891933230809140) (lf 7231952430489609371686) (lf 5033271307)) (node (lf 31339638579221) (lf 113257214492718) (lf 31339638579221) (lf 31339638579221)) (node (lf 999919527894007962) (lf 1004406080929234964) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8658034753) (lf 7453250292487068925960) (lf 8658034753) (lf 8658034753))) (node (node (lf 12147925125) (lf 981902379597906006) (lf 1062947375842787378) (lf 12147925125)) (node (lf 136901614280857) (lf 9298276004821570879540) (lf 136901614280857) (lf 136901614280857)) (node (lf 7047274567) (lf 1004411579695415334) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 666609716570521612) (lf 3457327) (lf 3457327))) (node (node (lf 10478164998020239933452) (lf 119852807749648) (lf 936857587298123844) (lf 10478164998020239933452)) (node (lf 5839118407) (lf 138546787516480) (lf 5839118407) (lf 5839118407)) (node (lf 1990771) (lf 909834883244310596) (lf 1990771) (lf 1990771)) (node (lf 3424599) (lf 801722100888141844) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1204363) (lf 123156241842192) (lf 846774590507466788) (lf 1204363)) (node (lf 10994736881380117200906) (lf 9150566928849641881624) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512453668972421186) (lf 122604674023432) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846250171) (lf 127558314950748) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140957189) (lf 112163273752630) (lf 6936804527508742930474) (lf 1140957189)) (node (lf 12416622741) (lf 1135043453861691438) (lf 12416622741) (lf 12416622741)) (node (lf 1827031) (lf 81370236518420) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 7231952413996934955016) (lf 3326211) (lf 3326211))) (node (node (lf 14429642887) (lf 1117015865977405536) (lf 8560172056890246201400) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 8043708257722201391158) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8121098345) (lf 860290894866645042) (lf 8121098345) (lf 8121098345)) (node (lf 3211577) (lf 1062926485121433612) (lf 3211577) (lf 3211577))) (node (node (lf 1564833) (lf 1008926169741606928) (lf 107758314258500) (lf 1564833)) (node (lf 7047159877) (lf 136353133035632) (lf 7047159877) (lf 7047159877)) (node (lf 16980582643) (lf 1044957722250641476) (lf 16980582643) (lf 16980582643)) (node (lf 3195235) (lf 8707610881700160389140) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630814725) (lf 1008913529116033048) (lf 103359999082532) (lf 4630814725)) (node (lf 61026049810471) (lf 1135006070465789998) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 860288693293219852) (lf 1761367) (lf 1761367)) (node (lf 1056891) (lf 630578720528236552) (lf 1056891) (lf 1056891))) (node (node (lf 1224988445433233416) (lf 1008908582051905594) (lf 8560181056392919564330) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 112162266153012) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 107764957872164) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 7453367386077380771848) (lf 3293461) (lf 3293461))) (node (node (lf 88520954912905) (lf 83570400100368) (lf 1062950674377670712) (lf 88520954912905)) (node (lf 11658900736126696767540) (lf 1008918479200059450) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16846250187) (lf 1044940128856637490) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 8560117989505461846028) (lf 3547567) (lf 3547567))) (node (node (lf 794657) (lf 6715425574329711493144) (lf 114362766000202) (lf 794657)) (node (lf 129207314784459) (lf 1008923971792142422) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135043461781422260) (lf 122608834805830) (lf 1135043461781422260) (lf 1135043461781422260)) (node (lf 3539313) (lf 6936804515414115024916) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11208302727) (lf 10939662382) (lf 111056849027108) (lf 11208302727)) (node (lf 92487031319406406267060242) (lf 13690732590) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6510288983) (lf 105012756447244) (lf 6510288983) (lf 6510288983)) (node (lf 2056431) (lf 828737101985251336) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 13087146048) (lf 8560136024794692288562) (lf 12013723795)) (node (lf 66524279136281) (lf 927840486801653812) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990819) (lf 12818546724) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 1044949471886901256) (lf 3260709) (lf 3260709))) (node (node (lf 3959644171) (lf 837768490630152208) (lf 8560181066288524214332) (lf 3959644171)) (node (lf 11806492703664705601568) (lf 963883575726948416) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16980484301) (lf 1044957721445335096) (lf 16980484301) (lf 16980484301)) (node (lf 3260747) (lf 936857583540027404) (lf 3260747) (lf 3260747))) (node (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 130306155323533) (lf 860264503768612872) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781943) (lf 1044957722653294666) (lf 16577781943) (lf 16577781943)) (node (lf 3506557) (lf 8707709960891962720276) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 155659) (lf 10939121680) (lf 1062930883168403476) (lf 155659)) (node (lf 15637733513) (lf 1117004867975446552) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092566125297862) (lf 891787499385962504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389615707) (lf 1062972121699680338) (lf 8389615707) (lf 8389615707))) (node (node (lf 9597722763) (lf 98963563241524) (lf 7453331373773036159014) (lf 9597722763)) (node (lf 33538930286629) (lf 117655261069358) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725987057755) (lf 1004410478975811604) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050873) (lf 8560054936911655288840) (lf 17249050873) (lf 17249050873))) (node (node (lf 5838675991) (lf 1117010368419266646) (lf 7453331383668640809016) (lf 5838675991)) (node (lf 33539064487979) (lf 112162400370742) (lf 33539064487979) (lf 33539064487979)) (node (lf 6912794663) (lf 122606687289382) (lf 6912794663) (lf 6912794663)) (node (lf 3195187) (lf 747674506507878412) (lf 3195187) (lf 3195187))) (node (node (lf 270351) (lf 138546787123216) (lf 8707755023276515573828) (lf 270351)) (node (lf 127007486173319) (lf 1008919579919646798) (lf 127007486173319) (lf 127007486173319)) (node (lf 8255332403) (lf 122609506746436) (lf 8255332403) (lf 8255332403)) (node (lf 3391835) (lf 891794094777729044) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 89620398587928) (lf 97862709297188) (lf 1597587)) (node (lf 1053944578863022218) (lf 9298167903037351002136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14698602707) (lf 1044909887320743944) (lf 14698602707) (lf 14698602707)) (node (lf 68727732019293) (lf 1062977068226936936) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 112159649513604) (lf 981884785264377910) (lf 8560118005998136262698) (lf 112159649513604)) (node (lf 31339772796967) (lf 7600878312461798129716) (lf 31339772796967) (lf 31339772796967)) (node (lf 12987084341976450695200) (lf 1044940126843371540) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178765) (lf 828737104132898824) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 138549404860528) (lf 8560181064089500958776) (lf 48929945329673)) (node (lf 9224227823600260169882) (lf 8265123229802647207990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136355080093924) (lf 1004410480989077554) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440955) (lf 6936777489418304241676) (lf 3440955) (lf 3440955))) (node (node (lf 1564827) (lf 136347495825424) (lf 1062957271447470148) (lf 1564827)) (node (lf 1477237858288320520) (lf 8265105228598277226574) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16980533429) (lf 909835989198389318) (lf 16980533429) (lf 16980533429)) (node (lf 3211625) (lf 765693306419363860) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10000375941) (lf 1134996726496591896) (lf 891820483057057828) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 1008906378532012078) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254343) (lf 882782499154460684) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007735) (lf 666607514057605128) (lf 1007735) (lf 1007735))) (node (node (lf 1204243) (lf 1135009371618508858) (lf 1044928579018358826) (lf 1204243)) (node (lf 135801968418983) (lf 1008905279020466228) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 108858027065380) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 882780299929878536) (lf 3391773) (lf 3391773))) (node (node (lf 6789122479188201341064) (lf 100059182383120) (lf 7305793462074738245692) (lf 6789122479188201341064)) (node (lf 16980091061) (lf 7896134307331279798330) (lf 16980091061) (lf 16980091061)) (node (lf 1941613) (lf 846777891391242296) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 936852085981806604) (lf 3293509) (lf 3293509))) (node (node (lf 4362346513) (lf 7600869289869380583448) (lf 13959397464) (lf 4362346513)) (node (lf 8043708269824413548682) (lf 1008926170815397978) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986896983) (lf 1062958376529264710) (lf 7986896983) (lf 7986896983)) (node (lf 3375481) (lf 936849887495389204) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13356032135) (lf 819754092724666420) (lf 127557308317732) (lf 13356032135)) (node (lf 102816485367955) (lf 123151745286190) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973401625) (lf 1062954524816015372) (lf 5973401625) (lf 5973401625)) (node (lf 2023647) (lf 909801896485879816) (lf 2023647) (lf 2023647))) (node (node (lf 14161436819) (lf 136352529055808) (lf 882803389405626418) (lf 14161436819)) (node (lf 66524816023577) (lf 963869283820683316) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258181) (lf 127550328922148) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 1044909887320719368) (lf 3211559) (lf 3211559))) (node (node (lf 12550627467) (lf 963869282075574288) (lf 909830484996472892) (lf 12550627467)) (node (lf 614467) (lf 981902372551442496) (lf 614467) (lf 614467)) (node (lf 7584210991) (lf 909830485197799484) (lf 7584210991) (lf 7584210991)) (node (lf 3408207) (lf 909804096448970764) (lf 3408207) (lf 3408207))) (node (node (lf 10773348927598900822020) (lf 837753097870065688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8707800064226900869260) (lf 666607518017028104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528440295481) (lf 122609641062482) (lf 66528440295481) (lf 66528440295481)) (node (lf 3408255) (lf 882786896731209748) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 102265520603152) (lf 882796790993436708) (lf 1138821)) (node (lf 15637880969) (lf 9150512885654113337368) (lf 15637880969) (lf 15637880969)) (node (lf 8781650092016033906830) (lf 1004413776705437704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255135803) (lf 127556167467096) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476787339) (lf 1116999922052169780) (lf 936856485773213734) (lf 11476787339)) (node (lf 11363464596172608782356) (lf 119854284357678) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1567320846489067610) (lf 909832138022010900) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3162371) (lf 7305712368694143107080) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 1008926176385433690) (lf 846777891189915704) (lf 5838921751)) (node (lf 67623924949035) (lf 100063074844726) (lf 67623924949035) (lf 67623924949035)) (node (lf 15638257831) (lf 882810541734133802) (lf 15638257831) (lf 15638257831)) (node (lf 3326259) (lf 882782497342259212) (lf 3326259) (lf 3326259))) (node (node (lf 778267) (lf 136353133035536) (lf 945870284111102020) (lf 778267)) (node (lf 1035945575395639430) (lf 1117010369023246422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2056435) (lf 107764958036036) (lf 2056435) (lf 2056435)) (node (lf 3375457) (lf 81369766330388) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 89620398735384) (lf 891813885987192868) (lf 1409359877)) (node (lf 15906349227) (lf 819754091852234798) (lf 15906349227) (lf 15906349227)) (node (lf 14698569875) (lf 860268902083624972) (lf 14698569875) (lf 14698569875)) (node (lf 14020102025499227422780) (lf 630578717038575624) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5301739535) (lf 1135007172595253302) (lf 8707709972986590625834) (lf 5301739535)) (node (lf 65424767508519) (lf 9150404814656219037748) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709957996704) (lf 1062930883168428052) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375377) (lf 7231970428395444469768) (lf 3375377) (lf 3375377))) (node (node (lf 84628054144109948558278664) (lf 819738698689216528) (lf 8707773031077955321912) (lf 84628054144109948558278664)) (node (lf 68723839311931) (lf 1116992771199991862) (lf 68723839311931) (lf 68723839311931)) (node (lf 8255266859) (lf 114361155444786) (lf 8255266859) (lf 8255266859)) (node (lf 3277117) (lf 6936804511016068513804) (lf 3277117) (lf 3277117))) (node (node (lf 1826967) (lf 112160386957336) (lf 114362497597510) (lf 1826967)) (node (lf 12175328519692063694914) (lf 8265123242996786741326) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980582581) (lf 114362497622086) (lf 16980582581) (lf 16980582581)) (node (lf 3342701) (lf 7231925398996240449556) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1105927) (lf 10939269166) (lf 1044942872669356068) (lf 1105927)) (node (lf 32439150206995) (lf 102258876825646) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038939215052822) (lf 909832137485139980) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 909407) (lf 7231790284410349322248) (lf 909407) (lf 909407))) (node (node (lf 5570207763) (lf 113262784528448) (lf 828760193877082162) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 963882482523619380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925351) (lf 13960208420) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 891787498916200456) (lf 3359007) (lf 3359007))) (node (node (lf 828750302635278472) (lf 113254932529168) (lf 882808887232200764) (lf 828750302635278472)) (node (lf 516155) (lf 1135009369001164858) (lf 516155) (lf 516155)) (node (lf 1639371844329750628) (lf 1004411580903374904) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227975) (lf 8560136003903971360780) (lf 3227975) (lf 3227975))) (node (node (lf 15033704600) (lf 810731503327019032) (lf 127550328897624) (lf 15033704600)) (node (lf 114912724082885) (lf 9298276025712291807322) (lf 114912724082885) (lf 114912724082885)) (node (lf 113038991888536552793096246) (lf 122609506795594) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3506553) (lf 8707691946493453205524) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1140924421) (lf 98960543318068) (lf 127550328864804) (lf 1140924421)) (node (lf 6863008549520194945170) (lf 117661435084846) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526963769369) (lf 122605478903828) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445859000902036996286) (lf 1044909887320260616) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3556974613) (lf 119860458971226) (lf 8560181060790966075442) (lf 3556974613)) (node (lf 11511308769138242387992) (lf 981883682330198068) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 6778560549) (lf 860288695038050342) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 6567707499954620760076) (lf 3162411) (lf 3162411))) (node (node (lf 6241624091) (lf 1135006070465789968) (lf 114361826508860) (lf 6241624091)) (node (lf 1663171) (lf 1135024762163740736) (lf 1663171) (lf 1663171)) (node (lf 131407344877774) (lf 105015977639996) (lf 131407344877774) (lf 131407344877774)) (node (lf 3539279) (lf 1044949472155336716) (lf 3539279) (lf 3539279))) (node (node (lf 56628540203047) (lf 112160387104792) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 122604673597448) (lf 1695823) (lf 1695823)) (node (lf 13872528070710259286072) (lf 13959422044) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 3539327) (lf 891794095985967124) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1138823) (lf 13691805712) (lf 93464394285092) (lf 1138823)) (node (lf 58827831894059) (lf 9150548914451132366872) (lf 58827831894059) (lf 58827831894059)) (node (lf 123159329751244) (lf 945860934235734024) (lf 123159329751244) (lf 123159329751244)) (node (lf 16980598971) (lf 129749620613208) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 837769597188259894) (lf 114360350081062) (lf 13624500363)) (node (lf 103915996995733) (lf 1117015860944044078) (lf 103915996995733) (lf 103915996995733)) (node (lf 778327) (lf 114359142178836) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 801715506368626696) (lf 3260675) (lf 3260675))) (node (node (lf 14429659287) (lf 1135026965952036954) (lf 936856486981173304) (lf 14429659287)) (node (lf 103916399648923) (lf 981896881167351862) (lf 103916399648923) (lf 103916399648923)) (node (lf 16577781927) (lf 105014769680426) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 945832893064970252) (lf 3408183) (lf 3408183))) (node (node (lf 86441664369572614215221262) (lf 1117005965339246608) (lf 1062963874422947908) (lf 86441664369572614215221262)) (node (lf 4765294601) (lf 1135026966556016730) (lf 4765294601) (lf 4765294601)) (node (lf 16577880243) (lf 107758515617860) (lf 16577880243) (lf 16577880243)) (node (lf 3490145) (lf 6936723450620822208532) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 112163273506840) (lf 1044936275599491108) (lf 2483134469)) (node (lf 1941645) (lf 927840484519739438) (lf 1941645) (lf 1941645)) (node (lf 14161584277) (lf 860278797688422412) (lf 14161584277) (lf 14161584277)) (node (lf 17249050861) (lf 7231754255613330292744) (lf 17249050861) (lf 17249050861))) (node (node (lf 13892706443) (lf 927843788759089210) (lf 882798991627550762) (lf 13892706443)) (node (lf 65424633258007) (lf 8264979113515059462196) (lf 65424633258007) (lf 65424633258007)) (node (lf 876645) (lf 105015306240036) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 846751502910849032) (lf 3490065) (lf 3490065))) (node (node (lf 84628054252200188107194376) (lf 927825091356721168) (lf 945857082992246840) (lf 84628054252200188107194376)) (node (lf 4362575925) (lf 1008908577555349562) (lf 4362575925) (lf 4362575925)) (node (lf 15906726091) (lf 105015306551346) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 936849886958518284) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 1008889885857529880) (lf 1044943972181147718) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 8265123247394833252438) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2072805) (lf 108864469663814) (lf 2072805) (lf 2072805)) (node (lf 3441009) (lf 801722103438393364) (lf 3441009) (lf 3441009)))) (node (node (node (lf 2617434119) (lf 117658683621422) (lf 108857557303332) (lf 2617434119)) (node (lf 92484965266054652776169490) (lf 1008908577555300398) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 999917328870719638) (lf 945832893937762316) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105583) (lf 666607517547266056) (lf 2105583) (lf 2105583))) (node (node (lf 10134659219) (lf 119859854393408) (lf 7453331380370105925682) (lf 10134659219)) (node (lf 31339772813337) (lf 1117004869854494772) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990891) (lf 122609640030244) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 909801897425715208) (lf 3522847) (lf 3522847))) (node (node (lf 221195) (lf 7516569616) (lf 936857586761252924) (lf 221195)) (node (lf 1564855) (lf 123158993305664) (lf 1564855) (lf 1564855)) (node (lf 15906726093) (lf 105015709204536) (lf 15906726093) (lf 15906726093)) (node (lf 3539273) (lf 882782498684698636) (lf 3539273) (lf 3539273))) (node (node (lf 352291) (lf 819738699360550936) (lf 352291) (lf 352291)) (node (lf 112713566560397) (lf 1135043453861691504) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712130743) (lf 111057050501194) (lf 16712130743) (lf 16712130743)) (node (lf 3375485) (lf 936852086518677524) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10268778629) (lf 927848737702264884) (lf 1062977062656868388) (lf 10268778629)) (node (lf 8929061901273685835922) (lf 138552156323886) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 860285395295158292) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067553) (lf 6789167505832317108232) (lf 8658067553) (lf 8658067553))) (node (node (lf 12147925139) (lf 138552156643452) (lf 114361155420210) (lf 12147925139)) (node (lf 16711622839) (lf 9150593965840568942644) (lf 16711622839) (lf 16711622839)) (node (lf 1941733) (lf 882810541465698342) (lf 1941733) (lf 1941733)) (node (lf 3309867) (lf 7305577262904345001996) (lf 3309867) (lf 3309867))) (node (node (lf 6241624085) (lf 102258876825616) (lf 1062952873400926268) (lf 6241624085)) (node (lf 15369609413) (lf 123152819290176) (lf 15369609413) (lf 15369609413)) (node (lf 1657386792662171752) (lf 891820491177246788) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3277139) (lf 1044912086343974924) (lf 3277139) (lf 3277139))) (node (node (lf 10847144912192639614982) (lf 1008889885857677336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339913230) (lf 860285394489851912) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130793) (lf 127558315802728) (lf 16712130793) (lf 16712130793)) (node (lf 10939293760) (lf 8560199058696801173524) (lf 10939293760) (lf 10939293760)))))))
set_option maxRecDepth 524288 in
private def p33012 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12742404457893e115a200c4a108010ffe25083fe87730dbc1dc43bd86de0ef21dbc36f076d10b61b8842c895b126c25652af86ba4aba90dc4a524351c062518700a537129c94d52ab86ba4aaa960c1d125014afe346925aa52314e494852798b4a49e2931c37724c5490e27a9242a4b30d5c92c525386e6494a911c373244549862529260a42b0d7490a44178952105a1c1c37307051216252848487ab0ddc1ea43cf86ee0f3a1e6c37707990a6e0f3829a882312a4208440f8952103a20ac4a908290b4e1af82d285af0d7c16b42d986be0b62197c35d065d0ca61ae8328864f0d74193420583c6081213bc1e704ed09ee0f3827a88770de421d439786ea0e5a232c4a708c9118e253846288c3129c23042d186be0b4216ac35f05a909fe0f3827e84f3079c13c427d83ce09f2117c1e5045d0e661ba8398872b0dd41ca439186ea0e421c9c37507250f461bb83d087a70ddc1e9445d894e117222fc4a708bd1236252848c891312942444487894a121a245c4a5091512de25184b6896b128c25a52b786ea4ada95ac301256948ae253922aa4a3079c928523b86be48ea901c05124054af627d85c6a5771e6c365c7d30d951b6636c819ea57313642e347218fa61c8295bc06f0a420e6295ac35f0bbe047416a51e982de47a2959c16103094ac60e387a3030a1b563a386d4a55f187c19444b1893612c2956c35f023a0b4275fc79b0fa31f4c3e84e619d7e3926724817f030238d2724ce6102f6392275fce551c7a05f475f44b98946075434884b886570d74195470183aa12e228fc7390e01146e28f851b0ced098e0f08262a557187c19546ad8f2a1ab2908c5830e07484438152a9816a0942953c50d0b160af426581ff0d521eb2196c35d06594a961ae861f06594a8e33d86368443077c0428220a543077c0428226a37f46fc8d483a5231146fe1d5839f237d2ade55b8133025e3be255bcf43025a3c1a4e3c9eb138e4a8455582ef156d4a8617182e715a5271e4f589d9138e0b944e5529f8cca196c304529d8cfa18da94dc11f08c14a661ae85970b360cba905c36f0a72482c948529780820df294ac1a103560542949c35d0b2e166c194529183be0234113437d89e60df234cc4f30a6a0dac0ef808500821a623a7c7950e9d4a3e0d081ab02ad4a3691380f88d8f1e54363528b89fe190c2e346fb89ae136431546bd83a21a2424d856f06b602d418687970f3a1fb43e186d70e061fac35e87c12512094406480cb0b02160c10d850900b2021401a853509da089c37f86fb0f2a1f2c35187a90de2004c26581ff022217440cf865902b6182c19652898ade0d6c05a824ea50f1604942c7e10fc61ef2941c68106c94a0624d8689095d49fe27a853503be0214921822524fb483437046c382b21b0a93dc6190d1e19da386c3750952129c1cc41598fb61c320aac1550346056293cc0ef08750b0e1ac82c2a4b70d5492d52778e7649d63f68702a4e71e64367c7e30d9d49c608f8156a4df1a2424d856d07fe49b62c1926ba4221db230cc61b0c3213a2934c5430aed499e30e8644a4cb058c2415263812a0f4a930c621086a122292fc49b03a6496c257925d8e861e7e3d0879ea4b7074c1b452598c2e05a418c5257894612e292ac4a506ba18a433b525380a60e0a928c5a501de09ea922c4cb248a15620f7c4f103dd493e37186ab8fba1aaa926c049015d492e9238eaea4931bdc37252478756448a922c7b10fb61e920f5c1db03d5490e0ed803f03e149062998556a47f0dac1be523d8a6a155a3d9c6ed0f611bde3e587b289d70e7489141eda076140c891804703b613ac37b81ec8d4b1d3c35292398dd247aa37bc6e90d4a1d3c81d85032246011c91c4699844e1bdc34c874906f948ee2f4812905a948be048922ea4730dac275837c8ec31d843ed8748a46f0854757523587ee1072919c7610fb61b82918c04103be13dc0f6522f803e005c0478081245b051c0a081bca45717a40948460a453071c0cf84ad0dae1fb43cb52278dce1b163dc86c48d5f1d843ed86aea44b17fc3018676a44701441c15221821e172c09e921f8bf6487636687a10fad486e30e84888977128c25d52198a66156290bc37307c60e0a90ac6270651037e07080df037947be8fa81568deb079c15191ee882712a420946a98d521bd2904d2090ded484e32c85830fd648463f687ba8ea71f6c3b040078d321d4a000c007000214240fe520d8fb61bda3d7c53524191dfe08f81bc8d431a843bf469b8d361eba901c4fd24051c4e35087128eab1a6c3aa520f8eca1f2c3be46ef8dde1f74387520d8f621562905c3bb0ed21bfa904c7db0f61481e33e8582a40b1f74377520386e60f941c147698d4a1da2900c6ef0fba1be2376c7db0dd91c4638891ff8f961bea8fec79d23f71f0c35e51f98246049c01851f7824a048401851f58236046401851f3816a032a8f8c72b0fda1f7a1b3c35506cd0a6e14d80e304f527ae4f591f105da0b844ef51f193d62c6416f8a0293d70bac16e82e913d547be071859b04f547b61ce83ab074e3b5a8f5c1db03d9479e8f391eb05060a3c81551eba1c20a1482251e98cc6196c114832ca3cf435481c828922214796330865b02e612228f1c2fd023a05528f0d1e123c600d401c8ef4a3c74784727803f1c69478601b803d008638da8efc1d306c9) (ReplayFast.packedGroup 6 0x4d5c0bf818115f247942208f02a7232ba42658f4f25d205f41fa84431fbd4d86569936101464e44581536192ea070c98587430d7e4d829c8c68106862ba42658f4f15be45dc0be8fdf27224c5452253918a9e4e3e22183f4a71b09cc018535182c20cf49a8538b821a04f23afc6c10ebd4e268fd86daa70f1e3c3b753858f7616029c1c4b1257604fa9c0c44307e54dfe10d8242a6fb197433286448d6b156435a87b6a6f708bc12153798bc219da9bbc57107f94dd6311832b0b3f167c33b53738ae2093a9b8c69b0dc54dbe3a1879f09614db63b486dca6d701a404053698c4e0cb29b3c6970dc207c29b2c69124ad1fc605a856f0fe14c2e1a1930aa6c74b3c0644ae995d22b7a9b0c0c9016a2912993c33d264d4d7e05a80c8a6bb1254578c67f095d2ba64ba8af115a62c0c0e184cb0d162ba4978833506862b0c583856726b7187c9aac6910c892bc64ba8aff15a6070c265889511222c0c9ac8b0715e20cd49aa8ac2a6b30d0c998535789961244322861d15f14d5652280b50d7a4b040c0849101922be435b817324ea4d4e952821b25112bc64ba8b0315fe1a340e192e925e212443a18af90f3e187457884b0a6a3184418d477f894e1dfa9a7c3670c724d363dc873ca6971d6c3ce53498f0e115a9a3c07901952ba63a087c10e861dd435f8ae8a68b074c97452d9a5b2160299bc42f25354b560e8807908ea12c495d813ca5071a2494192c089972c0c4ba8adf266e2bfc265869115a61a2c19892f30e861afc3ba87410f824b5425d81d513b229149a1c0790f214b560e18ae995d24b5299bcb0312ea1a240e3833115a64bcc3a1879f09620cc499b8a44a6271a2c98953098c3a4c229a0c6cb0d754cfe0d9814ea67b0d9496b813ca67747dc16b5339817a0ffa578caff08ce2bc42105337a5e64cd63a087c10e861afc999c68b0ade1e442e8c3ad0b05132e5838ad306a225d45228b03061a0cc49988aff0ade02d4979873b24ea094412787410f821d0c3ba86bf038a1a041aa889511224c4c98d85830f2215442a992a10a12016456f86f9241a47fc57492050dc2132c0ff81eb0c1a174466c87a8a663071424a92e8a65f18a4246532d82ba0612995c46726530e1c2ea811708ad4c9e30884950cfe4c963cc93238f7218da990c11d05a94c7e1d992e78ada4b9a574c41915d215b498ec0b707fe0e942c1531b816a4c5a98cc04f015d4c5e1b392ef01914c562b79313a5e64b6c2c046d98d9e1b6236ac6d50fd14c460d281b302a14c3e08e82d6a61b0f04243530b8d020d9a578caf107824c262178484a60f15b41fe53058a420e5a981c1630926120e3078482a6030f0424552ff89ea4bf692192fba4921562975c1c725d54be61e280a0a5ef0f0497ac1730c52122a2c2c66d08c515fe2c2864b0afd4bce0e292f18d160d9a977c6bf0e854bb63468366a5d74b049398186a5d31a341b3925d095d4b9e05b83fca5cb08f411d83f4a5c747ec06552e18f82160a96fc61d09154b762b6838707fd4b6e3a287c6a5b34b4c25852d78d9a1d0a96ac0cb016e2ba420c8adea5a71e7c3e252d18fde032a967c76d0d6d4b362b88250a5971fbc2c152c9819a47ec36852c78d421d32954c60f09014a9e0d98156a50718e43dc8798a4cb4b0492fd1fd019548a628f86dea44300c4905c0fd02a5477e3d487968fef1a9c3cb47f58d461b723f9c19f0f591fc606485810fdf1b043e347ed816e032a3f5c1290bd248ac21882d901de09f23f1c0ef0b4a09f235ec35d0d791f8624d92288fbb077495347db88e248823e9c35524bd1f2e046920a8f870d6c95447a186aa4a0a1bec36b06f91e5624e926483df076c0f7425f83c2097a0f4c1db03d10da61aa8368849f0d6c127422383be088a113c1df044d08960ef8224877f0dbc1df4791839e47ca257c49b095d0b161ac82c483ff07740ff41fd83ba07f20fdc1dd03f509461ad825084970d6c12543bb86de0eea126c35b049907c60ed81f084cf0784133426583c20992130c1e104c11d1e1aa91de86cb0d541b2436386aa0d8a1b0c35506c110ae1b8842a87130db41c4442786e2109a214c3710851120e24e848287fb12841fe46d78e8e1b5a3a2c7470e891cd63a387348e4b1d1c392470b8e8e1c2a360c7470d81067e3d0819e8da71e8436947758f421dd23aec7a10f211afe3d086be8e731e843ae46cd8f421b32009c73900251bae39c86ea8d6b1ce435a47178e721c5a351c7950d451e4e3ca87928d671e5435947818f2a1e023e0c7c30f811dce3e187728eb71f0c3ad47078f861c1a38dc7d30e351e1e3e987868f731f8c3f0478f8fc61e3a396c7e30e591ea63f687a88d4f1fb4353478d8fda1e323c2c7ed0f091db63f6876c8e571fb4395471d8fda1c7239bc7b90e6d1ca63dc87288ecb1f2c3b246b18f961ac2393c7dd0e4d1e963ed87a48d2f1f6c34b47798fb61de232cc7f30cb11f363fb86588f931fbc32c47ad8fea19623d5c7f10cb11ea63f586588baf1f342eb45938f92164a265c7a909951e9e3d384ca8f4b1e9426546df8f5a132a36ec7ab0995067e36e819e8db71b6c0cf46d78dbe067a353c6d7033d004e35380128d471a8c009469f8d3e004a34ec69d00251a5e34b8012a58b071c24d84af0f321f8c3f086110c6d4b0e1ea83d308060fd218cc35706310c6e1ab831a8903)) (q (ReplayFast.packedGroup 6 0x1d3c1be4bff84122ffaa33c35d06be519613c827709b20084102546386ba0d7ca098d2aa8bf498ca2bc39d0756515aa2ad4551b460824a2f8c2ca8c3024c117545fa4c60e7c6e45459810a02a2a2ad45528b251761048c06a8b708246095459a4c60e74a2bc2091819515693183a5075635faa29c4d70409514637591eaa89f0d74a25c54b013e08ba648c503192150ee29a87a4992332449299223070601345f6943d17cd4d9e1058bf89c2f14e41dd4c9199222fe26dfca0f1a63512c5924c9180e6498c1ae835f24a6488c1c18015002e0064019820509ae136428b822f04fe50ec6df83a31b9232446668d31025e489a6dfce171b7e33846528d1f1a7e0db402d81db09e2021414680d526cd513626b83d0a8970b8c1738b62a87f3144a1f8c90a89300e40f7544788e211dc4d05445934a252423589aaa887128405e819ea88324dc172893a8d571aac37191eaa44f03541469226a87f05f46e1543d82fa30a2a1dcc6b281b31441d28be6a8171a8c374526386be33fe290806f040930fe29f926297f32fe467f8c3f28194efe27a81f12492486268ac087277d344627e92529a17020465dc01f015d2fe665d804709ee2fe467dc281283d1fc63f8818499ef01a41cb4cf5811a14e41de4c3f9a2233d465d804317f20a04685817f187e33ec68a82a509ea33dc098940aa873292417389b49a131b1437393f2987f05f40bf8cfb048230fa67ac0d701aa342467a943786ba0d7ca1ac0ef0b4a09faa19c53f0ad150c60268382a85f1bdc2aa542d83d2344e68980a8a8570fa41c1542980060014113871104c950565c282e7162d50163dd8582958b0cd45624d05861e31e629a92a097f332eca0a8cf51a0a0a2467d8c7917f1344e35886e498f30d74a024bf9a82a33d4682828d18f20a1467b835f0616052c5fc8d0b1a260ea467f4d13a82a33d4682828d28193416682821328522fe468983ad1a1550a61088d04a44f03e491381ee9a0b3414a11942519fd509e021940aa84b06d40d3844302a5508e27b9421808e507e0f8941b8dd250663a7923ea81f14541cb54098b2203742154d0599ee06d41af8671138e503ca0c852b1a16506c67f84f707520e6c0f88bf91a0a1ba403483970d8e1184a04844118f15026a04941d826203e2a0dcd0b06be271c3358663034e06bc22185b5087a31e46889257091204c44ea89d3091e276aa0cc35f19ee271ca0bc6630ce21822a07c0470086503aa0ac35d06be504e2cd8278a82318b41a8540f99fe50362218c78a81703e436286e703e150261ae835f019e035413b8cf4a80f1bac0f854058b6a0d42a01c307020a054aa00c56f0b014ffe1a087a0a7fb0d5c30887a8a7f70cdc08b85d504aa0b7416187a10e3a1cea9fcc68b262f073c98b53f78e8a1f322cfc5a30b3d4fd63088638a7e7010c0f453f18a06488a9f7c1d5023e495c32e8462a7db172c23685f2a7d715bc2c153e9834a104a9f3c5410ad14dde05e9376a64b047c0a84789891e183c33f81c726ba0d14992464b816e1e243c287730f2e0ffc32593d4a49f493c0f853e582e618a424453918cfe4e429c1c1cd00f24e0a977d2ef06d14f8e0b0861106314f861a692a4a7bf1a442b393dd869a19129edc5e705b14f6633f848f095d4f5e34992568f6707443d953d583a212c29e9c7210e5d4f4637586de84d747dc018826b05a94f3e137832aa79b1f0436853cba79628b42368a1aa79711bc23c8bc8a79305fc0c08f06a78b11d49e253c7825211929e2c4732787119c50f40ed8b9617da074c0ed01d206f29e0c42f08b92d4e308860f16a54efe24983bca77b072c1a0868105d20d929c5c07927154be605f92f8a6db045c9b653bb86364ee6396873ca5db074c97653b785ba25ea9dac1cf25121a2c93a873b06d14e163d49384a7670f541f953b1a3fa0322391c1170baa067c39182c2a75f03f40818030a7134e2406453ad885e1182964c1c32592060a3fbc49b08d6043c3fb84b0a7434e840b68276a75713fc2e353a980b207fa21bc43708894e9e03c813ca74349449d08278a74b03dc0e08184a747183c31c51e5a3ca06129d0c5a309114e7e0258080a73b1dcc3ce539b84aa49629ccc25506314e5e0718276a72b04a42315393823e118a9c8d32509594e361c08054a6eb0de41bb8486a6db17541615361879205c42455221a442055c0aa810323e9488603e807f23ea48829abc02102114d269a48770a65b1b5c3bb5301822e17543f952d580e6032a962d2cf019547963698732960f12549624b0386ae1cac35383190216094c16a4aff87fe0ff4283936d07792be611380590d461bfa07ac0f526592ba616f92d495bf189c115832c95a70d749ba4ac38a3a0e5a522c61d260125d61e084b7096a068432d848a889b1d740b1860f033e11342404897823a054a449c2292719132e2658b0291230d9c0c387f18da61d0a265d361112208cc26547b3816e0322265cad30d16028c583835512ea070c26588971126291405a935f0fe215bc98d86b723f61afc19a92750e821f1456192890f860da42c192a50a6a07cc16d852509da14240ad817302d605bc10c8af90092127401886a700ae0ad42ac87b303fd224656f9361160e159c5818a4515d2225457f889115a5225634884b4912325d40e18ae9099622544489391066a2b0c35e92c10922) (ReplayFast.packedGroup 6 0x4b26a239444a58f1cb418c52638dc247aa924c4c7085948e627a91eaa46b1acc91c52118a2a0e52717c61d090938a627891ea9c47152c1e94df5a46a37726f5c0870151378e18e827c9bbb021c29983ba9b9f0e948e04dc98a124ea26dac53523d649f49504d9da51a490a6bfc5e9278d352e26784cd08060e546a1c01f07a1342e01f80391c7d32f6114816f064d314606e828904ca32f40f847138e2613040f586e1241a0564628471384c250a438986e703d11bf6021830f01aa089c37e920d0e261b8413284c103e133ce27b8bfe99bb4b1c91f4c8389ee011c8f54c7fa40a1b8a628c26104be131c0078226986f09046148c51186e31fca118289051a320a63fcc7f1a4e05fc6a14cd382a2085c0a94c4589ee011c0f84c3784823144614823b188a30dc666c28d284532fe2da830a997b05643704cb5a6161a9c39d4891838a224261fc0dd0b2210b2586c2af05e91f6600782648f031d143ec42419852331c1208cc1042633b410883ab17e51c5634385f70fb21d141b446c58d0e0da2361c2a906a10fa61ae835f16120d0c5864241997e016c1578c3b0cd606bc36284c109e633cc1f48cbd196a342c12086c318e6110466e80dd199a339c2448263187e1c5466987811a6b11fc21646c381aa011407c86c304c509061f48cbd00b60abc1ae835f05de09045844d0b87d232f46858241861e09046614d0b86ba0d7c55485bd16151b1665f86c5187631cc65a8d0b00b60abc2208cdd19c2164406e82630e2a1e04237842a996b0a0c65a4d0b98e6342c06e844119b9342e639805b055e11046858cdd0076164413187150f0210b41ae835f1a962aa45558d3512c9352e1ae835f020a27744ef89371a6b05a419a92c89a17016c157844119ba164413194190e291b1665f80d5008a0a1c68580f90d8a1d3491f4d0b82623382666c3e119ce334c046853908fe10b490783bc98df50646374cb58476330a637c7b50ab1310637681fc985330a41ae835f0b3609e41518c7306ba0d7c2cd82790542330c0bf8ce69853094c61484f728c60a841518d691882322a614cc29008e31bca0f4c9789b213442974c918092342a637c35d06be0a04a094c6b8b360a8413c4c67893e10aa62ec4f90a5d315e1ae835f0b360a7413c4c29985231466268c8b188208ec6b44c4182fe3672619c5350ab20cf49484c2986be1bd260fc2e505de26ca609c01900420202606c019004e02ba5ffc047283647aa1f4c35d0a82518202dcd7f199a2ffc01c8c5107d231ac2788c9107c60f941eb805b1a96311469a8d430a66021c8f586e10dca2fe63a986f71c45016e6488c5107ae0f941f18ccd17fe00e463581db17f2498c1ae835f286e519c14081ef0dc21ba43a9859b28de09fc06780270042081426b822f181a304c1b780870d46016ca1f4c13999a324462883e307ca0f5ca1b8bff007231ac5fc9467050207bc370875306ba0d7c2cd827f004e008410284d7045e3034a378ddd02fa325a606cc6f18ba315c6338c410a6602346da4bff97f20d7c5ff8c13183e51bc26c820500ce303260fcccd007e010c0238c511922322c1f28c3698272fe45ff9467050250dc6288c6b199a32440f786e10ea6378c1f283d7186632d41048c1f17ce304c6148dc3810e36d623f83bc996b14cca2d4c33992231446f183e507c630cc637817d1c512ffe1f48bff17f130ce1f48bf906be352c6198cb500ce51bc26c820498a32fe49318c511b6935c60f58557a492155a628cbf918d608246e143e9999a31ac27881db192237246bf8c5107ca0f7c6b8836d0a0e47ac37083e91ba614cc3d28591087a37aa1f4cd7f192231441f48dce9ae335fc6488c5107ca35c45fc4daf8aae51443db4c5198d62fe41048c511b5e370e1d28c189b5f2fe46288d71a4c636d2628cd711afe37246668c6b09e232445fc926307ae47ac6fa86e10dca31446d78dc30ea61bdc68a4e23877a124c90c4df597f208246b88dc9199a31ac27891eb1bea2f9c37286f70dc21d4c6488d7f07ae333463584f11852304c68ad2190a6634526fac3a518d535c66b88dcf98d62fe49318dcf04120e946194d719afe32441f18bf9041231ac931823d281a37d40c08d709bc731ac5fc926328ae51745fc4d7f97f2378ca2e8c6b17f2498c6bf4de3a8be31aa6e4cbf9041230366668039007e011c6358bf924c62f9ca3d8c0c98d72fe41049367185a37249b38c6b19220f946fd4dc99b92368a635d36718d638bc6169367192237246d183e31bf531ae9b38c6b199a30b427a947f2422378c04394810dc21b943a986f7077a15642498e22a9033334a27c4f5007247aa908d36728fe333463584f5185a00e4a278d2323d6021437086e90dca483435986f7044a02a42ab85590ade19f490887c2a8ff14d42998d23289e378aa3ec30f285151ee6488bf924c651ec1d283e5183133369b38ced17f2498c666547b980e35fe1d28d7ea8bf517c5fc4dc9a6ce37245fc53bf8c664efaa3cc30f1a2d32465fc820b192151de2cd827ea8eb02140438d17289e3612914c53924524a42a39d47309e213bc66354739b4613dc676545589ae15a2648cbf919225152a38c0dd0d2d51be1ae835f01c609faa36c10f01da487690e81389b930e7c93183ab1b9151ae26f85c6999b51ac6665371a6e214a2a35c209074a2fcaa34c1f10dd2))) (q (q (ReplayFast.packedGroup 6 0x129c2548c11256e2fea656c4a70952355c95b8cf8978711245e14ca38a020144a154ca1894a12a404a83d4992b0e841ce8d9a991f077c276943a990309ec1974c7b85d231de09c92d706c910ae659842b18ed2ffe1d38ce4885710ac4e98d4517fe31ea63ec027021131ee5958dd1074238825ffcc7d085635144e98cb3195a2ffc051824319460dc463d853509e2076c64a87a5191e16446404c95807e13c49314c8f99420dc463d853509e2076c25284a9241a1e9463c8587061a0a8413e8027079e0f5c64a8c8e995b32cc21589d319e2325464783d719413256656839d192932ce6598bc513a632e42218d8e9967351425184a90842028c9c74bd597aa12445ed4c7d88562ffc63e8bff13a600fc2788cb30dd21d3c91f84431a353516215944507b2274c65c8d449a9b13c4a284d45885651141ee8da1030208f46b64d2181c6042268ac15904c1343e284805903f932e61d38df2996700fc7144cad894e12a41d5839300d22fc264dc27b055a07fa63dc4a7095214242838c7b256e3252636c9d318da32a2643c491174531b61d683a117e2352464a4c23984635246de4c1788ce2f0a5fccc171a9236ca1fed32d07f9289e25384a90a12141c68192b71b051a7e1b7870d01ba1a7a3a8c4a70952343c95b8dc08d4b038c13e442b885632b464d86a5197232b411e8181190d1c3623f8c3e8d4b021c4e984ed0a661a94651843d191e010491f874917f21d2a352c53313a611fc6e1876b0ece1d4c28f86a10f6230fc64086a518fa13b490c86330462321a352c9d309da31e490c830d0c5a18cc64382a106a110ae4e984430882289c636808503be1a9470a8e0b1bc236841b8853909de010491f87490ea248343bc8cb319d6351406e85910856004c3d2844900ae14143868dc68d4b274c2218441144e31b43528d8909de010491f87510dd648c466a46a58a721a946ca847f1b861dac3b3851f0d4230fc6978cb319d51a9629c84ef008248fc3a487531b861a9466f4ceb8b36038c151827c99670c349504c6d9a360e9c6904a278882110c05186610946129c33784a5046a0fcc5138c6d1b3636546c48da108fe14cc5c88b991b8611ac234876714122e743508609060230fc37a8d2e98db274c6368ceb06d61a9494b4c6d86d64a5c3a586f70e921d4c4e984ed1a2a1a9466a4a2781460fcc4e986610946129c33784a51bd238b47108e0f1b5a11fc277804117222e6491f846b08d21d245048b9d0ef218241808c3f0dea3532352c03f09e21a924e9c9d3144d30c6024808093a7274c61883e51bfd30c62218cb31c4e05f463649d39c36274c2218cb3025e30c46bec50328611a7e350869e8ec33afc2fd437d8ec20df23a6c5330efa1a843b2874d077a000c1be49d393a6289e6d38a271c35359e299847f076d352625384a9287d289e5138d4894332b6c2488ad893a7274c50c81b7094e06a4254843d0886383470d8151089250fc6e64d4987363732678c4a7094a12a41e783cd004e137c21d4bff894a12a4514c09f0a960f52228c28128210fee2cd827c87f3114c22883fb07f21fca513c4a709520ea41c980691861286e25289d893a7389c25184a513b233c450d8cb30b8628644e9828d1a922dbc7068a2714523732513c4a9094e389c50d8cb30b86274c1468d4916de383425285b507262cac0348de708fe511c5134b6f894e129493c4b2b894e129425483910726135c00f83d49453112470d4a1b943633c432184431c66369c50fc4f517fd286e50d85c313a635f450c8e1b088238342248dcd143e038c6a4828919e1287e25484a7021200541c94a1b9afa389c0bf8cb284db0b5416b826d040613a24ecc9d91446125451449d98922124c51749d39c4e286425184a513aa274c24789db0b6a27642348e1a9433128c25384a516de359c5958a191436389c2478a210b6a170c50f89d105d627ea5e2c4a30952107a5b9c0bd26e52cae0db81a916de054c71384a7094a2cac5b985b51c3612442398bc296e7125425384a516e52cae0828d670946129c57681b70cc2128c25381a90cde18240ab8bc905c22cac10482d697834b4c2574b7389222f125b7c4a716de0b6c5b984a7094a2f042518bc70d1a12443e94b6f85b6129c254945d0d122dbc5b3925b0e861e7c4cd84a50952129c5d6849125812dbe34482db094e15b42c187c70e8a4afc4c28b6f28ad517616d84a3094e12a45d78b7113421a2c2b681cf28b74b841b454578d124b04969d2d30b051ac605486b10d392dbe25384a5257e12445b752e1a5c21d029a6d34d0c6d511e0db84a3094e06a425284a9288e11b42398479175e286c5df815102ae03cc08282db05fa2bb45958b7102c6071419f868706ca1d0c39d87410da61cac3e081852736124c5a88bcb28ae153c5e385270ada15f2a2bc6690cc24f72a23c4a7094a12a470d8c2707560e946f98d9b1b824adc1c983911a1e005402b801f0042133426b84d903ba0f5421d83831bb6381c1f183e506de38547108c6508fe14cc01a8087077a1dac35480131b92035c06e82ad19521bd46a0527986f249e2a22c4a5095214fc1e6543f80d20e4aa1bc5cb021e1a1c17783690e7e1b2c3c387d1027a50a622b83a50bf5507e31481730659506e1a1833d13dd4d3e340860f269d4c160379304a81b0d2c95553c785fa0b5a9b3c17d1ce9) (ReplayFast.packedGroup 6 0x4f2ea608a0aa78b4f149e55505a37a475c1d28ee88c93531c3244c77821e31daa81d5032a0a249aa81c4732a055416233890eaa0711b4485550186862c12a7cc343148d19d619f8335158119ce33a86670ce6197ca7c54ffa3860e7c8d654fd8122023c0de51bf802a005c06144578b960e1c8df8456a9f709549b654f98a3608120c4c1c703115036134940d29ef06ac16a54f5888a16642e354f38756391a94cd2990b8d53c60f281e711ba51ec45c53f5a9ae228299ec2ef267947c68f893f4a9df042c16c46d58c1e124c0b186d48fc312440b187e0a9db068c16a54eb89262d72a74c38709624e7499c54e7820a0c0c0aa54e5838a0cfc1b2542989b2137c2bb533d821e172c23c81cb0d0e0d0c3d0933d0e7e1e1c3e894288dab061436a92a28bef04342e685f6a9c70ba426554e183461182a6fc43108c153762e593fca9b706ac90d54d9809e0422a6bc1e303ce0b4a8f2d3e3067a05848f254d58a2214ba6e6c5751b995336138832aa5774aec09b4129825253346bf54d3a98e13a2a68cfef1fee0e7c72f54cf85d231de0e58c76a99b169416c54518a4e514263bc0f7067e31daa65c4312993118422e81270729531e1bc837508b951461729450a98b418c1cf9056a69302dc9a44649a3f2118a2fec431253517e62fe86490bf11d862e6945104aa1d843e7818d0e3a496aa61d1d123320e748da54c188f22e8aa5fc47508f22f729a4c117269152f630781630c6e52ee36a8184a6930e1c2ea9348a43b043c09b45f7a43a17daa5cc685096152de01380210185433686683ab217552d609482d883130d140c452b1a56212baa59ce451eee0eac7ae457d8afa511c2fe54b180d21042a57c1a109114d269a483fea95b0bbc1718b36a9573fbc7fb839d201152a60d582d8a94f043492d54a58d1212c28dfc19907fd3bae8df8eeaa9470eac1d2904ea94339c482983ab20dd493e927807aa93f011c91f549d8a1e0e227b6c12905ad310662086e08e730ec439c87c49ecb3e0c7b2839d1ed9526e7c18e4d074a3db2a4cc47527a9525e77991b1073e4712a17d42f0dc947f68fe80c4a92b0e8c8dc5493a0120a34882546d81d651b2a48c1c5291f0d0c3d054598f1e1cf291ac03f246a51628c7d48f231e0e8c8d5548f873e0ea48e0413581ee04d209fc13f1cc5523691983bca4e7010c8f5413f851a3a8a09dc13f031a04ea0c4c49526ba49cc0c44b078cfe2c1aa45cbd9146211ac5e6548992f20b844b454878d0e4cf2a42ca0105da2e126f1c2a11bc54cf60e5933ca9070134040548180ca1192a3fc6850ec151ee0b9832ea43f173490f931aa8df0d943c085faa3db043c0868b2c9dd73bac8f68ecca8db0c7c13e4ae9821a2ba2a33c67b0bed51862e6810d0fe5480634281cd08ee12c20fed20103f9517ea2f94611cd60e6c736546187460ea4827474783a61d1aa22c0172889517e7399055073e417a9a5d34b09611f5601b8e6a8eb71d6c3ea545d870e115a9b7c3a50756463a3a3c68d26de1d1a3b0c4730ec212c2a28c5cd0bf5484603492109d7f3afc25854478fa21efaa22c01f0101510e03483948d5700e4355469f83c21a7a6b8c4f51ae131462c88c509b3b00fc6ce46fd85161bf2914c36f245150de238946c8e47127c39147f7839a1fda9c5c46d286d489e0219226a70711d49c1531b83924e2a98ac68b262937fe0e7931a960f0cec58344f98a2213e26f4cdff1bd1371e0e88dc6a87700fc8f54cf1808633c2a15c041247d50761ad9442a6bf073c9af52e983a24ba2707c1251c1d4f1e08e93c69a17011c68553e3867a4f8a9efc61f27bd4c2e0e2930aa6bb071c9ae527183aa49c294bc36b252d1d1e346874692eb10644ba53c3a7860d0c19a88cea78722e419e88f0a72b021429a8224a71f17a49ca53738a22144c33b4b0d850a2c32996c4fd28614c7627e9222a56f1254941525b8b9a0b0a924c4af273a0ffa918d1bd237611fc8d94e339cda3aa41498e589c5b136c269852e9c4f01b41c94e1b8a860f5227cc53b09f213a270ac06b0379383e10082d6880302f42b884009c1b38347df82891f2d383614a828b2059382e7058e0d1bfe0e948ce4e0d9bd23b22705ce0b1bd23b12705d1871bff0eac1cf91b89bd33b9c1ce8ed49bcf016c6b28d231a8e0c3c15787128d571aac03d48438b3e09f209cc1cb02712106420884309d136862348da0852f095414b4de18ada02dc3a187410d7e1dd43e0931d019537362b984e89b8f02d49d892c08fa71a343e94dbd816e15b41ff4db38ada515a6d6c1c7030d369e17282e31459368634280ec99671e8c3a292be8ea314943a88cb318ca10ac0be8e149b1f129c2528491172136262478a108ea31d441d08d891b1e2f165e28df29b1f0f946f94d3581ae34d26c4cc950ea135b614e827a9a7b035c06a8d3c9a8b129c2528d1b8b3210ea683c0d7284d33e62cd85c699e30a4c0f84ca18f4a14c46504cb988fe49246e14cb387421d42513d27d25211d465138750982300e47144a27944e35246084bfb81ae5072106c5070a121d4410685090a0e289e1d68bfa841b289c2838509041932b602180f8841b35241068d06944f14242838525195a31b43a883a70886289a656c1b7035203cc0a985070a121d4465681310cde149433086090be2128c51684a7278530461048d0697f7)) (q (ReplayFast.packedGroup 6 0x128424e808d0a720efab03c051015d581629a92faac0708f46b555ff89421274aff4e31847e38c2afbc0492bed5806047809508250ede250849d0a660edaaffc087077157f690795fb893a127c06b8428abf3039401855f7812a02baafad20d0116089c0b2869680f7571c1b381cb00f5485e2809216abe7164413155f18a660ef2af7c6930e01570e05e95c29a2b0abc0f487130dc2131c68a45b38b4e16cc6e655ed86be177c33b521f88f2487a711c09f1c4557ae03795eaabd34fa425b54c583aa12da85cd0b921820e9474154a3abd2528ca6255eb8a420e52af4ce771cd60e7473655e78bca118aaf2c59f04f1578e74f8e9707363a522d0c5e10cee168423255e18b2e165433b52cd8c3e0cba6b0c0bd2599357e6b08d5f037917662ed85d909d1577e34587910fde4faa9d3c36903321cfc36593a6aa971574aa555dd8ada1602977c1cf25dd576e180930e8d5f37ac3578ddca5df4bbc06553a783924e9a96bd2d72b014f5634493d487970f2c20b55d98d064f543cd879d0fa21f042f995d78caa160aaeac2ef257d574e2ee8462aba314fc1ea55cf8a3a19daae6d3730a5d115e2368456ab97073cace4d1b9a361112ae4c56f2b05571e0e78366ab73149c2b795b927d957160e7868b1bc20d9a381c56f04a21c0cac1c6832b05570e2b893772b62094222bc56d0d06149c2c187bf0f8a1e1c22b55c1a5de032222bc77508ad56fe28a852eab7b149c2fd55bb8b9611b4a2e55b9a88e160a9a4c56d269155861c8839700d6104a38fc18d03161c7a161c73f0e761c843959561058556163419584ab6f081c16c55b585fa4c82ad9cb7326ee56c63ba87088ea31d444e9540b83b60164a0581e8ab5314041f18568aa570dd4ad453cf813e512c9e7803096ab2d54a954b878d1219fc5c34b799706124c5bc55af979e124c5ed55ada23e0e9c89e55a38452568aacbc4f72b2d54de3429536a9bf1784a6f54a785ce529a094c5e902514ce62b89338ab5717842fe4f6d8bd23db21fcc4a107f1113624e844c87fb12841fe548180d25202ac4d589294956a628c84e8a577073495d4c87990e2e728dcd1b9230e0e848ce51b9874e0e6c8dc55a78a2215daad2c1ab0911568e0b79552aaff55fc5c05599ab325602ad0c269255d42ae29985352155567e0828154aa3f14642038576aa37547ca8d559dab324bc2acdce41073a392a9c5c1cb2715566696d95789c2f023470b559789e613bc83f559589e213d427b91b0ab27035406b8e9ca19b01643554bc18d122f02744d0cd1d11564675d9179075645424f1c2e513c549a67cb812d2075102e2059268a85b0214a16558f8086395aac6c4f503e11ad629a80850d6a02a2ac5cec3230a0eac8ad55898d124b4a970c68b25c24bcaac3c2e7162117de17385f6ab0b529429392d2ab07149c2c1550d8cda1464a64950c9b4f074c0e588449617369c58582ef13cd56063458368aaff2dc423889feaafb118c9e2557b85ca0bbc4f055798d161602abbc39f1ed54b6634492d8aaeb074c34684b124ba4bb2ab9c12f1f8d55c696d92f084db0be4a6b826c96ab0d0c19a8b54a97718440b094baaadf183c0b18493090152eea5d86389617369c59949f393e60b8c5854b5986860cd45ac556d946a0b8c59c556b89fe33e2a69c5fd29a555a634284691d7e3682ab3c97f131d55961cf8f5e8e6b06ac0d980a123e91c7e38f925a8e4b0d5c2e682e104aa1f3439287352ac7496cab0c1930631557e23c8eeaaabb1e04a33413b88f204eaaadc98f068a25a29a8c2550f921cb49f152c780c207fa09dc079027531de2388c7692ff0d0c19e897e8e3f4b1c38f51f1a3e24d42aacc1a324ad54de3439536aaaf19249e246d5868a1b52a75d4eb16c9555633d81cf05d64ffc3c080ecaaa70d24196555195aa0b8458d4b3d8c1e2cf2aa7cfc721a20a34819554d83a612c2aa5c56309d147f68fe84aeaa8f551caa4d549131a0bb449d554985d20bac4a45547899625a41778934a9ef0bac1728a36a9130b7452953b7a76e52244c653b7a76e0bac1728964a76f4edc265549d84d253dc195546f8b9a0b94a37544180c252724bdc97b28820bbc173897892f726344a482e312f5551633f9248aa870d0c19f8976a59304ac96455418fc633ac222553f803600a40574cbb802a32eaa9ecf69074a3deaa9dc1a305ad544e7719513227127764f782e513b954e67cb803f1e0d54de33d8b82a47300fc91c44eba25a13ac8a25535869209a465e5533a01a41ec1469108aa6308a4050534ba6960ebaa97c255164154b6492847510950d963438364aa572cfc19e8b828afb149c341857ca917522ca96952b145554b623b8471178d54ae2348a1c873314641cc55298b3609ea5a0c67515a20ce45a0552789222deaa37c68728dd52b64f482e514015056a569414aa4b10cc23055239dc646d41d291d0965b172c2e68b2c84d7383c1355521a34e3ba41cf91bca31f463c7765493a92641daa6ec49f29b9547ea8f83a7075a3adaa8fd15907523b02a8ec3451711546e8be915507563af2a8cc545045d545e7719199073e46d2a8acee323320eac8e85513825a4002a88d38f2789543e27d94d4a90b5214568550d8a320e42a85c023003e005410091f700e154265c3833d1681541e4e5834514092df62488b7ca983417c73983a520ed) (q (ReplayFast.packedGroup 6 0x318492186e1241a2f9402d8353010a49fc63c824701b100360068e1d047a35dc67081dd1a7e0a24a1141dd86f630a41ae835f19d6166c6528279054205ec6bb400d86ba0d7c0068d3f0b36338413c8281284500366708d691a3e13cc02381dd03e21b9437b800d01460dec61b87250c5a07e46bb830f1b0907e61ae86c283bb35a468f804709e60d7414082891aee0d4431681b9ac0a47aa006cd691a3e31846708d051aee0214020853509e60dac5f2805b036a0d740dc8353034e06bc228920d18f24e5418a8317048e077497e862d06a20a946af82af001907760ee825904ae1e940fc869688a30d7437087b103e211443924d059a0a0a2490686e1248535a66b4804719c135a61188d7706ba512c6ec84f31ad208cc6308ce10a660a2497e833d1b0b11046288e049ad308c46bb837b194a35a40518c369ad305ec6304d518146153c1f84d2b84aa434268bc4a726f1175e35185d69a2b13442b44cc7a82a28c2645c4f72855033602595f8818f031c0c780cc989b1a0c39f87410fa21f04aeb85fa8ec311cc3448760980f06ac1954bfb8d02058c249889097c3073c560c0b7258a36f2554c33525e605849dd4a398c465332161c33b0585259e2ef8608896311d4258488f8ade21de34492d327a921ce46988d1006120fe41f883d006121be43794e3141d21be17582ef1399204e06e95f28e5f13c40f543d38a7e0f4a389c9f7161e0b7c563452d8a5614b427446df83ca090a356c3ed2ba20fd22aac4dd09aa14ba29bc4f709e2449a264c4e309aa15a21f4c4d7099e14ba189c5df261d036601f81e90dc248349ca8315062e091406c82bd057614d427a803f03d21b9437b86e90d664bfc05481c3247a067c33e87ac81b314d427a92fd001b00fc0f486e1241a4e54122853509ea1b9437b81590dda1bac0ee9235247a070c33e80d903fe003402f94670dbd0366262850d04c61eb406c819e80f70c4c6b482311a2e08f46d4853504763134a3a8cc700f60a0492186e1241a089c37286f70dce1ca40ac805b24fe091412384f5007e0d3c0ee8be106a60d7c15082a9054a34ac6458d51062a0c5c06a82af04c613242c5869700be05e40cf87430f5a0fa458d92f10aa90fa6340867b05e50c4e03d8281198e016c1ae83131a2e512c11a82331b0a36a4626853309ea4bf4316817b19160cf415382a307d21cbc6a8431380f60a04663835d06be0c4c1878d2b286a30a46c8803f18ae33ac6a88c8b03d21ba43638bfb1b2d0c4e1898d2b185201ec151817b19150c4e03d8281198e016c18985371aa20abc0f584bf0e2514de1898cc70a6e00e4409453780f60a040f48cc6862701ec1408cc700b61b840ac85370626354229bc2af1a2a001412f43138dc20c4c906807b25420a9c61b43138dc2056403d8281098e099406a82a7191501ee663805b03ba2f841ae835306be518c03d83131ad20a2451c8aa9157621cc15782bd057607d46a88213042251cc6038967158207ac01c81cf016a56042b793b50d161b843a1873b033e1ea429b95f4862701ec6638231047608f468b8c4d1b520c4663c920d0dc248e203dd463198e0d741888c4d007e01ec1448d69046208f468b8da909ea48e437286f706a218b43924311846608ec92d407ba8c6331c1ae807b061e345ca258235046636146d48c4d0a6613d419e92fc80f70c4c1af835300b62f846639463062235440ee8d69046208ec11e8d17189a36a418b9475248649fc37086e9048e1ab443782bd03ea1a5c43b82130422368c603888f0af64fdc03d486f998e08ec626947500b60d7c437940b1027084460343139026518c06e84411b210c4615781e9146e2aac37086ed02b2259455a81cf016a15bc345831304c6002c0b280d903fe067c36b850d0e861f3418895c6862702d40e784c50c26162c0ff86590f521f3402f83129027518c663805b03ba2f841a9835f191630dc06a94751026354415793f3146e2aac43786e10d2e056402f805d12ca2ad413181cf0ade1a2c309858b0f5219643e683138e761c1c36b95c70626093a409d4631916331c40994790c0e489c6d15479a8c6322c06a8cc7036a069c1af830b19a651cca134813986e51d4a318c8b01aa331c02d8211180e502c03c8812a8cf162c3f9525ba8f235a26fcc4032421155e27a85572471310619e8b3a8e5f0abc69547258a6a156238fc4a70952586a38ec4a3095210846fc47198a0250ca25ec3df2c0d07f638c84bf097a07f41124719a3d61c6437084c3241a089238ccc4123d50b0e12a82c30e5e4f8a161c6110cf60954170871d0fbe18d42e687cf0bea1c6414b946701e60b0c38f87a10d6e1c84a53925b0332042c0cd87250af211cc5bf8a0103aa054403980cb1315558e0ea81528e3f0b8412a871e8e3b1c743959562a72312540e39390a4bb4f5492e9580ac3b177422e45b98b7216a4274561b8a2a0e42930c1ab24c1569621795a5275905b60b8816c9627585431a49e596260bbc17289e4962727f41738b12ac3313fc2b4528da7e6010c06a928cac2f05cc314832aac2b1fa43a28366ac27145467b56118f0217d2b04c37709fe58220b6c16d00610c1e1838154878f0f1c242521f85ce487a5c8c49f093a2e42a70c5dd29c14cbe0b9932eac1f188431284e8ac1b1bac91c560b8d2612d23c5c6eb0f15582629f84e8877f) (ReplayFast.packedGroup 6 0x1840158f210082021c287869f09e640b483c827b06263172015c47f06f20dcc2228105077a052c272802f09a600ac00e80af07ce41e43a6870d205a09f413d930f0626197433293dd0b8d143e1ba905f0a1e0184272802f0082021ca15869f0e9240b43768c9a8f570a0415182a921de455461f859101ba1e0c38b86eb04ca07a40f5830f007e13d485e8f5f047246aa241c37306ea469c8de839d0906475a3c6c34315891bce25c95ef0b8d130e11d83f2895f0fdc2104483842a0ef2216c03909ea36ba1dec4e5005e0dcc1ba8eeb0426082ca2f83bd055a10b476b912d2312427401c84f7055e43d467d827a885b0ef4156837306ea3baca2f820b042613940178377085a463c2578ecd1dbe3abc73e848309ee0abcaf1827b04fe0a04186823503e2289c74544af855a1394017837306ee00e41cf91912246426415790ef04f609fc140830d095e49f40f444af846a4a4485e442d877a0ab41b983751dd6082c1098e2d09ca00bc216839f2246426415790ef0b7a09ea216c37306ea3baca2f84f5077a0ab4105821309ca00bc7668eaf1cfa120c15795e304f60a04a3443bd877a0dd41b98eeb04160ddc1bc842d231e12bc1cf91912342426424091a70de611fc3b48cf5046a42f2257c37506e60ef4775945f04163b3473e848309ee12ba216c3bd06e60dd4775945f041613d42168ecd1cfa120c257c48128321bca216c4f506e600e41cf909909021bb493143bd86e60dd4775951728be082c7168ed72312427427b84af23820dd41bb91b30a660dcc8c4803b06f246ec918874d247e1d24376875327520ef4262800f085912be1ba909d06f246ec1b9918906ee46cc25783e7237a3da4a1587490dda1d4c9d484c31b8512be0178025005600744538be5107e01e440f44ad84d20b4c1688665180d120e01d80471ce5120628792c6831b0634479848311c61a44240802506e60dd43809387107630c44778e2d2abd120e0c688f328d6237c24080a311ce216440d84911b8d1206a5c818d11e6159c4694453816a0744064444d81460322225c44b09010fe60e893b1095d06360c681c3103506360c6878d11de19ec3f088d310f221641ad8d7f095a238c1fc87c90e5a4f8c12987cd02c22c1c1bb83790dae518c46d810f022e20ec451844d11be121433295b4889b21641ad878d11de35fc33d87e111a621e425688e307f21f340c68161160e1b5ca3188db0f5a1d741ba84930902113422991bc87f3127425088df12ea235a0c6c3f9038220ec0c693d311b506361fc818d26561e34477867b10f221641ad87e11afe0de41bb88bb265e237c24e87ab0f0e56ea1fcd32b0fc20de41bb88bb265e237c24981630f1a23bc33d8d7f10b20d6c43c849d0f5a1d7424084830eea1f3458386d728c60fe446d5463821652d2995c37906ee22ec99788df0926058c3f0878d11de19ec6bf885906b621e424e87ad0eba120c32c870711ce206c3e592888fc30ddc1bc8611265512b643c878d11de19ec6bf885906b60ddc1bc849b038e12543f084ad0f2e1e7c3d693fd265521e6a6688588fc311a423b88db27a620ea3c6cb07270e238c33f849510f2237c307946302c6519c46d81c7093621641ad84ad0fc21e5c3c6848108aa1ea4a66c56f11cd2c1e42c80b5103521e69c388e306ee0de499785bd11762c1c43c53878d261c04a53491fa70e247aa5cc37306ee0fcc46946d9821a0d6436c93a4a96b0dd41bc845e923f247c49540ed8d0603b2a53c02f06e600741bc84450b7a0422a3cc65b0909247e248891ea8eb3c7c23f8f1aa8d70ddc1bc8e2ea64f4c9c9ae53878926125448b4795a60e4e1c3ca54678bba531a6bfc37506f217342e588a31afe236aa31c37908e611d423388ef1076364446d53f788e656129e9c37506f24f3e08f845ea7771afc063532b9176183c99788de8c970e1c99584670c95462e1d2918aa7370fec3f180eb24354e561808896958b0cfc562475b88f211cc4ea43af8eb60eba9bcc47305d61d1a9a5d2ff05ad46fe20491bea5ff14742f48cf6a5fb05bca9852d38d12149c239934aa58b071c24892b0a4ff14742ee8cf6986f0f5c61b453b8a7614f433b525b8aca157c27452438d1e18225abd509066a0d0c5ab44cf899e51aa6ecc0ef245527a64f48dd905c60b7c56852098246361282cd44b06924f3a70ec5dd2a493846336865f0c113816aca959720b213b482b433b940a0cec4f74dd993ae0b745004b45868a2d126d4c12308c127a655a89e905d22c5a1eac4d707a9368e2ef82d88fb30c3c3ec82269b2f1f8c91d4d91823e36162ee84609aef02dc23392dd273a4f521fcc35b07f24ce26b4c1c7092212ba6a5c1d1297134fe2f494b48ec3149c3b04d1f867609549cd93d326d93386290820724760812652c4031c4d318620195ea986f352c2018383002a005ca26839497cb177caed46c38b9611b4ade4451866a4bca12bc2e32b3107762ac9209252103660b0833d030d00360068d7701b208f470e40d9801a35dc06c823b18c1036667084f501b20d740068d7706a2077431681f98ab258343db41dd86ba14d42998d1f28963762006c00d194a05fc70840d981b234fc0ee82a31949077670881dd02fe35da0eec0d9054234fa06cc00d1c2203646bb817f19490036006844300f5036611e8e1d0462347c67082810476))))) (q (q (q (ReplayFast.packedGroup 6 0x2352513c1e7055603cc513485d8632217418d4a27866e1a0430881e5038a4c2c0b087430e7a1b4c3dc818310be18d24c4c02f03ce07640f181e504aa428c813908321ce0c64749821f03ea304401c95f50dc124ae01c940a924f0b74695492389ce135414085c6818f079c0f180c6923f369c47081cd106d221e2c8947d18a121ae0f381e303ca0ca41938665295121a6341802f0ade0d6c0f381e511860ca4193891d0c16056c24e946090cf153c1214863805e0794941885f1b8d218630881e5067a12540b092b725d6217e2a780a30485217610f87dc90b7135427181e50ad254fc121485782160b4242ac5c927f9214e344856d25961eca428cf9d050e40c2417c7c123f6078c2b687ed0b0601cc423480f86b2079c0f181e521c242cc84883150ff70c5c15d82bd0fe51fa62e482d88f43073c451471ba05640e41438f928dbf206419a881686ef073c3458886852f149c97042258d16073c6f0930a83fb073cac040b183ce07941a692ae80ef124c388402f90ae01dc435834300ee21ac42b802f10c202cc0fd402f90ae219c03b80b110d61a2c46188550c2200bc1bb40b38fd21d14985402f918621543088857038a1a2c1aa849510c6216c4ba85bd10ba21a4250856d005e214c2e682e50f521ceca47402f90ae0d540f381e31a7e217c2e587a90e76524401782db255a20ba058c86b10ae139c0f384d503c621442e383410162218c34981c501661cec39e872b0f7207ec43088c310aa495c9f182550346368c42941fb89261c3a063c2ff0a1d02ce42b834103ce078c3d093bd05b60b7441792ad10a502c642b935910d501de14b871b00ee0d3c320885124ae218c42b9379124d01de433880f10b6215c38d868b2b8e1d0c35f86d303ce0794957885502c2071431687fb03c6159c36f80a30306248c9be882f278e214c9fc80c7016202cc03b81fd006e079c0f181e5016202cc0fd90812146406c14680d5281507ee0f381d90a6a08940fd86ff0f621a8c392825b09ea409a0fdc1e703b2078c0f2920d0dda1a5c11290812146096c0fd41fd83c6079484a904d03fa42da38dc85703ce079419892af123e215214bc86710ae079c0f281a1259a215414b88630e36247e199891e924f16d4434471b83ce07940d092cd10aa215c40792e90922114442d88610e861874522848b0eea4c7c42e429783ce07940d092cd10aa068c0df885710ce1a2c0f181d5105e058419a84510e7e1d0c38d86d31246060c051885b0ace090c1a7885105d20a5c4298d3f05a20bfc42f8c7710d1248e07b891f8b862142461c1731185245e0f381e506964aba3c2c3870eda1e141ff865528b9244e0ff84c504c1243e23c94509217025498c4907a60a23ce97f930e91df176c29148df8d024d341b148dbaa2e237c46d839b1da9239e057931900924c92471c231065d237e76488db87460ea48c348d7867a2b52469cf4f22ee05f47ef48c9838e07140e189889187079c0f28629065d22ee2178d90916707140e18818915b125431c40cd803a06cc05f80c102ae03340a948a7838a0d82451c68b28b5222e4458eb7074a4562445c39f073a3b02443cde12b01220e03c92ee90ff072c96b813890f30e9488d44d38d1a134a432cea9073a3aca42cc39f075644ba426c58303e6211e292821890830fcc20e481b882e1082393c56f10351b8e39386e2907f0eac863481b83e609423f0c35502c632d23efc5df05ad1f2619a83668de71a0c272c527243d13860e5958088cb19b423244db9d9e3b641ce8eee89a732ccaa6444b8d0656e21bcc1d124bd0dde9a6930a86eb0d2413482aa86e715bc9fb418d8ae253a2062c6b7018900be1779490804b0cf4959401d804a0dd41bc801d298e117c32e81a324ae1f2200ec01d06e6134caf7892306e6007426995ef0b6a24ac2de888b1036063424f84e5005e0ddc1bc87e10cfa112c9978485119209f430592b5116617549a8444b86e6007426995ef0b6a24ac33e87e10b7a222c1a2881b031a127c48f891702c6183c94e87e70fbe1d7422587a886e7119c0c6c01d06e60ddc1bc844501e60414441818d1216071c26985b51226125433f8345297a241c99788c319d6479495a82551159134e00e9503031b0de41b98445020a139426986f2803b20fc0c684e109b6134c2728841005e0dcc00e837706f21114a538109121e170c15382a905460bbc4898343221a443c868911720661a7c889483fa94e11bc236884c90770d0c5fd42658b22099240fc1ab02a5206e1ad88648fe31a2c2c147e18ade21923e4d4670f9211d423c89268f934f4ca33884708e621323d5c7f12b8d1c460e2816303091c3e30786810c6d1c369dc93e28d3f011c27b8cdd0e19143e2ef82d2877b0abc1de881289071bb424043bd8e1e4814240426581ba0c3c132871125210c763a9874928550c4e8b1839d22f900ae0ed84f50a664f440f84025877a13940128373003a0dd41bb83790906020401591892322468482a847f088a1eac0a0814b08be448c189828f050a4554877946d19d64dd4186831d120e42f41c387ca86270dd41bb8379110e220c9ba8485070e06b4333841710fd00ae1bc802b19e641c2015c3bd06ea0ddc01591b3073a08548e5402b890633cc012801d077a02041bc8373088a04140a584e5005e136c1ba905f073a41ac83b820f2032) (ReplayFast.packedGroup 6 0x1854309824f016a02ec05c87f901b6429c40e82af0ace20549be82d2822b079c0f2808b255e00bc46388b9038e205c05a88cb0ade4a2438484e50f3e1afc97692c10302032206dc1e52036079c85181e3210207641098211216a3a0428484f100721b743d386a3240a096c9d4408b805e045416d808b11e224bc416856f0d16073c0c9408b858607141618681022a0b6c0f381e506d2022c30586510c220ca446584e5102d022e08a84e709aa022c18183090b8d022e1618681022a0b6c1b4873b005e022c0b280db0ade0b6c0c9c4e506d1036e42480db1169059601781e703c620a440a856f1a7e21ac0638823102e5374415408b85861a0408a82db06d2022c39f87d10e8605940c988291016099c182890f1055099e3fc873b0e561d0c36982c3022a084c10883431022262440b88c3104a065e24993a483270da42728167805e02d4441884882cb00bc1ad86570ade20a442480b5021a067a045c73b0e561cfc39082c3022a084c10882db005e079c0f2819302b60c9c04586550ade232c414880510920cdc0b2816701b622d41628989048e406c4958e8081b7079c0f18d3f018e0be4486892d111a11c4aaa408b83ce07940ad8327032e065439e87b90e7649d41618681022a084c108802f06b6094412787a90a1a022c36885d50b96173c1a180db04ce0c5474993a918fe1f72133c89f018e233206dc1e71cd2409c9d486ef062a036c13347dd8d0200e40f491eb068213d431a46d190461394486408b8e7649d40ca802f049e022c12881e703ca056c193872b03c634fc36887f9102e205419b8165062a2624813892b1d251b460f381e31a7e1cec93a8195005e09441ad8681032e1ea40f2815b064e139445a88cb10920af419b80791d2513963a087c10e861afc01781e52af2217c9af42c383ce07943ee81151166239433e802f0ade206405a885506b6079c0f182c3114234fc06382fd11b223ac41b849f0b96043c3f942c3822a239433e8819058621d41818305106e139447542c3822a22cc472802f103202d442a82130422079c0f28345058622e4461832911ba196c24e84930db2218c41b870111c10b0e42a87ff005e0d6c0f382c304aa26244758d290e660c240cf810d106d0456017835b03ce078c36887e51062045440c88e510ea236405a856f0cfa248c24f850f1142175408b87fd10aa22cc3f948558c16183c30894f08ffb079c0f287dd82b60c9c0c5c1611171045641887e50da200bc0f381e303ca1a041a181151022220444681cf2b8e127c2b787430e7649d40c5815b180e0c9c169885510e1062e0178811016a0d6c0f381e3144e215c0cf41158da220c41a186810fca079c0f189230a1e2fec0c5811505ba0d8c3a181c515890456340802f06b620543fe88b5115602d40e795c70ade1d0c39d873d033e49d43dc811525121f0c42d872b0ade184418c93fd043e18d42a987dc83171b440f181e71246143c5fd883106861a040f2818b02b60d9c193873b115e058444f48af83ce07941938681005e0d6c0f182dd124e434484290a72a9e091c15e84410f52182c3078489118920c63f286d1005e0d6c0f381e303ca23c444d892f105a244449180b5039e127c28788b705ba045cac0873f0e861c840cf94fb02b60c9c46747e58da2079c0f181e51a7e1f945fd8b0702b60c9c418889b116e233c19989269063079c0f286d103c634fc3f28bfb160e056c193818b005e1a041a183670e7649d460389231936205444f88b525120c540b490d1115e0ba42178d911061326e0f3802d00360b74aa784411b220422603d27503ce07940ad8327005e0d6c408886d111a21c4944856f0c220c543d487c3056e43425fdc1e703c62fec1a18d2919fa353c66282af050a21b25fdc49d113622dc48e82dd11864f0c6a74b078fca079c0f18d3f0da200bc1ad81e5160e226c497882d116e15bc34581cf05ba56043a1873b11822b143d483330c160ca44674b078fca079c0f18d3f0da200bc1ad8343038a4c2c3a1873b0e7a49d43dc8a27124617740fd8ac5102a22bc05a93ad0216067a562c02f06b6079c0f181e505ba434484290a7057609140cf4a27805e0d6c0f3881110da223405a856f033e094415d82b521a120ce97695c7104d1f9636888f110ea248c2ee81e703c634fc4508875005a006c1a287e5023e20dc08482df2a9d1f961a281e7275a118446e84410926553c87282871fc51b46017835b03ce079415586d10fca23c440c88e5117202d42b7867d11860ca4193886b11ba1104332860b02b606ac450849d11664c0423088d88fcb1b440f382ab106616f408281c506861f92460c73b24ea1d0c1ad80b5039e1f0c430c2c1033d20ce0f382ab020a20ca42dc8b70166216a419c6d103ce0aac0798281038a16f422187e50d020d9c39e87b910d2230442d886b10c220ca460c2e305ca212a434d03328464432430c1e703c634fc43588c1119a0bbca1b485b913e07ec46188ae8fcb00bc497882d119e213c49880b510d621a445b46d183ce0aac079802f03ca1b44478892f105a15bc34581cf0fca571c3a186d302c2060c05182430a9e56723f2c30d27851b4618693c3144e23940178819016a079c15580f303ca216c459816110c223843f2854f0486028c0c186d123f603223f2c67d0c2218d4a5d87e509261f0446e95dd12ea)) (q (ReplayFast.packedGroup 6 0x2214466c73d0c1e124c99148af8dba0542455c06d1c291e8617587a0913f1e8c3a295d4912f030401842fb85f6225a1b2c2e506c9170611585c109d1224e21794db275922060b192a928b25242435c1d124c9218e27e83df80a20f7c1c1485f89ba145c28a885b80e200c2062c0b7021e01e43c280c490af495c0d193ac9063072403c880fa5a2560a405c5192b9d10e621c859b01e12016175955d27fd007600e90588ffb007492d47f1803a552a296c01d0a5916e600e85b88fcb0074b07416d803a05b22ecc01d0bb11f7600e933a8b6700742d947cf803a47ba39ac01d0e6909b600e826c8f67007444947a7803a542a135c01d04d51d3600e8dcc89f3007427c4723803a4eba38cc01d24411bbe00e927a8c33007430c46df803a47da36ec01d23e91b4600e91f88063007401844e9803a13a2361c52727d91ac600e92250a9216e208bc1e703c6045c45046ab847a022a34ed21b06a118560e7836883f70d0c0fd45e18ade1fc2258c1cd0961174e0378ce08b9f1a0c361459383a6497210fc687043d07de2f081f689cb1a34aa644bd89e233c2238c095097911361ee871886971a345c3431b86965682162c35928c10b0e0e392b0856307448fe4267892652f2124c03f2859087e1778c76831b119c0c641f789b2532a0b2c2ef290d04560ef922881db0d6439140db8b6a132a05dc44d0485022e08a80ed03ce079404592af102e20a440c84510e7600bc34586df0ade036c0b087f9017620440b3819302ca3ed47c58211050a553a0c9c02d003612e4084416781ee12e440541658e5600bc1ad81e703c607947d48c851f6a3e7c7c58fe51caa0c5c278805910ba1ea206dc0ed0176022c0f3802d0036036c08a88110972202c08480f71f6a3e2c14282132a9d03b601780ed01b6070c05a808b0176079c0f292af06b6078c0b38d3f02ca232c4868161093e07dc353873b032507de0f381e31a7e243408781f5897221220c9d5c706c21a1c16d850f125905960e1816482cf064c07680db038602ec0b3816582ca4bc20b3c08b0d2222d4496868705ca495c0ea8166832716d4045418f8d22499a0b2c02f0ade1392076c1c3005e02d404580bb0d22079c0f292af031623940c7823f0c8a4df4305861d11ba127407688a102ca16d4475416591ba1274017856f06b61a0ca3084b9106d03b60f381e31a7e059406382d3278e23643eb88eb05b620dc23880ec831f022c0f2831b0485036e0f381e501164abc2e180db11720cfc43840db866a0ce443a40bb81b602ec0f381e501164abc45c83390b8621d208bd2ad106d036e0f381e501164abc05d8335067e170c43840bb831e064c05d88a10d1a022c01781e5114a159c12180a31bfe205205dc193038e036c0f381e501164abc08b81f7117200bc05d82450d1a079c0f2808b255e22f42b3824301464c5c40b40bb83ce079404592af005e4bb40fa8743117a065405a80bb01721b4c13341f783ce079404592af005e15bc46541178326071c24d80db005e0d6c0f381e3022e420c18a825503ee15bc12488e525da1d0c0cf810d056242144468303109107de0f381e3022e420c12a80db062e0c54017821f0326071c24d835b03ee0b1412882c30e121c1c0cf82bf0cb10b1604582c50637159c46842c583c600bc06d80bd202a022c316802903ca090c84a84f50ab21ec43db87530dd6385c622908f097a42320fbc1e703c6045c841825b04ba036c18b8315005e087410f819309360d6c34692ed03ea1d0c39d80b501761b4c3d485d303ee42540f1901509ea064c0e380db011618b40ec924504ce20020fbc1e3202a022c0ec8567047e3ca401f88010d6107d6976927704a1045e06d802f043a087c0c981c7048e0914162811702c24bb43a181e7204e00bc0fa81c70936022c1ad81d9033e043408882b521a207dc2b3823f1e5e084c108803f21ce3a4c60886e110021a5a0fbc1e7204e43a427a81e50486028c34682111d264c5c355411783ce409c01781f7038e126c0f2808b255e18b41ad81d90ffe062c40c88e50d12203c4688567048643a405183db07ca13d497593890192437c86e92450922045c08882c10d7e1d3430984290b250b160178245048e126c1ad83150ff60b0e346868911c9064e0c9802f11c2209c49080b527f1064e04581e50146090c2b388f8831f063c47088f903ce078c69f8909093e07140f2808b255e231c0b0802f0ace209c05a81650e86571c1b0868705b6143c4924165811600bc1ad81e703c6067c0858164831f079c0f2808b255e063c0c581930ace090c05192ed0e861afc0ad81e703ca022c957816102c6205c46287b3148a22fa0c9c1e703ca022c95781611179063e0178193016a206401780db03264bb43a186d3048a02e405d80b5031e099c01780b51039099e0f1901503ce420c045862d03b207942b38243212a028c29a84f503061fe42ac80d500861bdc34e41938116064c2b3854f11a200bc98a88fa8327031c24d81e703c634fc045802f06b64df416c82d3278e042c16d891f0d4e1cec3e792ed11b236844754165a6fa0b6208ac5c30115036e08a80db11c200bc4138921251249dc22840db822a00bc0f280db1032239405a81c30d124a2438492750d7e1eec064885f2801036e045802f03ce078c0f2833502c2420485192ed0e7649d4395831b0ca2) (ReplayFast.packedGroup 6 0xed4413933110310ed60e1850d076a2482286c02f016a031c286879f0d7e032c9ae8073005e15bc045833103c6222403c88e1108a4b8418188468a1b022c198874325e2238404583310e864bc401780b50ade1c2412892890e6619f40638875093600bc05a835b01160d2442a88b9031622d49f187fb1141142e0f381e305fa4ab2273c7cb2605138e43087cc89ab1064b054455821e31ea160c3a320c507d61d2905e832f183c24988de822f058c0cb411585c21d82063c08b0502135427380c70b8e190401781f511d6239440c856f022a22cc9fb811683eb07d4017856f01160cc4160829710550b06345802f0ade022c19895c70e861d0435f87c10f221784ac18079075a212caba8701022d07d60458331005e20a449680b526f21a1c17592ef022e01e40fa4117805e209c492892111c2149c2b787a0818f16d408b80c7058224bc1dac08b06621f82160c117018e0b0404583310d120ed49a288332aea113c24a882c889f4cd401743b5850202c404588f106a24bdc3c488dc818f209c49089290cfa2384017856f016a031c45881e3039e0b7445192ef0a4a01cc03c821906122112162c6890b050b0608b85b5005a008c014801b11f223fc9ac8872832702d44354117abde1a4c0638281016212d420c8117005a008c014801b114a0b7443941178d2602c4045802d00461354014801b096a106408483830b6a0d4422288c3084a23fc47b88730926220207ac5c929de2292058c08b066200bc27180b103260afc07a8116857f074405a86890ade1ddc3b686c10f2e1eec06585d127a9045e271819311aa02c46de8117005e02d4248825d90d60e946d941178326138c08b88d525ce02c401786890ade097438487c5251250042c184ed030d097601788d503a202d435f80cb0f3e4f541d18dbc8327206408b8821016200bc271856f01160cc49a292ed03a656743a1873b0e821dd493a87c126ee2dcc2f084ed0922061e67a87530f5d045e27180b10d12126c017856f01160cc41ad8117104220649a2957525da074cace848f0c5e1d0c39d88250f521dd42e49339070a113c9e08822822f138c0588689005e15bc05a81d1022e061c2c092d90f8a1afc3ba80cb005e212446a418791aa00bc05a849510d615bc9ae879724ea094402c872b03a21a243cf85530936022c198835b24920db442a87ad1182058442e418383a202d43a1879f0d7e4f540b3c3ad0195045e01784e30162022c19880f5aaea4cd497640b1805e138c2b780b101ea20844138817022e20b433e8161005e02f4250808b0662079c0f188b310320d9c3a1873b283a49d49fe810b04a2172416082d91029045e0b087f9005e15bc045833103ce0764316834f11662064408819325c21a2c98a836702ce13b43a1873b0da61dd493a818326ee4ce45b985390a0e1ad4922803f04b23e1a07ac02f016a138c2b7808b0662079c01184dd01ea18b41a7811725c21a2cae593f92b8e13b43a1873b0d7e49d43c8928904a2016429a87250a121ec43db920d0dda1bac95081ff247257141d2839510fa0954814411781ea23842718115805e02d42b784b90b6a20dc41888ea81eb138c058808b06a203d445c88f111aa062c250867d0c22070c01780b50ade0d6c08a8837060620bc08b87310db6196415f93e2822b128401780b50ade0d6c08a88a1058a043447586db060a20ba08ac4a1005e02d41ad81e703c634fc17c88d9105e043c36d40f581160d442718331005e02d42b781d903c64b8434595cb27f2571c29284ed014a029c3a1873b0d7e49d439587912512094403980590a6a142410c830505f20c0c07a8115100622fc45493e304b609743fa411581160cc4ae240f5838600bc05a81d9119e24144039245126222dc42781610942184c16240b189c6022c19880f5022a02c447895c512090456045834d105903d607a862d01160d2446840f589c619f4461830d005e15bc045833106b622cc07a8821104a206425080bd02c6183c249934f06ce1e542a987430e761d743ba92750f524aa499c8b730a16045207ac8c301160cc407a849311ba571448040f5805e02d433e88c3061a15bc04583310d4623843ff88d511ba215425081630f2a0ed407a8dbd070a061c9d2883727de0e1c46c41878cfa022c19886d30fce18da08ac589022903d60b1802f016a022c198835b03b21dbc3bb87730d9e1e3c3dc870b0dae196407a818725524a8c128805f0a1a0b04053858908aa175a351c02f016a19f42b7808b06620764ae593f92b8e154405280a70e861cec36986bf0eea49d407a87912512094402c92a10dfe1a8c1b68dbd1005230604588b9118602c41a488dd11e21e2446848b5805e0d6c0f381e31a7e031c46c88eb08d2172c8ef8d4a89c700bc41484e31242240c045833111ca55d497687430d7e1dd43c8884987464ce23f0c495268a2392271c903109224bc01785710942233427189191186232c308816111ca20a40e1802f0ae212841ad81e703c61a0498587430e7650743d4810b0b92230416c88b489c720a40e1802f016a0d6c26a84e302c6183c472868126161f8439d810b0f521724460826d11692336497808b06620d4447288c30d024c2c46689189093022c1a7888d11ca12e4414802f01160cc442482e9114e1d0c35f934291a3226c045833106a221d446186812616))) (q (q (ReplayFast.packedGroup 6 0x3d463685cb08861bd424c85f1043a132c14283a71a5d087625184a50b8604144ec40f581b219bc0db81690ea207cc16b89d30ba213c46788293284e1ba406786c71a8a34f407a859b043917462e88ccb02d203640db86610946129c0d4866f088618240a993c519c917460b48bff13a5139e9e284e68b9705a406c86610cde182207cc0d5050e03e2286c1f30431138e3a987791971008e24a802289533424656421d995a033c69e82a104f503d665680d701e905a606c81bb036e06a40d8871f02d2357c6ab83a3042a30120b4c4a9043a0364105871f02d206dc25184a703524f1410a815682d3036433781b705ae16f4220844302d112a610e84a9026204cc10a8bf08953036425384a3043a06a40db8153278a16d450d421d81b206dc25181a9094a12a40a984e3042a08744ec44e38cde03642da84a9035206dc0a9820b05ae170c27144a98416036433781b705ae12a2273c0d9037606dc0d481b11abe12a62548ce489c706ec0db84a3094e06a40d893c5138e357a254c4430dea12620b4c6f5095205a466844a981b219bc0db82d70952360c20f8d328953129c1cd8d031a5e3654157828508922ac224ccd9b083e350222ac2df1629107e27b8285284108760dd81b7035206c410e41098096042212dc8e306a1044e187888681b3044c12d8d4919a2339406c81698736332a06cc11304b635246688169087a337c1d08cdb13a60f5c30380d919a9096e08981b70946129c0d48bf719ca096c665844302a24f1430383ad13a5096e0898ce507522fda089c1130426274a06cc4a3094e1294224847f01b211cc5df411382d2096c089843d089e0e841d68c23083e2fe41eb8b2b1b71107e0b484551a9236e41f183e5083d11560b48c1d07ca115220fc4551a92374420f8c5488ab05f45f5444f82d2381c6f983e307ca0f5c7108c651bb6107e29992392466370a089c25b01e613c4222841f16de50841d3811284b714946368443192a107c1d583a704b6309a20fcc95094e12a46cd8d83075a50fc60543b5847e0fb2183d4070f6d096e6a48dc0843b357c613812d1951060e0e5845482d3060c2da8bc502d2128c2528d8f08d2321a0b4c4a302d22d1c0c186690cc206c41a693e1046a19120b4c4a314f20c340b484a304b62b6c2528b9909522e3c0db866f083e37bc23f8dd72b860f341e781f309be009c13e821d1a7105a62518b5f09462dbc1da8b4704b62b6c2538b9306aa0c1c19981691746172c343844f0e760d8a227c4a3094a2e6430b84a9171e12643d4856d174105a6251825b15b62dbc1da8b47060e05a42da8ba482d3128c2528b9902d212a45c784a71726347c59092b51416043c0e593bd0e86507453c43b58cd206c4195834d03050c1e0db84a3035219bc16d830705aa2e8c59082dd05c62b6ca018a0a860f06dc251866f05b60b9416a8b2084b7170c0c1421d85b254ba0ecc86f16c627dc1768ac6831736245044183894612940b3c167174a124c5cc4167892212545cf41139a820a3467240f582fe35d206cc4a7094a11fc5e140c780462c02062c1c9018902c62ba8573005900be0828306805b16ec2d584e8804b02fc06087228047124c57a4013818e022c0098023105a0d3c4084023802602c4045802506920d3c01188cf125e05840e7802f016a022c198835b03ce078c2b7868b25e61d0c39d88ff24ea1cac3e19289005a247424e92590c2e067c3fd87a902161fa445b402d81160cc44ba8929089e55d2012c0c7002600bc05a80b101160cc444d834d10ea21c40e7888d0ade1a2c97987430e761d043a2887b0d7e49d43e087c3004a22144ba88892aea059c2c140258c2e03d2011c08b069e23c2009c0c701160cc40098811105220641a4930b102e1cf430887b9103a4a7405884950926209c4ba88248027008c1da80c70162022c198802d0692004c47288cb039e1a041b381610c221d0c39e86d30f72009448c83c112ea248424a8dad1aa222b2012c68106ce1cf43dc86110049004e04580b1018e008c016834907ee0cc4017801311724bcc9ac87430e76231c3ae927512ea4a2427388c48027022c05880c7076a00b41a483f7043a004c017856f01160cc40e792f10e821f040c180d9122a582cac1891a81b3022c19892f10e7a1ee4308867d004b124c31b40138cfa00bc05a808b06620d6c0f381d903c61ffc0c588dd03861274249825b0da61d740cf80d9004a4c0c95480d1014a029c271876b0e2e1bac00981e900be044c409901289c7385c6ee91f084b7184433e802f0ade0d6c38487330f5a1f0c9f185c9057a228417c93f4843b0ed4011808b01620f0411e823b07e1060e3a087c10cfa15bc0c18582805b00bc1fb808b0662223443a81cf25e21d0c39d875d24ea00b494440f5805e0d6c0f381e3093a05a43d4819f09c6172408582d910d900b6316808b06a20c3446187cb26062212011c3b5018e00bc05a808b0662079c01680230052078c00d887b100223ec1a4856f0cfa21cc45e81c325e618440b08aa9043a1d0c39d87450d7e49d439587c327c603d424f8cd911ea1e444958d3f04b6229207ac611005e0d6c0f381e327fa067c27180f4876b0ed440e88fb005e15bc063808b066200b4011802903c6006c43d887303864b8497885250a4e1d0c47e86bf060a1e440398218876b02c404583310832) (ReplayFast.packedGroup 6 0x11cc42249e785de0b944f6487d961621f222ac4551746275416e89e697470b8c1748ab284eb022c13a832c974303ac0de427184e20ca20b7c02702de320259fc0fb02a52afe55f8acf06722cfa55fc335067e2afa5cfc26f064d2e3e1828350970f38347f09047051a438a5b7c9ff08de2dc255dc46f172509d611582750655235e46b8aba968b0ce45a24b478da21182490c47512412cae2338475140d233e467844e9653176431d844e96430c8413c4b15a08e508c8aa4b07838a0da2576c6670c89040608080fb00612b4e76083a11d712b1675d91750746457a253d42f03e10dbe02d84a680570dbc0154ab782da121a558c1ab01421b7a0f7d37103dd16862d095e709d12aa60228ef494a71794291491982462462513c5012861286e1ae81bc93a700e49274989854233e249bc3f1070524c64e585c3140924be038816c925b41ac0978f9281bf1b7401880df02a524ae1f892529253140c1c14927abd60e4471393da924b34fcaf5938e924727fc23c8b808f4336fc3d0957b13ed1e863d08d30924311cc501491f917a0b52461c8bd2641230646188c0923b14f4315491b917a0b6248cc43308bd17ee34185fa922313ec31e8616921f0cbc31188c4921b391cab28f68921312545ea49058c46189c29649039bb248ea480c5152bcd23fe33881b508c523f607f803091f3199447c48fb8ce206d4abe800c91f3153445e48f78c5251ea47ac6650a9923c62ed82048ac315842ad88bc91d7175c9d548e581ee1b52471c3c5082523866cb922a91bb03641cb48d9917a113a468c8d12b360eacabb48b5a08222d47eb48d59dda46ac1d591da91a33d6c7b183a51c7d1156567845513fd233e68b85e509d120be4178b80919b25a449a82e312c9232e465904f0742415a465c3a70736418a443c8871711231ea9e8e4690fb2c5443e8b80918b189c2744885910a39940988eec91872adc71a81311c8d230655b8e3a8f431e841738b0e917f22fc7f98e63073e3fea45fc8bf07560e7472c48bf9cae0e947f448bd8bce178c27441b1a59206c245cc16d0915151e2a3844e916f4aec25848b5851a436a459c6010c0a113a458d07720aa0e7482f48ad9ce641dc1d5905491570eb41d08e409103168c31548719eae21c47a5487d85ce27fa22dc881026621f2036c06d08b522a6752910d07524452452d10d074e4452450ca5305c6270a44fc89f22b20e848a7489f87360e9c8b3489b87563a2a445d49726de3b4c1ce8edc907f42e4445883f1d09222e1ce839f1d1d21ce4458873229d22367bd94f31ebd22264429146910f2c6c1738a04910b04cc096900a910339540988ebc90fb04b47f0487b9d4a55cc88a48758526509a439d16707563ae2438c3ab1c7921be28083e3286109d613a84e890db18fc2eb414da0960eac7344145829a05140de486187ca488a42ac4a70409213e07180309097018ca58484990923c9c2768f24909313c427a8f82908f3c940be907a908740dc1d0903a906f0fec13c8121104520ce2b692e0905f0b8458a482d85ca132a3adc75b099520ae115854c90531f942424827a82a52b4663482596d60b8c59448238fbe0b5c289852e904344fc0be8f40903b0a0413d44bf88fe12fc2608dc3241e109a40cc7530ef257c40078428902f1b4422f48039006132a40aca9116ea577c5e643238a66523204ec09d0132172a18fc31f0646090a409c51b04f520462378bca83bb14d40ee480ba39a43f4865917504ca471a403c7e50915200e239846d15d920060b683c901411ffe3ff8293050a3ef23ffcfcf051a43523fdcf13207a05f47c447f98792121a3fac28d0526435a3f4d00120d60a3487e47e782de1f860b5803088b7116c56147af9d7a0e7c8b1471d8282051c38e47a185c60bbc5924795a372530a3b9c1a5267d1d861af811d03791d4644f92008e6302fc21040f586121a4c0ea85df023a2f9407a8608878f10bc1e3471f885e4f9238ec61326311bbe9d686d78cba495a35ac1d5023e054a358c4f7293d1a8e04d81bc826b0714174813487a30c240aa426b85f209aa1e7c3d1079e151c244469f8bba182233bc6770d3e04cc0978f888d3f399c0988e4e8cef49a473941eb89ea07aa06cc0d9115519be06c880a8cd30364358466181b2579229dc0d90a75168606c85a08c5f0364421461781b25732309c0d929f9175e06c95e08ba30364af645cb81b248b22cfc0d926e5146e06c859e81d3036407444e781b22b4a253c0d90a35129606c86ee89470364912449981b248ba06fc0d901bd113e06c8676837b03640de442b81b222ac1ca436b807e00f47c440d981b21c7210ec59b1bc5083623b8b748377058c96241b781aa509a0d8c945128211a44a441a9802a4d5a0b4c93705ba24ea07ac20f02ad036606c866f036e05a43a881f305ae06a42e580f50256128c25384e6835306a40b48c6d01ea04c467280f502d231b40d4813113a613c414994211b3610f422741a981ea04ac0b480d9037606dc33084a3094e06a40d8866f0c12087207ac16901b206ec0db86610946129c0d481b10cde03d410680f30c12054c10ed3c51abd083607a80d90cde06dc0b4875103e60b5c4e985d109e2076c1068c6d0856110c22086f5189235546ae8d2506d6527c34f85910e9232846ac40f581b219bc0db81690ea207cc16b89d30ba2)) (q (ReplayFast.packedGroup 6 0x4a411f823d08460f642b282810422022c11a820704260c0c2d887fd0e9a294c9e2829d054e22b4a1180848253158c34a8423042208f42108e8f0616081c1098ba1011615943fe8129278a53d477581a9072d04a61af8d3f0252101c28d4e8f8ac62e8411e84230116158c10882130ffa56ac2cb85950d2a3a04a8d8e8f17d63baa759d41f197a1ab2351c32703561a8a3d6c56f0f593aa6a9b867f0d122f7a2bbc577089d225e05f88969d1f14eca8f844e8ac716d42b1488d958e0ce459d4563847a022c31f85630422084c7058dd9111a01ea64ac74d14a5158e2ae85670ac608f404585c30b5a108c25c830b192a378e3a6841c89a7134c57e8de314812d065a08abf09a64b642b78a3b0672295a745c65f0a45054639a8150979b05ec7cd4b2d965a2cdc2ea8bcc94a70e2c5294e8180f600341d483a7185939f66a584608aef0dbc2bb4e2d81421b4251aca03068628d2559c0bf0141095e5678ab31482275412b8afc9c4305ec7bf4e1d989a138270ac329064e383632d81a124ad381e87890bf234609948c94dfb823e11846f9c65d1bb537be4e489db066e272a6f1c56f2b31206e1ec881a9bb7199433688ce99ab33548294dd98b5a18ec33787f09baf010478e4d4b8cca19b433888ce9437286c13d4d43a0923e2c0be8f14810b021485e85392321027e04f8325045d34a682482931fc50bb651d8a7305da26d2599d5511711223660c83ab1bf517ce3428ebf0d0a17ca273c4e71a522232215c0d9037a10ac05f8030905f20bc16e82eb166501c636e8070961322f498746a3997a0c9c0d6885e812f025c351488d89ce352a173c2e7161105a60b488cc90f30e441c984d71a85219644688651c960e9c71f486587520eb47b1485990f221644324dd1839e51ba6dfcb0b1d5e36fc8914dcf8042030c4654dcd8826342406083969b8301e40e8925f0961242e1ed890a96271a04589462b864a18aa6dfc39f225936e6aa1955a925f06ac0d6892e90f3449c43c8ea6956306cc5584db39b6628b66dc8a2d13fd36e617682e9170136ce2658acf05de2752516c2eb145936be0e189449b53124c5e84da7a97e28bc2398a3496df2dbc23a846713f5368e505818b0fa53686ad1832904de0cb401881ab035a01c26c7cd8f249645126cdcc0d29b1365e2d685bf09d1365613f94351b51226e867889b2179363e6c79127075a3a9a6c7c3a707523aca5f5c80317d62f126c4c22b2aa534a611584e8961734a45858ea68f5f1ebc8aa4d838786104a42dc0a10e6a216a6bfd42f23d511de5aa8cfd08ee2d6267ed41b140a0cd44fa4b5996b233f26bacead025e3f3a17bc2f70dc607c2315c5490c553546af58d508bfb047c46785850cda17f4a954d6d875a3b126afc0530f9d357667593209ab3145420b466983ca19a26abc1a5254d355645e82d69aa33db41c88e270a3a0b5a036c2d300da0b426a7d1db1b9e3bb20fac1f51ce5352e9b484e8925724ac1f74d49889e19bc2f54d45917a0b4a6a0c3e5084534f62a28549094534e6465827e9a6723dc4ec4d31abba49ac6de48fd820e23f2697cdbd016e4d8a695c493134d34a61d4839b1d513496233847513a1347e2b792d89a2f03ac1964d15919609f2491c27b24a24822490c921124534263a6840e9a073c9c0bd8f9c99fb2d0c19e8b88810b455487790bd1ebe3fbc04286fc99f73fbc82a828d21dd33968819007051a41d2670d3e506a1337e8d4942320ed2d365a6833516c93376880828d20dd32e665c839699b723dc118961699ab0e9c8374cd1a0f2402c146910685330a641214ccb99962b1c1a18ae0990315746404ccb867e0d145b24cc7998a3d840bf8efc998b06040bd8ff099731bec3374c958c7e18ec46c448d93f611a4501416d82da12323f2c7e5091123e633688f89743133495c462f84fa50a431748cb81ce2e82458c8cb1161259e349896689d732542754cb59faa40fc14690d8996714ec6544cadaa52166c50dc0eb01ce286c13c42678382099a654c5b52c31151ea1485d68a87150c2a34ca1899e586264dc2ef29c5099e07b826696431334a2a45a18c0a2c822c2c5850b41325664a9127073644ba64ac3a1074e446a63fc04718fd321e201944d288523661af88d8990b45dc7ba817b200532062b1868e96573de40bd900695772cac55d8a0a955301045544c7f807e010c77e4b299652512a63dd0011ee605ec8ba4b29ac2e28a221ac43510511a3e3478b2898ef475c8d3839d237931b63a6841498cb14041ee943098ab22f43ee4c4997560d0c5b14c2797520d0c5b04c2389be345260ecc1d052a0a247e14c1da1ce0a347f24c0baa7200f47904c07a14a0a347d94c05a0d243ec1468ffe9643180429d85b8921312ac48440cd834a033212bc1cb04ad1b0e27a87248c471a0c36142718c4609c22d1c5a316410f1e31283c68ff3166c6b6417182e21fe2091c1231c392ffe009803086df07cc1b74bfb893e4c023d5c1c30f551b660e086d8908b2114aab42578ade095a3d9c1e70f6509d60b5827497f350d45fbd41f24f12fc604b809b0b952f56a11919891cb07044724bc5978a0d0c5ea4beb867e0d142398b88923f247c0f182d097ab0d145674bc597060cfc5804bc385a20b5c0f388bc8fbb535c3ee4ba5869a1f8c2224ba385d60b845874b0b8746446a422d52d08f2) (q (ReplayFast.packedGroup 6 0x434620e84b6a18f1064a624c4d989a07f2862c79d03324b8a85fc6552b1142f605a856f106142e66a8938e9c3b0bbc70e50b7839201e423c868705de4e9c977478f8f1e4aa285ac0b70fda1e1435b50a7a9ae0b4c2cd84e8a14b14d41134aa998fe2aa2386c70d26151786ab885e0a147178496d92eca09b2d7c50582e915b5090603d8cf304813b6e8918cf320753a4e17182e915592bb632f8aec9abf05540ea8d5e90af10bc42b92570cca52ba330c44f059219822bfd0630845150611f85408afb0ea476d454189fe0a9c14e82a50b7a170c83182db0a9e15a42a0921506063a4c6d38b5716b215fc32a857c9d2740cc7498e61075a04bc7f24e93a09a0eb47348e55244e3a4a2bfcda716ae15fc5ac503d835a40f2529c38b14a53b6e1cd8eda9cef014c90b42c183ea0b0473b5085a67256c45b94855a10a27540e58ace8597113c1658854965740cc9e48b2aa13b1954a3f509589fa0e0a848c56f2b39423e65180848a3339dc0978f9a881714642055085839a074c4e5462b8746471228dc51b0c56113a2cec50903fd116622c851d0b3a17aa59fc119167d420e91a90c483f313d40fc4847908e3e6a840c66f072d41c61d483a71ced381e892915721e20a0c703506985020d42831c0850abe159cad445f98a4e17e26a4c63b0c7e3522037c1e300de00c259bc30d19d520b616e82eb166d1ffe4168ab487ab0f541c843c987920fca38dc7ff0e35232e4658e82a0af39ac1d6905691970eb486041af835e06b446587f8a0b345247ea817d1e8d1796a1f94430bca4a6a34ed3e50d392cd659a82dd16f12cd659a8493165d044e29a8112989b149c626504da3023f94736c17d1ead07d60fa83ad074239b2197c1ab06a20cbc0f282290db92b4e56983ad0746459a5eccbc708da2f6260bc4730922305a81ec1b301e2225a6d7c1c11b5d2df635f80c8902712545be427784ee204a4f1c9e313f12ebe24d849f09422eba745c0f10342054a3f0c65d1d150c9e1938cbd0fc12fc65f88722a06f41248728285222d40ce8bd8f5302fa3f82818cab10fbd3aa62d0875a9b1346dc77283a523a92096818882494a7352ca6940c588de03122a5c57514a5027e2a5809e974b12ac754469f8d261a7a42ec6271b11213e0f3884e8c9f193c42e48378b3620da00ec1e50039245e1a78ba49223190448848b788ea22da2e0c9170b812fee1ac8bfa82270a24089503185de561a450c8a114e540b632f93e89c5b06ac0d98e2c9a2f3f1c0c0817f1df131f600b8c7c93eb27d424a849117ad321613d8d1704f12f765ee8c849f8f3f1c88b817d1e6d02b60568054a05704c40998e5c9f6b01cc28648d79f6a132a269c4d31476235c5674d4b8cba352a136c8bd04d940a616982d120371974aac427584f609d413c501584163db2809c20305ad3ef610182189f6b0bb417789b093032b4417789d692ff559c4bf833513013e7e07484ca9eeb28cc7b0c34314013496692853a9eb715b42b789b89e5f008c5794f29882610442ba83969daf07544654ec59d8a00f40218f1c9d8b3e4c01f8f0297bb2f744694ebf86163ace91593c48627227c189915499cf149c5ab4c7399ce05f46394e8fa2ae508c824432185920c842274e89912e105213bc35d04ed2f565ea906a9d034f2c2398475141d238e018889711c5376e7f9828d21e52b0e32e8ddb1585385682281811e39376631f8dd881c303843ad4e0babc643bc1cf90f49b530e7474b4da799fa11e45ac4da39fda40141d58e5c925f24bc2444d25834e495a061c06b01852f760bf81811e052d1631d863f0c2d01c60388030968305f40c08fe493eb36a45ee49c98ade290248dc03b008a393a46bcd1f15a1038602794d91a42038419347bfa60a48ac67f45fb899e246c185457f8a4e15fca2385fa8b434a4c9d5456388de2e5a19dc3a9074643aa042c211042602140a8d51502a20e9c1d68ec882a346741d48ee6810b08d41088563010a084c11e823f067616841ec85bd0502546c045829d054e385402a8b5916ae149c0a88cde8b430cec182856318462c8419d823d046a084404282132a36022c11f854f05b60a7415396192c12015490a8b5916ae149c2bf87bf0fa217e40a8c47919fa07540a8433b847a08d42b18211010a084ca8d875b1c2a55ac17f812881d30cfca8e408581d2084c1088235294208f4705808506120bfc18282070ac6022c11f854f1d020cec2b2855f0b521684a9595152b223a2409488d705120c3c12b8d2508ea294c75989c886773a0459085a081d308f411a8211010a084c21184212a36022c2b2855f0bb20c2418282070ac60b6c74085a90b421d34529852308120cec22281d70eb603a4a0f843a867703cc3ad941f178a36e41a593832a0e27643e9433386760ccc1a089f491af3a6c1d490ec8eb71d6c3c68b448eb71e3446b41298dea49442224085842208f411f8085042604a414095912942508ca5985958302466a094c2130252157c2b280850ac6084411e82350a9e1d6c9d5859525260c2c0458ba129a6084c16d9591178a36e45f581d116811d6e2b182fd010a084411e95912a2a369c49083410eb504a609485630426021410882db1d1e0a9c6d14ebd8e9e322a6d1d515088a24849e2842f1b453a3e18181289b474f2c23a8da28253158c1098211047a332ca8d40858842) (ReplayFast.packedGroup 6 0x108a263ccf31f15107e1d2940486bf0d7c7f2841f1caa08d47d484c71fbe3f947c58e5518221b843a983e3083a0fdc1d28fdb186e385c7ee44c787563f6220fc41f10de3f7a20fcf8b047e3bec01f835f1fca13c48f586e90e9e50ac7ec435f842a107c1af8fd88977085472a441f842a39540068fe107463f6c7ef851507c631742ff860319650d7e72a83a91fc10d7604585df095a527410185bb0b5623121a9cefb1e2a0a4c79b4283851e0a0c1488f86829f01f40a742758686276a0dac1a715560d0c55c41a7868a0cfc58d40d386b61eb2068c00d1dae304a03dc07d00fe1f9a02dc90300dd003602d800d284a01ea02dc0d301a2003403d805b03e6198c0d3925711f62e7c10c40d3801a0344a0b400d836a01ec281800d01a621841088c1881a70034263807b08860034108943d17d9003662b807b0886034421e800d075a32bc6a3812f01a60a3425441b5842203446768bf3075a0032069c0d501ae34ea068c21300f610f40da8215034e0d4c0a780d11a2e034c03d84fd0a4a19ac1ae866306be19c4006925708c24f142da85bd0b5214ac1a8875b04ea3f1c51b8d2686a7110c03d40d381a230ec03d844318e5034603d920319ae01ec9018ca31c02218c6e9853309ea085460c918f193a2f8c25d80a3036a0d4c0d3821319a6356c6d0812d052633c443a89d30dc2003c06880d30ea64e2405b83ba84c320944f18a16848301f403f803080f74644120921f245230b4676807b04c232bc91082111a8e107c6b2426180f648a48c8824119da09846668d46898f08445f3426186ba0d7c6354241848208d48c8807b04c2021411f8cc11aca311c0238ebd1c5109868c8947300f648a46bd8ced008e47ac37086e902b21d3c1308c8b185109861478d2305b6016c6a38de7055e0c3c26382609987339c5ac46e38dc62c32120c07b198609041ae80a30486512c1f9888ca45348a403d4cc399e6330a914c3a70019487e90f807a9d7b3af4374522589ee011c8f586e90e9e4a5a51bc05b055e0a141af8a371556178455a522186ba0d7c14f9396a323464410a807b17e6487e1d4800ca42b160c942929ca417167c3044b078d162c1a852cd4b168d39b67368fe71e1a06048074f8182fa3bc27acc30f011a4292736ce6d02fe05ec7c04e6d9eb205f48c14e219c4205fc7364e219c424602904c1c50d8948060b586a2a3fb04bc59551f9861e07728fbc5331ffd47be2b78250a1f70d3c121464589d2186429d8644822713d408950e985420fea6e6c71d1921274ea13800b13a536be904922b04f5239e08f861311cd16160148584969b022c5a641e186e2078221ac4d908691c768c7871c8933463c24c42778cda09da5cfc04d26d52aa61bd8aa8879702fc1e5416b82d62e7a0d7c1a1035d36860e38dae8bf733e42fd48ff81163682133c34504cd038619880e0906f1d346e6480189f620da273c08b09cd161600f880089a323fc2c2443589a210d26aac1730c52554a478c6930c12259c4784d2585f20dd233dc3590cf6173432c4d178382070c0e2893a9953271c50ecd171f8e3d140bd8fd28fdf1a4c3008d251951103e230845f0a3a0e521f7c0cb0fde0b121dad00121f641aa1c7cb6f071e119c23a8a1d13764ed44a0438f96de43a42378a8d13424ed45e3438b8aea104c05f81b3034a103c1c784dd0716013401880810422482a1c5cd55071602141f783b516410fbe2ba840f0a3a1454921438b8aea104c05f81b3034a103c1c7821107160fbc618438b8aea103c1c78413034a08440d980bf07160fbe0a984dd0e450e2e2ba840f071e104c10883ef1aaa0e2c9cf8c13099a50c428a929f035a122c68d5039a0721a2c3408ba8a0732d8433e8b64926f0c0c61843ef899a24dc1f74d55a3de15d420980bf03660694207838b071e14841088d55047e08f426e8719273e4f1463d4d5589ae133426e8d55207230c426e8718a07340e449bc04d126d40e61f79038a3eb35346ee5039a3ea40e4679911ea3eb1c643d04b2396c22e9c1728b22a3e3196c12d51ef8aea57a28f2c04d298a02028efc4032885472e23f81868647021c91c83230a66124c0fc51c784221ad26a6cd4d0ed546eeb06876a9bdf0e2cb0e4333866637ba8dcc997127a260c9c58990a36f3cfc0be8fce92132424ad751a388fe57c2695c4951a5507860f094709ab353546ac852e824b04941685199a79e047c23083950cda58028c9d37d15da129247ac8f508c14646679807a8977198c0d384baa31f028c2218240868f19f43458346a2c7132c55c82e515a944fe274911b84062c225a2c4ff1689445e69e8669080e569a689d1d51dca0eac8cd468f9c221a3a620c03f1a2648e25bcc44305552d363f392a48593204c5bc42778cba0b2413b4abd8a4e02d4aef8fb50e0522365a6888d066a0cfc55e4b4d9882170c5a6511381464dfa620c3431881443e3ca944302a137ce6f9845ca20706940d98152a1f70a548ba50f5956223e416b50f1a5fe0b4a2e9c5d32609235e467908085db235c17682eb05d2270a874c94513fe26fc9da8a2aa1cf13ec2978515042a236a2d3c5a70a59439634385f49aff13d46bf50e39306299c5b18b61217a27da870c3e527e11e9e3d3830aa1bf15346cb4a299c46106451450db912e1f7486cc66d25fe105a86bd25127ca4e8286ac47509c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x106c11e8daa8837106c0098c588837082c68085151b0234e420d875898b313ec29786030bfe14fe2a185b8897f06046b5441b8dd634ea1e6c23718b236ac6cc83ad1812367c6c6849f074236041e68d872bfe05f43b58c8d0dd611046c984bf1a4d0f361ec853f0806477c3d6841b079a147442b8c5b8cb6569262ccd9f1b1a08dc24e849f0a9e316c35081811ad605f464684410552364c6cc8429187e0eb41d080cf1a5a30246c0812918b2042463092ff02964c3a62dc2370dce34ea62cc2371b56312c6644c53a4fe1822627c4ff0c7e156c31d88d6989732a46c34c43ab962dc261ec43d1bd930e62218d80846f08dc61c8c3d0886313a5f4c59101ba319a11bc237187a313a11bc43d18be57ec3be876517d231641df8c4318d205fc62583b7046e31c25f4cc630a06316c1eb8c3728622fa41d18c52987b33cc61e4d478a7a128a0a1c0af028605243094d23812a024c691437d86fa0eda69ec45f2036117269dd239199134e6250849f2881349ea1d8cc89a473464676c3bf1b0d30ae0be8c2a863b0c74aff4ce79a964f0266bcdc50736384a660c71d0d69321e1ed8c869967161c13f4ca9894246ec6ee4b3d807e36d2489c2af050a244a377c6570dde2d824d1c079146e4d0409b46ef89362d7c24f8b5b093a2d740ce89830dde27dc4188b630d26215a377c49d16ba127c5ad849b16be075408f86ee9087184459e47f5839e57023dbcfe907423fca3dac2850fea3efa3d3ceeb0afb1e9c1d3857c8f4f1e9c1d183a11da11e9e6b6918c827b01e40e4879b0f3a1b2c8fd813d033228da3c9c52d253d18ae343961124110dfe146928c81a3034410980d106fe18ac34892570346082c411462b8d22495c0ea869101a233342e185b50886244465440d18b8616d4068461989ea4bec8f545238a6614d43c98e8689db186c31e937a81a34f7c2b3837f00261a4421e889508320f941eb925703460754068838109da0c2c91582cb0a4615de1c9839100420fec9ed452380260c2c16585d7092e18f4227823111f10b2e10182010c320b2a276c44309da175c009862d0a4608640408c1307f604944e3884319ce125c1188cec8a47175c291937d0c8a080c65445238c7a08c41b790de89db2e7caf58218892f4df4291864481a322541eb83e508324f7c2b38381087a5434576869124ae07540df84430c5a335c18582ad0462084410380d109da15dca4d91e1092e47ac37086ed195e37246608fa68aef41e473c83a320c9125e278849689db3bcc31591da892f3e740be907c81a31a4492b81d50616543457681a50346068422184ab0c5a125c06881f90aee13b4423457783f215643d88013014208443d38031108e268c067857709c639d41d290608aef39bc1d2905a81a3004ca86866d0cce1a4429885330a6a365c2bb93db21d2009c06895191d0e43243c9c3a32185125e42484970ab21c9429982311e59125e3d887b50f6e1d4c3c986eb1a4632cc24b8f229a4747ac68ac21123c1335ea86866d0cce15ac66b8081288a383ca8c89c719ce210c676d0ab03f233b47a14843908640fa676cf4707423cea673d14b1e9205f47eb4cd7a3c208640f985770a62335c1769547016a094438486bf0196032467382c1075a0e8c0fc91c499cf353c0fc94c099af1fec82c84f11c521b8437287530dee15648a591411e92370c89b4ccd87ca12d2660d0a102fa3caa65cd3671c6d26be1d68f7c934741cc0be8f94931726bc4a389a32716262a659cf1b1e3e468c7914497892e51d4043817d1f2132be7328f811c990c660b08318979b08249e3808091cf3c945e6904a801b00344734c9d801a482a322c00d0c89051600681449903003469c4c73801a445a347c00d0d1d31ae0069192968b00345a2409d801a027204bc00d012d235e00688d698af00346f94661801a1982623c00d21010b2e00682ca987700346a4451b801a146a190c00d06412fc60068bf0958700345614c2d801a37622bbc00d0aed30a60068dfa98330034640442b801a10aa5f9c00d197117f600685fc97db003468a4669801a19a25f3c00d1a79150e00685428a8f00342a348cf801a233a06fc00d01bd2446006891091bb003446e48eb801a23aa459c00d116521b6006886c81b3003406c466f801a19ba29dc00d0a75185e00686168c27003430945d7801a175a3bfc00d0efd172e00685ca8b3f00342cf44a5801a1292251c00d0945113e006844e837b00340de4be3875a525258dccf31f912aae14282931f8518be006862f004e373a0dcc4f5037128de0e49346942f40aca8949e3a7ee149c84e49d3838607144c14903939a0b744f048fb9d261c4a462c00d02aa01fc06f487983aa1c62431cd252a6a0402412c2ff21710d76182834906b91ebe1cb84dd00611eb6201887883c713fc0f1859b2ad613a431d863f06dd19c6a7c8a3a8cd716a429646638f5e131e26383a307363ada263d14f07523ae225dc4c71fb2198c7f284bb24063f7a25dc6631fca3bec25d8fdf098e3f641af8fe71f1619c47ed8c370cd519c61d18fe08cc73e2c2638fd906be3f9c3318e551fc63f7c3d68efb064619c23d6cfdf098e43847ec46719fba30dc1d28fda8cc73f7c3318f8b098e3f641af8fe707ca0f5c77d866b9fba0c8c7f146638cc63f6c1d08fe08cc7131c7ec8fdf286213345cf8cf7238e) (ReplayFast.packedGroup 6 0x306c28a80692c2602048cc823780261c8a10bc217047208dc6174239800e02cc11b8c0f0472007c04a8093281e30545fe922b077e1bd43b385f7180108e602380b32632242c1f38c1506fa30d211bc0130166013c24c924d000e02cc250849d093e0f6c35887490ea61de4214800f019e0ee401880691b61085e059804f000e36ec61080690932004c3918080833b33641d38cef033a0ea45fa419d800e333c059804f033a085c03492110932004c0a3840901bd067600383cd199d001e003819d046e0e7470c42378736001e0038d99033a0e846d2421d846e190c10e808b09f108de2648b21041d08765a2863b0945083e27c84fb18ba351c274419d842a001c0ce8d99074630220cec39f073630920c8c0b307ce0f6c6d583b71b0d001e003800b8a0602cc4308c3c800f02cc00580070a0621846f840078016001c6cc400b800e002c3bd87551a720644059850310c2140c005877d0eca02cc1ef80b31bee12846ea83bf1ace347411c8e02832334041d183a11812083c6d2400b800e128424e849f2bf62fa42148427001613141c487570eca0e840c880b3009e0e8c2218d8d1a5a348c60482a3097e08720c8c0b3191a327c9018cb0800f0e6c0ce8749000e06420cec49d093e06742148427000a130491f421d8e3a06a4427419d8ef61d540c8c39f1a720e746128d0d041e3862059c31d032208741af80b3194e0e9c1cd83a91962324c6fc8bee816702cc2778a13016608740ce841906be08dc32b84a1093e2d9c14b8bb089df0874059819d08320d7c11b8657094212745b48bb9052f05ec0be92e1074e384a0cec0b3063a087420e8403033a1bbc24f829717290676377849d033a19349f7938f1426282458f899308370b8c441431d846e0c74aff87530e9206441af86b10eb10c760c88c5f046d02ce0c8835f046e33cc18e80b302fa31d218ec35f19e6064418e8c748167087424e849b094202cc5db840319ae0d7a18ec49d093602cc11b817b02fa194c326831d09de153c20d8d790f7a190c3dc863917a513be1af837b07e6127424d80b31731106e24e849b0166195c3268583179d0c761af823709de0c746ef40b3843a02cc2114297846e195c0be817b1b8a106c97040b381660f0414b40b386be0dec329864d09360fcc97a854f0ace2d5436b8bdb16fe02cc31a46d78cae4c4c32b86530c9a126c5c192870c690a5e5d7819106be0dec217844483231b5c0c882970cae127c24d844125ea38bc24284870cca06ac9d68b9317962d449c0833d13422f1c2a78c428daf064414b84a1093a127c24d891508822efc5db8b9927022f3c27f86d71b22041494d93cf2b56171c336838d189d1b5e24e849b134e110424f8bbf24562cbc2508bb7122a288c3798bd10b5237bc3fe45f78d422fa20cdd20f17d10646250849d093e06440cd85f708822eb494d865d0e0117de0c88297088251e4380419b852e03cc10e835f0832066c22085f68337087420c819103aa11045c886d72535064614b80f3043a0d7c24e84410322106437785f714122e445cd922b03360b8c58f45f7893e4bd42428a130cb62e544d189908323110407984a1093e0644509899b1715064622084a1093a127c50a8bad16d22e34915819105c62c9a0c8c4a1093a2da414b865703224e042a7959917710a5e079821d093a0644326849b08820a5c915899d10fe100cb0e93cf08ba117c33281ab09122cbc5e88a2308f217da43fc21d088203cc14b899d0841066e32b8191033621fc1d388a2933b128424e8d3d0806284c5dc8b69133a2d3c92b8701034628546c290b717752d3e32b84a1093a067432e869325362eec4188a149427215c32e8c5a852f0d7c32b849f1856266c5ca8b9116b64f944c889a30d262e5c44682969347127c5ad86570322066c0ce8701111a268c503499b843a0d7c32b84a1093a06440cd819d093e10645d68bb113362d9c9f28b4f17661c04509833513474b841d389a29767127c250849d175a4f945a786570d221a4c5da8bb3066e0a5a615c49d093e126c5d78b9307822efa25fcceb0dea128424e849f093611049f2922b177e10645d643cd80d24e7a10ec3cd193e0d7c24e849f0936087470184bf1ae60aa42208cd91bda1ac43a48779084e10a461f8587019e34dc94586f521d2582c91593e5177d12fe6fb8181046d08766fb83cd193e08dc0c08d73043a11046f6421d86be08dc94b87490ef2127424f8429187e033c69b90e9043a0c3434c8d1c88370e741af43cd897e08da1afc237079a110c1af8c4b08860f5c1f1843d18be106c65495ff0ece1a8463a817d2bf638221afc237079a0d7c63385032862110c6158e2502fa32c2615c3ad18562fba633c443194e05f47094c6382fa12ea1afc3cd046e0d7c63190950036319c30185ff0b5231a62a1852c98cf0f3411b835f18c6425400d8503087a0854292844318ce30dc10983e918ae055424f8b95172e281c23c8e1d0ddd319e2218c4a98c7110c1eb8c4b993e12fe0be8df686bf0f342218237097e312c20d83cd088608dc1af8cab02f635e21afc17d03020d7a625c4bf079a08dc2218c4b1932377c0bf8d6e897f0f342218237097e312c62fcc9902fa377a625cca90eb331d40be8ce8897f110c11e841b9c5605f465b43cd846e367c1e68da5083633246258dab0302580a20dcd9f097e)) (q (ReplayFast.packedGroup 6 0x25c231cc96915a228ec4478ace8beb55d452085e115f9167e37d859e845f08bc27e8383003614ac2dc84df0bea13f41c1801b1bc517d627e822f0a561b641c1801b240616d433484a30b7a24141a8824288bb28842338a2e845f108c27e83830036084c00b887908ba18e410984fd0a5e145c1f48383002e494c901822f046212b43d08a1c88bb13f429785150a2617d421e845c8beb084c27e852f0a2e18e436c9203048643ec1c1801b002e21e41f4852506920cc41c1801b054235148718d170bea178434b91ed141917d668b862f06c21cfc3e88a7d0d0e17d432a92e116591a5e1aa8d170bc2262c05a86592b8e1d0c0cf816116911966343868117bd18e621184fd192e0fa436c8383002e480c2e3891126b64dea2abcadd158e178451e4409825a04bc8a14037881200da1f7ce6502fe3bc2173c043052a4efa0bcc2e70c7105d60e883ee80bf02d406592cf26ed017602e805f21c23c4a02fd0e1087a0dac02e821510de3d244248f451e82140ca188f4307ae3cf402f86e124e5017e23f86d680bb10f41b5803d0146082410a86590a0650c41eb87fb104205f40ba817920b2076c27a837101ae358c84591330a1249cc29980870dc2155c34b87a50af615e402e805f0b1a16241ce465986d621bc32c46d78ea620646b3844708920fdca1f8f3a8cb305f48a546538e1606421b5c6591f9e194c36b8ef906d63f3c3298fd71f121b5c77c8fd306463f3461b8fcb042a394c1d18fd08db308742d68c228daf19648708fce8d4f00e429a867b8c66186232bc63f089d194e32b86531f91198600984cd09ae446a32ccb1b1f11195e6798f888ca7328c326c23d14390dae7eb836b07ae3f347e983231f110dae7ea8f8906d638a437087531bea3f347e88c3707423f2a020c5ff0a86002a01dc0410076011c71b42e793ba0bbc173463993e62d0a31acac913f20b7c588462f9142307ca1c4607821e072403c90b48bef241494f456388d24f5228fc5c90be913e6ac185270caa17d2277c1a1103d0596568816513ad13261eb8416898313041d483a71de513068d883ad1da512fe8389056894322ac7b583a31c95127e031841688c710540d98462893b127423c8562893b283c2368a068937005c00f809d01010ceeaf1833b1c15103ea68840f07520e8c7f4448d825e0dfa0a1c04f0286366a23dc0392b1d109e69589a9092226b2207ce57073639621e7ce471dbe39cc77683231dd10ee60ea876084f3520461841e78c86079c1a68ceb122d079e1e7859b05420d3413c842701ba140c0f3827d00321f8c6758231077223e21e7c6410b360a841a6827903ce18f4281842711b214c42e886610fc648ac207939b19d608ec198862d079e12e42108ec508f641ac30c91d288f711ec24e848d0936268224ecb7108e62dd224dc48d17b22f2455e8a8c891b305c9a2447b88ce11b45ec89ab177a57145c043cf8b360a841a6827904fa109c06e85030c82009ca3687e303ce18bc0eb80d1079d109e11d85030b360a841a6827d0032079c3a6939b004e386c213446ba076450c8a38f43064644c2213c38301a210841f8440f8a06190431e85b50c2d0f3e11883cf11f10efe8db913a8773079c45e83c307061112106cda329420a54ac840d3aafe1234235820c800f001c06943b7800e19ea1cec0070fe50e26003938486fb001c36c435f800e484a18ec00727f90a5e003938884cb001c5814263800e1b6a0cfc007033d067600386a68337001c32c4191800e1f320a4c0070f510376320863d089d02ce032939e812b08543ca4037881e0e4a005c4fb0bae13a2003c00b000e02cc01b823f1c3d00de0038a1f19c5002e0038d990a06001c0598df110c23662003c00b0752001c04a8bf4800f052404a800701ba002c24f849b09ee00dc6178191180604c410b85ed19e21e2c23d4191806e052404a8213185d05261d3800a812b001c0598149012a321c10a800b074e37f20a4c215016603740058045074e37941be8e30800f001c01b8c0f00160e9c10a8dca806f0ea4005c0070166002c6c090e11b6d002e0058d8d016600dc60480dd042208546648d531b4a12f437087531a46064492640378016363406e80b3006e0eb46d285151992085c3038d53052608fc63980131b563464ac686e10ea63164676400b81ba02cc2818861016637dc28184a119460f7c0058e031baa57f46b340dd8166067406e8c9f21c2323206ec19d0166037413180950126066c0a381490886348c6648c091aa6361c68c876b0072147c375929103d20c341428ceb1a59098e13280b281bb067406e80b304c6099698c8443088236346c981910ece1a845f484bf1a59098e059808f012a02443bf84410942127424f849b090e2eb45df84b708322e4206ec0dd033702cc0498095088231f4221828105460aa46c98d871a3234b41328d6a81bb110c220819b1b260a0415182a71a5a354c6c682970166013c06e859117d21e0c3be87170eca098c0c882af181a01bc680419b9b1a02cc02784411a42366c6c98d2d0336064214bc007187106760ce8441052e0e9c10a8cb0833b001c059819d19260c7411c835f074e32c21afcc9f000e324c28a8df92c2631d464c8d91008e0df462e8cb6863b067414bc3a917dd08e60348c30842f13ecadf419d833a0e9c059804f000e0ea410b8dfd1b6e) (ReplayFast.packedGroup 6 0x473a0a2c15507760dac55d95a502ce332c7588409032d024e708929f0c1217442ee844915760eea048c503070600642da9431088605549f885bd253e259c9eb95290892068412d8a1c80371404048886f045e024c43092530706005c00d81450a82357c4b385bd089219322a0c0930fde05160a280910a02024c1c1801b24a62184117886f047a1504650843d097230b45958d3d09390516048886f012614041c1801b002e357c9298861028a1e8411e843d165648ac24e4145847a1404929809110c22872049c4230123140411e823f011f494c5ee402babee085411f802b011e493404982111c0a44d48a69127215e320c37086e5241a1bdc11d8c332231023e9268091011e32ec9968713042244f2015d3f109e21494024924d181a32ec0408dcd0106024c0478091028a0dac275846b0776010c93983a70dc24474854920d0a724a44186823f225208ec104910d0846421c14a86fd1982142401590d3120e32ca389c0491b9a01740a280808d53223c9ea85250d521e5a36ec0b5039e1a2cae385e10e761494354d2750e4e0862352c56f0d6e1afc93a87c5109a47ba2f1d4851936275c1758a308b1b4ab42f186a48b1316242c646a18436219a34dc69b29ee5224265469b949228ec1708a728b1b2c5c56882e11709162641687fe8a530d9c978865888ff2d7c0dd8b5c88931c4c47d890288530f0c211422b84560ca2080c101008e00fc7ae41019bae414a01dc03b1a1639ac01a8f16816702740804033828202ca003cf2f08ce031a002d0371d1d00063ee87fb1a2a2aa436e91e100e6001400180330bda206494f87830a0610f42da83830f9a1fcc01e8f23103e21243ea8ec507ae121478d847f2be21dac3b387630d521a8434d8d35085213142c4858d088e11243ab820900d250fc6238f0f083219e40008529084e4eec003481f95521b7440f91e08fe72aa436e91e10fe6207e4378ec48fe71fec3ea8ec50ff6206455486dd23c234547cc8ef506d600cc2818383087a1f342da85bd253e00141eb84851f2214cc23f8dc30ece1a84214844708921fcc3ab4819842a47823fdd1e1042a3454021836b007e2aa436e91e1000a000c019929f1e1616f4281843d07063c142da8f091d8a21bc1eb8f0d090a3c0423f95f10ece1a8421483a1088e3bfc3f9c06924fe50fc5e6846708322cd406347ddaa72010c60545758ae615d42dc44c98026108426484228fab3c9c01e8f9c8f9b3e5401e8f1e8f073e6c01e8f248eaf3c6401e8f8e8e1f1e4451f46dd98fe3c5c01e8f8c8c93073c20845878bbe1f72232c5a90e9a128a02dcf6d00b6192221ad3c5077504f623a813d2931060e237818288231a04b0a870e880b1b440188897071a119420b438b82c24e621a9cc97257909e6108844304f201341a98069087a179404043539afa08541a983e508090d4e3e68215165610441eb838b09760d4c0be878288230854202d15f22f20e848ba42799afa161c3e6827907ae101424f804d01020f941fb84350821161e13c83e51ea608441a9443587ca1f34045824317e2318a208d1831eaa45bc6ee876b0dd648e482444058116140c3a685ad04f21014a1884350b0e106443084430cbe19b43e684bb042a0824108805d0c120e2c1ef9183209234a4849916f0086142401543df9212149c4fa438ba30a3d5c8b891810646412a13cc6dd0f9a01340458443087a140c9f883df109610441c58cf704f219b42098757010224dc3ac4279a53609e23abc08b2c02238c5a390a502464df426746dd8a0601341c187d5078a1f34045844309761fcc095807d0062033c36e917f1ea6411c6ce829304220eea36ec04d07061f541e2808b0fe601f401884430dba53141e1843d214a1f34108937b09de03c41378757100612ec6a182931f8d1fce045804d07061f541e283c3087a42940408c13173e018c7448c6d0cbe16a425a93c522e91c8e03e87228fab01341c183f10f9b08546328ca310de08d48bc916b208a42cc27885391e9e45dca1d86e117ba1d4c21f8dc322e51ef60268b9f288a2112208cd09082216642cd903c812f025c12147a99c2223ba3c5c309173d1e0e8bd83a122c90d4e10a8f571e6e3c542788443087a12ec1a98f510262341a3bfc4bb2a9e0a4c1439026893f01a424f477d8842108c1e284168ef73fbc0bd8f5e8993225c2644765892a064a3acc02522051d5e221859b17ba0f44184821504124a7c5f2823319091d5609888748e93544c50b8d748caf18ec32b4723813a1c8a377c9bb149a0b8c535446bab5a0eee89c81ed077611ac76d43bb8dde3abc4378eda83db1bbc7579139083a08540f686ef1d5e50c4891874907ee44e48a284eb080644c41dd9147046a08f485691150f960c3444643bb8dde3abc81d85331a9a0eec6ee8083249a3d0a3a4c04720751c5e91b86ef8dde07b476d886122711bbe377823d222a3d0c0c091428ddf1bbc8a28edb227211ac11746efa2721c5c8a386fb211207b41d283ab0dde44b489191312bd621841fb8f431bba00d46a6903a8e2f44e40f6924710c239dc7a1836b047a05ec88a46fb8a4a3ed2377c3a5075644b461b912288d70f5c1f2846a8db70f5c11746d788860daa34bc4f522511a1e023891a808b011402187d4832f27dc5088197141117d631c85f51b7219c45e2888f2a0117d6aba85f50386))) (q (q (ReplayFast.packedGroup 6 0x1bd49c984b90882044c210890b1ab1044e8f381130b86200a30dc21309f6186c28a852f042a05542ff86030026083c2dc85a908821c043f785431b22108c41b961a8c37084c3e6881f0c3616d4a87461b8886085440f820b11b6004c10984fb0c362c2437a877c8c370fa430d84a28efb207c10a820f0426355c94780130b4e24443be481f842a084c9478443041620645f2882d103e236a416c6670dea004c410852b041e090c415cbe70b712086154825a903f084c10a8155103214ac10786030886355c0098041082e21023bec4b925561df49bd4819820a0d4a408c44311b51ffe2e686c48ff70a8c67c47f38b8e1d6c2cb832a8fdf16e42a193808f03508c8d591a121de13d462846c5a1ca1e0436247dda2ea40043eac17f239d129e27a84a68e971eec9034113a1fa432c8e691d322ea044c835433d867a0cd444346d99a8a271a358c0b70ada49b49834045808a3e3234bce57051a3a521f5c56f0d06160a1f0c3e11d5a08bc3c18ea687c33ab41f583e11c763a9c10786971d690fae36c8eb087c33a9c1f083e707b63ad47588eab09e6399c11d82331d4a39fc173863323f207741b58b371d210f861f0823f07d50f861f08eb51d4e13cc7588e670d621d2c37b92e51d4a18cc39282331cfd1e0e6798e668db3110c901836b02fa38ea356c59918d11a5e9128e6689ef13dc34b400d83aa0032355c34d26b512c60e884b1218a22da0e6c1cd08ea5622323c6470ca2160a28fc0791881117622e84751021021604284431946147c231457f8eb609e228fc57f0a3e021422190630ace423c27f86ab054a2f72355d60b298a12dc25a8cf90616068c32e95b689fb13f4adf453b9d7645e41d6917481e30464078451799ee4a3c46e45118e9a206c636439f873e36a4751439f873e0eac87b420f8f0608fc107844308c708f45ee420f8a761aac10787830faa1454231944511b5118e11f853b0d56083c3c185150a26144426b86d909f6145c62b842f08c61ab228bc53b0d56083c3c187d50fba111410a823f0a761aac107851709ae084c27d823d00aa08d41558c5517f11f762958281020e03fc3ee84b7042a068c0d2885e8fbb4f145ea47d58a76084c08287cd842a05523c1c53b04260854acf86d90f0614ec355820f07ce14ac11e83e3042a08d41ec82130a2a1f3428a866328be369c6798cc70546041c90047cd85022c54595945f121a0a8c2208cf30302381a107cc5d0b56083a29dc23d0f060d4c30185ff0a761e4e045866a8f07159c36c4767a4a21f8c7b68bf6882b10541ed84168ec70cfc9bc475f8d1602d43abc6a508a51c9e05a81c326160d0c38bc7430dba1afc96a4713a4ea444c1274263819647ec13146258e5e31149f98ff28c43188431287928213304c084449f8102127c210445b88b621ea37ec08b0cba144c00546fb8a2a3172330c08b18591966109901487734a3c6ab83b88c9b4c2ca2c93028c8b1f0c57c824e8c4f12544ed458d8b1a0b5a303c87329460a3c42c45dd83a607444c645dba2c62ccc16e82eb1671170620183f28b5f033c609812b284d16161d383ba876301e451b875f076115e6488835287170ce41c5450b8c4e20aa08bc345022d053e23786068237046c0a744dd8bb6327219bc50b066d07b626e81ec8a83005c2c2422b8c4e08aa27cc68b0cb111ee0f38988808f011c23d44cd85fa198225fc54709d112861988ea888a30d2447f435590da30ea19bc2fd227d0c9e25088c68637022c19341ed899a32520cbc4bf1159062e13482d082cf19fca4c4145828a282c0b389f726b228420a2c93d13ee073c0b38a11141a065c0f6818b141e07643d08527136e178405a870306620cdc0a2418b93ee065c49e85bd031507b60cb893d13ee073c0b38a11141a07f43a186bf03da0d0c4db8791075a17820cbc9f702ce284450682db06360d0c0cb8355262a26da0cbc9f702ce28441a1869305b60bfc0cb89e110ae1754503435593ee059c50882db06360d0c49e8a0d03fa1cec33e830506aa15e40cb831d05fe435c66d89f086ab27dc0b38a11068624f450681cf0bc226da18dc93d141a27dc0fe87410f821cfc3e88167142219f427c8a0e82cf0d542db8a0f13ee28340b389f10a8211420b3ca0d141e149c1aa816713ee0c6c4f087a10b9a18aa18dc5af281a0c6c2f385c08ba3149c23995d88a831d043e08a0d2b9226da1aac9f702ce24f40c5ca0d139a0cfc97987410f821cec93a87430d7e1a2c4db856f0f864fac37d879082cf27dc50682db160e1d0c35f893d02ce028c9af89b682cf16d40b3830b069e24f428f82db13ee2834121821b276a26da0b3c18b02ce27dc17c89cd067e24f428f8a0d05b62c1c39d85ad0b7e0d5228fc01b01090d5639589d30d2227dc1aa883d26fa063c9ad8645141227c4101816324b2094c16c89b7021602d40ce418b8b6a27dc5078a0d05b62c1c3a087c10e7e1f44345818b01ba149c28f418b941a15acac1416793ee282c16d92bf0e861e7c27287410f821afc506893d266626da0a2c1f3095a27c2049c12f06d50246048822f2c16024484a80191a224cb4117843d0b7a16a42da809302aa1d2438d89cc812705541fd8daf27ca2aec38b904d0e92062c8e740918a06110c21e85bd27e250c404885b502aa4a7c049865d028a11249158abb0b6a2cac67081670846) (ReplayFast.packedGroup 6 0x1a54000833306a60a0409180270052005c27d94d51d12083c105852f07d20b140028215042614940e093c5039a3514134859f11b6005c21e817107050736130887d104e15b443b9589039a128c0e989308383085409180290002070446d4333804e00a427d8001192e082c1f482c5000a084c2e183330c2e187c13e86d88667001416285c30002244427d820b07d200a410989c71a8a47a440042c58426048c1dd821504cf0f841d1912a83cb18749b041c189f60fa421e8c568247000410b40e184c225ec413856d016e36f4937876d10fa1eec2c186790969002e25a84b70cba54ea000c2150016038400380010a56082c2ff8603000a084c27d80130b7a27a419990a7046208ec2a19031271a048a070c5bd0176004c000800b0a5617fc30184fb0382150c2da844101c220a45d48add173640e413341c1802619aa000c5bd0001044e0998131143e395a000c005041e180c2ff8013042614ac2dc85430176044c0f280e1001608543a482c509f6082c1218445070243d400383311182000433b85310b6a16a429281c106a20c342fb816f0a1611945a3856b07f1001e109800687f3221427a8619167a19f490387bb0f8e49d43a283670c6a2dcc4a9814f0ddd0b16901844481c3180c2ff852b0b6a0854107800508861fbc11d80ab009e06a40708b47072e198a0f2c1130c0617fc00982130a5616e42a185b50176002c10a820f000a13ec091844303ca0d442fb850b08ca543420e88da83cb083c6cd8242824716d4009821309f6048c3a441138c0617fc00982130a5616e42a185b50176002c1058215041e13ec21e84410e92044c091c41d08ca24141a8875b08b5044e1f9823b08b61d9c115875a817714ac0f2882a8017004c29585ff0c0614fc0058013058a114c05d85bd0246123c105820f000a084c27d811310020fe2247c0050a4a123ca2b856f1361123e316862682270744107800509f6149448284650226123c0a292f5142a0fc405188528247002c05d82c508a616f41058215041e001410984fb126a128c23383f912821964091952889473b8c84f91d320d6154c86644538b7a004c29585b9001600140e382c50176004c255820b041e17fc301821309f614942a185b513b60fe4400890508ca044c97a89d887f3479c38d823b12560512162c005058a16d451942c5800a002c33f82c50a5628044a380bb0026083c2ff860309f6270425f854307f237fc05183f102890fe60028f60858b0014500800b128e004c295820b041e270405a83f88177004c00584ab0a56082c10785ff000a13ec21080bb058a28cc4a389c10cfe02d450083f988a64d143e983f90662028c121833317ce00b2229c4fb0bfe14ac05d8a330426123c2518a24858b002c2558421000a114c6d08525000a24cc2b782c50f8a1e7c27d85ff0a56004c05d894b04264f644a184a38c421192229c00b0956108427d85ff0a56004c05d8423042a083c00282130a4a114c4da93591389114e0e88689095615bc05a888f17820b1435287bb08a649d405192890436090c19890a316de281424789fd078e16e205dc5b30949002e1098005001602ec1988215145627fc4a286dd137d02eeb05823b0a5617fc3018005042613ec29280bb083a004c9eb81a10a1e128c31088070d5a1222251c3310946280450289fd13f219f430784930ada4852251cd170662102e25184f7144a124c205450f8026083c2ff86030b4e03442a183f289ef1a041b387410f821784903856d1371128e51985e11389102e340841106ce28944a18de1142902ee00284190289002e25185bd2c16143c20582130a56083c00284fb0bea002c4ed89cb0e4e26c2005c79309f6083c295850f0bea082c27b840b0016001429280bb039e0b740da85e1136517d60458c6a8177082c3c984f7000a277c30185ff0a862f9c287840b0016083c2928a050cfa02ec39987c50c8e160c1c5856b0a1627ba05dcd170d7e051420c8635016e02ea287c00b042614ac10585ff000a13ec2de850f214e05a2287c5bd0016082c002816909ef2f9c10984fb1046143c0d593691001102e005852b041600142de83338bfe084c27d89e91046143c85381ab10022f9c9b4400b8a56083c002800b1402251c4e080b50b6a28cc34087f50082028c2b586690485010605a86150fea1c4c39d400b800a1494005856b0082345c4514041801615ac0458215041e180c0028525127626d4020824304362f9c94485a724ea1d2c502404184260f841dd83a9046617d44548dbf215244a481a840b09ee513c88e86e10dca483437b8c328017084c10a808b0a56083c2ff8603000a13ec25280410cd2002c2858243066617d6666931c866722a42de8332894700145158213128a128c2da8a2e894727fc39389be82eb15bc05a817482273d6c5e0400787c2024c1dd400584261f3410a84fb0416044c5f286f50bfe186c11984430146004c1098525251e14ac487877d0cce128c25286210882364411d851703aa16f43ad88a9000a109c4848007166a204caba875f05ba119c5264007800e17d2333c77d0226199c220950c8ccf199c00984fb08c91df64018667022613ec009881108ca1df2401c1130a56084c0098d570c06110c020841711b61df6af78420822713ec105861b0466004c10983e90a5e085440c8b4512222c2428985151aae)) (q (ReplayFast.packedGroup 6 0x1cc4050406f9ed246cc8de832320bd013e0008966802307d41609076801f01e4258400b8886000e00190bb046608c47ae859522a1002600182352175000e001919f001208f48a84009801216547ae4009800608fc8cf4003a0a614d4154800b22a2002488f828f0002467439786e1241a089c001867b23350026004826680170aa482984f504763d740808db480130ccc7ae82c520a60aa401c84f50676447c8f586e1241a0b4c29a82230ade089c044808300220024373873702b21bb40f883331eba013c6c5828f068e003c87680e304be002c26281ff212e09440379275083e461a005d053007213d48f586e10dda013c0ed87a50566002c8ce42b38b3a141c84b806f230d097e15686f4801f0a3c1138089001e002411187d904be244c159858f0ca6094219dc1f106663d7411d915120a600e415484f50002467460886e10dda081c84b8dc9055a1bd48768c510882465a199d05300720aa427a8db485a7414c01c82a90a6a13d48f58d7f0dc2483463c8f5d04760ccc8a841f183e23b241549053001646741698c10866718cc8cd41f18422414c7f68043055213d488f829303e20b4e370920d18f23d7416283331fd90aa6169830d19d63fb41548f5d058a0cce0bf919a85a70aa47ae90ed061e0b1611d915085530c3482992390dca1bdc16982c50552504436142d381461a82162cfed02fa466a133c2111d9108e6973939d258108bead58a530e9a360a0e0c4b5096e1974a764127838201a4093939f047208f459541c1838208e410bc5c10841070609383bb288a01a411c838500e610641c983951aa2135c0e0854f12f6209c1308be11a62170c0e6c67d110d049ea228069273e08e41c28073024e10646a881cd047a345c50e826112f62b0441341cd88320e5426b83930383284c9d941278b624f140098209042a049c210854b0ff9049e9e2944500d24e7c11c844507e610bc8ef84d72585044e1a8875b062503fe1a8857e81c30ea41dd408b847e3ce411e910d03024492018c851208100a614982851f89001e1e18416800b1dfc4344001800e002c01480050002480c5954001800a00a40008007042a085c207866302fe5482002c443042600a41dd8001041e13ec2978513000e001410a82170416149401885c3138e178c169866328be33ac147935b099621546d990bf0be500c62208443042600a41dd8001041e13ec29783e9000e022c0028215042e082c1a987fb0502041c07f8d450cc6517c19e81790d4608cc01d87808053000410784fb0a5e001c002800b042a085c01480e1039a271c2e180310dea110c08380ff0cc6369c3519617046628a49c087a08063084c0038001000a03840e689c7055600a427d852f0a26325c1f4808b042a085c0898c57120224646ca843d0356068c09392570cb647a4196803104660152089c0e100021494089813308de11e440a89a48227000400280e1039a271c2e18113146a0704172834313d9044e0708001041e001c0058215042e044c25d41cd81c200a4000820f09f614bc2898007000a002c10a82170416084c169882303464d941a987fb095a369c25d845b0227131c901843d1cda39846a183a309ea21d406b916081c3038410982150002085c2218b0a81c3084c00582150002001c10b8dbf24062872014c00109f60fa4003808b000a085410b8213278a315c21e8b0b2a2221f44e384c708ea11cc2e18a34800f000410b84fb04160014109847b000e15541f4852f29aa24440148d450a261a54227860b01c24f1467383490b3d038619883bb10fa55d49c88886800f001c1548029800215e2003c23d0026084c27d8001041603847b6847b000a002c10a82170a4a0fa4297891118ae2e8421e8281039a19dc00387a1110a10640898028839b517c207837f0675038600084fb08f60cc4002800b042a085c10582130a4a038411786db0aaa244420c9029087a0e0413381cd125e38342434267800a08540008525000e209c4bd82610c5e01e40a790bd1029073668b840b038326d450189fb08962802070c0e10002244400084fb29e9048e4e5893513621b744eb40e18502004c00084fb08f6001410a82170416084c29283e91a8a517c6df840f067618bc4bd837f284602d409883b0805325eca118261016e0ec2005c21501c2001401481c10026085400584fb0002082c10985c307020fa462a89c70245070600083e90052225410981c1077600040028e80838300a41078013042a13ec000820b000a084c0e08aed0dfa07643d08145281a35146758748838300044884029842a00a20cfc19f0e1247ba014c02900020d4c15484fb0a5e14541098555041611ec1f48d4506620014091882712f618bc46d87490dba10f45018c57089627ea091c00109f614bc28a821304ce0eea070c00109f656fc46d40af99f2133c36c402981c200a422187dc8053002c000843d09fa022c0148051102e085400280af04664f141058353199a196c2288da7158900a601480e1088608540028213028a398450e81331655038600090e6805313ec00080290ff62f72014c0e1088600a2070c20f07e900a6000821305560d4a005c2c5000a08540918029004e005c000821309f6149410594d51d12073444a81c106a6236c22184b7096a002c0df865b01c2098441383870e92568c5108cfd09ee27ea0e6c0010666) (q (ReplayFast.packedGroup 6 0x28ec5898a4686f30f7c21382c9121227d4aec8c4d2bbe0b9452742e98782155216fc37927a9023e2b3801b89fe108c00d8643047e023c00d842300020ec43ca401b85be108c11f8ca1047a006c00482812846385483642df803613fc00080851c22108c2959433164208fc11e87951c225584887815108260e342ec939f17b905a6466816905d20b7c4bc449787f2410a229c0010431083651c885d08c9001e23284a3000d050e2b69582808f2bb424b40418ade0102022c687008e0112006c5c304760214576823b001a114c60682770422050c65d8233169a0144a0f861f0426113c348823b0846083450c8d1288a7187c229400d8bee003460683fb040e34fc65f45f7847602142da85f7087a48ac185937d253517de10982110443108c0a84013802608820f7c01303dd037e00980de8beb004c3f240af802602ba117c013045d090600982408a23004c2884071802601c202dc01300b502ce00980b28be7004c3914405802610122bac0130ae9176600987588b83004c2fb44978026125a165c013059516e600988c48b67004c43c407b802601ea2d4c0130fcd169e009868e8b3f004c86d45958026235a2bfc01314a515e60098e2c8ad7004c45c456180263512136c01304d905b6009816c8aab004c55b454b80262b0a2a1c013112d14fe00985fa8a67004c614452f802639f2296c0131a9514ae0098c188a27004c47e442b802610aa287c0131611142e00985fc8a0f004c42d44fd80263152268c01309a113ee00988ce89ef004c47c44e980262ac226fc0130ac1136e00988c2805b004c016402580260092058c0130161135e00988ae819b004c06644c780261ff2262c0130fe112fe009852c897b004c2dc44b180261762257c0132a5512ae00987ce894b004c39a426b802609aa251c0130e99123e00987188913004c36f448780261b42232c01309d10c1e18386c288c7402c7be817d23b1116e0e2852888a708cc1944451854a133a214c381015900c614e8cf8805322d401480308737110c02e4313a9561edc1cd83a71ff50bd600984d709be0e5c6368429082d09fe13c8312844323d461441ef89fe4eac3a686568263020413c80870422227c1d388a500660a149a581308103082406b804b010e09e42288085113e0e9c452803300d242342f8934b010208fc37a812b05061b8c86e41318dea437206bc08704f2118a021c087055e09e406b84630976114c2cc808704f213c4021845108b644342f88131052612f417b86e10dce483439482f5055a08248468509161a07bc86e80ef04fe0c3411f82351e9642c498a822088b70e9c0434453810e09e40428451874e456a06bc2af04220abc13c808708a2114c04384bb04f2035c22d8463874e410a22dc4f10ea9114e1578279114a021a228c3a722a50abe2288eb708860abc73044519cd20abc000808708a21ba43a78c8b1c790abe734823f1d860abc22993f11d6d114e11f8ec3143e39a2157cebb07ca287c75b4061855e01842ce445189e23044a1d8e3c873f0e7c87990eb074a3a521c9c0010d3d0b161628de9072606046c442c587c623440c082c4888b021410c441f88f61f7ca94440f99e640fa205c3ad010d0fe682382791cd20eb40c2c001010f00fc25d808701463882043cf5722f2021c8709158807f412c1fc803f030a33cc8ac43f9847e46141fc844322b10fe650f904a87d304bc25d418580360f8c8bc408799e6412a01fcf5701e6412c8c29179007e021c13c8c371d82459c1d1917c810f48948ac403fa4721b9437b86e90d661b843a984f5007e45c419180870a6637ac6ee92410ab257c40e181630ada06149e6920681bf01fc0ea807d01bd0f8602f8fb52b850a2e145952287a7140c23d43b1847a19821cacf1d19e60e4e0008f1d00163c0c1c98f1d1eee3d74281800b1e063dcc149828d052a3cfc7988f4f08f60eb41d08e450f163d9a1c9c39507263d721cacf5d072a04ac1d88e451ee604c479f8213173e3ddc1d08f6687630e540978f72872b509c27880011eed0e4e06b843d1ee10dfe0e287c8867b073c05a871706cd0cee0829562866712b4100801310c5064605a8191073a1c2c15a87c285a7004c9e294450da21342162c4db29fe0eac8c5428b97c63b541d08ee68507320c0f4872f007e3d8a0f7c4f103dd08ae04295eb0df608620d2c5670035048e58986512b3a2d4a05dcca30176190c5ee80bb0b5a18ec21e80130a020f8c90b8423083a005c9b2874d0342069424483d3185a105a05dc0bb010a0a0cad4886f02aa08f411582ab0eb6116c09142839946118a05dc443010a02ec11e877e818f1dfc05dc28306d60a54145902480470c2422180232bde108c1eb83e5058a004c0a981552206019402680df0e6a16d42de80bb253e03fc1978cbc8047008c029804d02a9008e0118443042a0f42011c023058a04ac22191d520da43fc913900280470b1495a95ef002616f42da8e11253e10f428184431b220e0c0a984ef02aa019408c848911c6109c38d80231e5e031c55c864b15d50b1622182c5272a16f465642c58612440a160ccdd20090ac615881951b590ace2578ddc855333cc001429999aa41aa133c37b0f29097e7b682991a7d0946a118002844f0c7c0de422386a21d6c25d41f5947603dc4da41f1867e19c20edc2ff2025040698287a68113) (ReplayFast.packedGroup 6 0x124c5668a1315964b743b881310d96132caf789cb00f2043c062846f02fa04da090c969022604845658131099657bc0a789ca8263044c5688457159504860898ad112d2284c56681630262132c09089cb27de1c0408f83850cba11846de84250f1e1dba090cad1024225a2098c96903862b4408995ef27ae272c0d180792ba60e1456041239062132a089cac902622b442da81232bde044a091c1230d260204563412392d2272c03c8ad1159e11d409141319592132c5688969147615bc85e89cb03864fdc56790c7158d048e16f80b51475048685e8a3a82332b4456785b5099611cc2938638822728ec567896915aa4d743ce87c123f6125434480b503264facae48a3700e60eb426589cb06121aa2083c6551145010634580408203402c7cb81b91f5d03fe08c8e8a80d7440c03540fb817e3342073c14d092d035e1a4820c818302141214037836600da05fc28100090226280886f144e022400285bd06f6002c11f847b17b902eeaf58576811f18ec276406b823616e201bc06b006d016e2f4805a8103106425a401b86b60adc15c819e80130014040801b046a08fc2af8565001214b405f808f098e10c4a6f80bb2991023e004823f000a0004222801b017e020411a85212bce15e405d83dd011d020600280010012006c11e823f010a086498280bf01021084047837b00160b1446940bf820e10a2047c4210f29020604280090432006c2b2855f047a08d4047808101ae06cc05f80c10a8609b4289816b040a0aac44085bd0d2a0dba06bc08500120864982801b0aca16c42884081800a16f40008009010a086400d80050aca157c06b93c504f609b4930808081af001400494e6817706ac97c8486812b103c893408986f602ec1f1800a808733fc3d34005808602cc002855d09fe021410785a70ace006c44a841d008618fc92b81a3123e022425c89c709d5022631d863f09fe101c27d8354800b13fc0448ca10b8e133c5d08597192e0014ad48095083207dc1c88043046a08f41948112812b022426780052b5213fc2e38c970d2a002421088eb080e1e9a002c08909fe171c64b8043000a00240598150800b022427f800500860214a6284b7138e068411e87f32221022600080850112001404a855f0012114c67f828b2b521e9a04ac0851c224a7c044869309ba175c2634089803613fc2b4853d00864f9c11e83290eb60214611821d0d3e2c84002808908a633dc13f408999fe08141048015070621ca002c085000a006c6118ca1043a259a002c043010a48ec27f855f0ac2247c26d93050356068c0d98121011213642cc809506a600140e085f52b52346c01987a6800b0d4c00281010167110c05d4095810a4f5c00280011c22206c145408989fe010c042855f01021582021c0432a5202140218089012a008410294650ce6136411a8567047a321432d85c111d50256044820b003602240108043010a23c4010945303c50226071808501ce114c04280092ac6304a021c0890086021410789670b364eac44a841d03de179c262408980860214107896701124d942ad84df0346078c16b40898086021410789672ad5020610184c68087002400d80850002166c7de84c680130014042823d00fe025400d800900024a7c2b3823f046a01cc2a780b310de0f64252808109de02241968241087216f4642875b018e010c58a4081801216f40028085047a01fc11a807d012a1bd418d800100124a7c059801b07b215ac43785670a9e1d6c0438081206e24241648427039e048c84888a505ba2952040c0010a9e020458a40b3800a021411e807f00fa025400d80010ace08fc11a854f016609045ee86f501f60c6c8f3875b010245d2059c23f047a006c5ee844309360fb204ac009000a08245f24009810a001400d85650abe0024104850e801303fc0028073046a006c2b3823d01ae01fc03e80010aca08fc00480b310de04c404a94f482631a543fd844106360ba45f9837918ed02ce04283bb22ea41ac250828f18f60a8c22080b3101503fe00d8567047a001406b86950842151c9d581050fb9035e104823d0002006c2b380730a9e002407f8beb008604c406b40ff800a08f400d823f020a02541f18bdc812b0214002810509de440c2d8807f001201f411e801b0ace1a542b2823f046a025428892f9188e1ebc21b816b123902560048421287e0252004c23d000a006c2b386950aca157c11f811f0a661344220857f08422f72002c001003615942af823d010a0824002828101fe0aac2cd84c703b6095c13d93c50a5a07b43de84210012508c14c427b9b4202142a7838d0775095e002823d0036159c2b2808503b60a0410494450002157c7b684fd095a4f140268b151986337a0edc5bd000903fe00282090002006c2af8085273e01a407f87a9005903fe9cf8069000a006c2b2855f006609b40258da10ace02142a78695088214bc1d840058412000400d85670aca157c0428005273e01a407f869505a503fe3d484bc800b304c00d8235047a15942b38209000a0004042929f01fe0fec2af80730a9e1d6c021825681ff15942af84b125260ca419684c704f606ac0ed4005810a168467c80af01fe1d6c00242d38066012c9cf8bc300d2271c16983ba87630b4c21a838d904e18bc68f887c84af3684042854f0ac2031c12b84d313d24b6468f86510ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x63e04881e505fa123a0afc17316860d5c0ad80910c3a017c5c085dd131a2e14217848507660f045b580b70ada0ff4086922b163103260488b8500be2e044c692df148a0ecc5b592e7057e29ca048c09100bf2d8c02f8a0312ea2dac064814f1319017e5c2897516d615b44c681c302be2e2433e80b700be2d0c0b0861114261c045ba865b17f64d8458c82fd0b65057e5c2897516d626340af83b325ce1ddc3608b6b0972263405b8a371405057e2b3818f01a2130a064ca1316e9017e5b193df02e618a424583b3061a2e240af88f72aa6017c15690d680bf26340e18b850cfa29cc05a811912ea2dac97386b100be570cad987770eda372436087bb0de20324aee91ff18f1057e4c68b85043629cc94487090eea4b9c5b5897502310526413856f12f602d41ad815f0d6e1afc93a87c523de160c0a482b70bde2c620afc97b016a28da00dc56f016a0d6c00d8190814f345c413856f12f602d41ad82db0e4e280c4ef8839106a06742e683b702be0e248fd87070aa2032406580a702250676413856f12f60d6c50189df0b9a0642088c88713ce55b203ac9c7104e18bc2b7897b016a0b6c68b87a127be0444127821b1aaa01d4051822f02c627945bd8bd706864fe2088cd170ade02d438492750d7e1eec51b80cb2b0601cc51a86dd140501d64bd8235014a029c3d093df1a2e271c1a4830d104e18bc2b780b506b609c4121854f043a131c20c850504c207343e287bb0d7e1dd493a87ed26724ddc12791ef00ea0db429c929103be044c37c8645033a481408881fe839b209c2b785812af2073211ac7a127be345c18688270c5e15bc4bd80b5138e03241ca86b7083249d43b68261049e4ddc10d92911aaa1bfc117876902c633d2117c56f016a0d6c14b80c90d6e1afc93a87c523de560c15a8b31163220ec59c422b8502076210ec009298a069411e8001047e2f740a883cd0f29069600481a5089a0224000960b03ba08ac145420d84320536000906f029a0e9c835414d800608540a6906e83f308440b5414da0d611c41d0905d042205320fbc2ef028907be2eb85ea83db005400f807d0955055e1fa83f307821082033c30117ca04742ef8157272a019c0258bcc83c7090cafb845283bb12dc81684b483b70b6cab441c189e631ba0dcc48905a1061e1e982788187030ca82413182620552061c1870186470a0d9c925124d06b63fb8b74833f03941d683ba830f0eb41d08ed882eb11b4a3740c39dde0e8c8eb40998132030a072c08b042a0362045c16b01b240d429b8175011644a40728f39030e0dac0be9124830f05ac06c90350a6e05d4045912901ca3ce48928181221a08c48548535287607e43708493241a1de4950830d088233ac8908c3f21a50396119823b005642a488683db223a4494173863306d6472c8fc81dd030e4484869830d08fa0394a1a85a504123db421d417588d605ae06c80fd02d6085489e83bb07420534895416b888611c41df415d850254a20a6cb9f00d20134221843d0a0624a488185e5045e3ca207ec39b01b33ab43c18ea701b2438471d40d99d621e0c753817d0dad01de08e956280e315cc2a64025820a04c404d81d500ee03f408187011426434432f80d9004a0f2c103807080ef12e40a6813105b603cc0ae811913a640e466583690e861b4c03b816b17361b545d44077973a01dc5d5416b8a4e40e44e9811906d21d043e095830caa18aa0aec96b15ba132c5708ad90d06058c249811919961eaa0a6c309026104de142839e826312e40ea809b02ae0ee4947810524e2040caf787010cb604644e98ccb08b61cfc39087d1026204dc4e98119172e2c945d593fb05ba2d2c9b68253065e0caa09bc11917460eec2368b95163a149c3ff413195ba2b5c2658aad02470b942e7409b8136172c0a581d50bb2434204dc14b035a037c04d807b0e3a0414002824309720d4206cc7010cb6036409194c50f5a122c2b5807f2529048e06c87010cb6531408187ad0ad50366380865b03aa4d9400a801f00d2036425584d702e62234a6287ad090a10fc08283510426546a090c5170a2a1474304411996c204845b1811916b6112c5334121812257bc4c185b516ca04645ad81450392043c2378b612072048458783590baa299c05a856f146e1aec35b86cb24ea06740a4831d26364a240ad860b1676112410d95528243024417f804e823302444c18119024203d42da82ff028a40e45338b610d3e02d410a86a5146d048608c85e913062d8c87193c703e6299c05a870316c104665b08119012212e42da90e2823304640908b5d02c653ac048898314ce02d458785bd018a332c1be95ef028904660488b6302322c3c2e6903916ca299c2b783590c1e149c1af41219426024208cca1316b902460488a66822702d4089409181222d844c180b516be051408c814508ea2d7a08cc07905bd044e0b0815d0c890246089842316c2299c2b78b5f02322d84533856f130602d40e882df111e4fdc1d58b6300060c24048411996be2d84344898303a24fdc2338b6316b616d41e8802f117603cc665847e82272d845af898300e6108c5338175016a084429382df16c60e9c0488002818b0314567896903862b44089856d016e046456a849504ba5512062c11315a215b44b480b7018a2b5425c89cb0b6a048a062c96903862b4408980b70242) (ReplayFast.packedGroup 6 0x273c1bb845705b6271c85c89d0819b034404e80cd017600ec00680db06ee571417281b481b7149c05d81cf155e0b943ff40cd8076027406d80bb0a4e03440e780cd01da115c1a185e1147d03b605d822515c5036e06885ed0176027401d800d15d642dc1bb845713b6176c0668af281a317b405d809d039e00ec00680d1216e149c4ed80db03e215bcaef88a300e60b6c1dc85da81b7034404e8527013a02ec01d800d039e178452340d1813a1a2c05d83432b8e1d043e090b70a4e57244d880bb039e03b42ab409d8076003458280d1099602744eb80db267a2bba06dc9d708f202ec03c89d7130200ec0068b05068652440b28743142604343ae8af7156a55bc212922a813b0344265803b000a075406d811d05fa13340668aef08da03f40768ae707220e1c2d995630772470404e861300dd03f608e803b004a558a076d0c70075033617e81d5245649c485c88e103da033403f85a90ec1036e2658ab501b602ec0e7803b001a2c141a183650e861afc3c88a4281b700ec0068b050176073c1a183650e861dd452180ed1ba20e8c06d40ed8eea00ec1d280dba6722b9c8638adc81a300ecaf7803b001a2c141a180bb13ae01e434081cf148602d4ae387430d7e032a05dc96b007602ec06280d1039600346dc897312ee19f41b387430eea1cfc3c380ed0d26020406d896d12ca20cc292896681db0b6c01d80bb018a00344bb94910e861dd439f878705fe25944b580db817600ec068869301024f5c4b681a301b625bcae983852672253206dc46f2651034605d803b2bde24d205dc0c5038a00ec0068db9099625cc29385e11299029623c83ba812308a45ff403b812200ec05280bb0996071c1b9894c817702442da897700764d6406240918122036c05285d100750246062803b03a202949ac8a470ade034407680a5007603149ac8a4715c2074434480bb09222bec45d8af3031a0244575957525ee1d6a076c0a5007603149ac8a47016a1a246e089da81a34fdc26540c980024a7a05dc03b038e029494080c5268a4d6419885b51b72227444c86bd0f190296062803b014a4d6458240a5817602944eb803b0d1a25cc0e880c901a21e5c3ce87a324ea47ec3a2836905b6290c3c880730cea4a3c4b98a43016a4f8410d824b03e6114a068c4cb08e61392064c4cb08e655d205dc03b01764bb43a1879f26ba16d458240bb8b6a5402052c03b0d1a25cc52180b51b8102462398467099622ec579403b812225c457e803b05b6029452080b50ade132c06281cf2b92149c40787bb0bc201cc93a8331157e2f149479352814b16d458080c500760b6c57e89710e4e290204ac5b5178900ee01d8afd12e2031434580a525dd00ee01d8afd12e201e44ea83090996031429380ba80772bf44b8803b148215bc06281cf03fa228c39d852524ea14343e1403b80e603941bd8095019200ea048c09113a9025657e84cb0a4e01cc072837b042a025201dc3bb01a201cc07283a700760854068c3bb06d603640aa812f13a9032606285b5019225c457e80c503fa1cf43dc837715ca2f1458084eb253e11ac20181fb15ea034436e8a4081a3012c034844102d903264b88afd0a4a02ee0e189c91145029605a8a40812329044b88afd018a42dc26585b500f207243c891fb0e822f14978408f818a1a2c04795ef018a2b6c9ac8ae0811f02d40a2808f1b822b6a047c0c50d1600340a280b5146e47ec3a08ccb2b8d011e293844b07d62d9c4c287c5017a070c5be403ba84640fa00cc1372945003601d85c3001a16d425c81d9003200141dd86ab2a82011c039821504120322023c5c30b6a076406c8001075a025200cc00d007616fc2da85c3097222542219223286205140ec88c101fa0dac0be8408801b16b42df88950076107425185b50b8612e434880850d5600349118929087a495c1858017003248ac0d182cb011e09f416c93550b920cc4023400d810a1aac10985ad0b7e225401d841d094616d42e184b90d220c2c44682cb04220034ac582110b6a10741858213010a079c11880dd1a7e172427b8091080615f2006c5ad0b7e225401d841d09461a442da84b90b860c2c16580850d562234108800d03ce037469f85c9008f1274048400d801a12e401d80850d5622340a2821326aa039c1578871011e020c28f400d810a1aac01d888d097205142da823b001a0abc03c91b8807716fc2d685b50b8612e444a86910c5a034420c856727be000405d82110616381410382ad014a011c11d82310076222c41f85350e4a070430c87b1209e120c80b40bb800212e49ef80d10b5a16d42e180bb00e6304c104827d019340a44e383bb01160e9c04a40bb8002225420c80d10b6a170c25c87a71aa2271c6c740a5abd61fac71380ba8123345c0a281d902320d8438a873f172e043c36587d1027203dc56e85cf0995017e2518e1a806b02445c4898d170a017c5c0935d0f3a1f043cb872b24ea125434488ed11d229cc2b780b50326371c8f7824f2802046401a80a500b214d42a9811301922d0c5ac864f063903260488b8900be2e0424a898d170a4bdc97a8b6b076608e2048c5c300be2e044c68b850d120314064815b02e62d0c1ab81a114e602d40488a0302be06b2048c09101da2dd499b83c70b7e14b2076c98d14e602d404881e500be2e042ee818f1632095407682db091d)) (q (ReplayFast.packedGroup 6 0x7f60b3868b05d60d8c3a087c1218e07f40a1895683fb060c0b3414f801a00bc0b38961154e29f40a78a8912ea097454c414f8d16571c3a087c10e861dd435f81cf1b7a1fb41d2814e820f00bc08381fb953e0894047410780760bac46481670a4e041a0e9c08f1541066604689c30307073c12c4135846a023a017c135005e124409a81830b6a00bc0cc816726b22a6c53f92f70e3e09d46bb8a92833312544b1402f826a16d4017935912c500be0cc813503a6059c94087a30e8a16d497481fd066207c40c1835d026a16d49ac8a5515360b8c3149617138a568c1378241005d06662da85bd026a00ec0f892e90f12258a0c1c1350b6a093a09ac1fb0d26059c0c181cf021a0cfc97887430d7e1cfc36595c5026a1c040a28081137104d603c8a37033204d20fdc26504ae043419f818302ce57145428a79039e4bc439e87b904f64bdc0fd8a9484cb059c0c181cf021a0cfc978873b0e5609ec3458611071605843868a4f04a6177c17f826524764ad40cc8a8d137e11bca6741df8c224a720c1c10d12ba09ec2da81df2bde02349de87430da6059c34580f7022e256c509818312b109f64ac8a1312b509ee2da827b02ce258c5508a7f2b8a1354545427b82ce16d44b18aa10d2657bc4e28a7f03e20cd412b835d14aa0b8c1bb8081151509d69ac8a8a82cf059c55285b502ce2a940068a9d049600ec551827506624de213acaa302ce2a940068a9d049600ec34682eb29ca1d0c3cf833f001235a43a38a9708d24df44498a8e849716dc117824a82cf09d44e0895f26161d0c3cf827b02ce2a7213dd30b0e861afc13a89c112be073c13d8aa300f229ec4af960b08321fb4543427b84ea270485b895e84eb18b413d8a5105fa09d40478a9d077209ec528862d04ea023c54e807d00fe1c0432e8bcc84f718b44af81cf04ea023c5518a9d05ca1734a48873d0f7209ec01d880503f611b454b8a13151d09ee181833b0776047c2368a8e84eb57bc9ac8a9c84e353144ba90b71379096629382eb020d093e1278a7504ae0d2c4b1808f066a0dfcaba92e90e8612443cf8a9b21aa119c4e288bb1525093e9938256811f023c127425792a2298412c8a6514ae29641a1825714c6023c52f825d14ba25d4ae28a5a84bb4c2c39e87b903f50966530825714c625440068a5f03a2295c117803b05d6278a12bc25914be16d412b8a6484b300345328a5714c225441a18a592b8a135452d4257a6b2295a127c217154d092e2da8224803f16d400f8235044a08bc006800926fa081c23983bb1aba1a6a00fc225045e005c00f82010d3611cc10383ba803f08dc11a4017802e007c1148b4c844b29cc112833f0473170c01d422594e608945519575268a5714233849114fa2a245488a9907824c2211ac5c305da170c11a822504721a144da81f5270508e653982358b8608d44e1868d044a0bb409e42358b861d8c01d422f8b86023e112821714ea2a943a889c508e6164c047957505b60b9401d8a5506620cd41998a64844b2584112803b12a60bac0e989e312bd089610b85c312c5085e10b935912a5085e10b935914e1085e9ac85d114e504ce3c48a6c812704cc04941498af23612053c149014d07fe8e490751ef247d48ec41edaa6e13e45d28b8083cb388c51483f483bf258c1a089528033006442c41cd85fa0a6a0e0c1cd0a0643840e084430002539c0aa9295000a00c4006842307ae077a018c0310fe5077e8f0862d03be071e0e38e4883bf39b44738e2123ee18620e6c1c108860004a73803b039a07661da83ad1cba0a5473841cda00a0a5483741c1800207041578443010e071e1d68b2a8383110c0aa821321c214ea0d6d16922ba3d341919164834b45b48bf83231ea5068e20582ae820f041c362419d820a00ea0c8c32306223eb20c7c00901da0fd20c6c46716ed05ce05a82de82af00240ab416d851a3a7a0b2c3490075057ea3b80ba82b7263c2498986829f15b49034139869e00ea09bc28d1d35044e181803a821b16f401d40fd89822352076c2170845036e1d583ad19f503464ba8a88819b0a4c25d40c587c6069205dc2ab018e00ea04ec09d050e0a4c817409d9f820a147cc4099881a0262046c0bb0b86252c49d8d17013a02344a18343082102ee49d8d17013a02344a1803b067e02ec4a2800d0822252a05dc93b00760cfc9a2809d811a250c2488493128a00344a5408d928e02744a5867d126615bc23e8809101a02ec4a280c5007624ec68b834326164c542f087430e76154c2a8877524ea1cac0a28975127e02f45b99377043602346aa8aff1272183418e858b0631031604e894b068a02ec4a28947126615bc23e8809101a24ec68b930b262a17843a1873b0aa615443ba92750e5605144ba893f017a2dcc9bb83b3011a4bd457f893904b24f8a05dc09d12964d6449d409d801a36844a28947126615bc2da93f71291023e17585928077031404e868b0176023c01d8079019a5714ae387430d7e1c3a066c34301b500ee01d80cd09961a4c380808f013a02ec01d800d139e09d4ae2408f81a2023a06dc08f019a132c01d800d01b6135457540db8176027406684cb00760034af789db00f21a2c0e780b72b8a053c560841b15e60e149c781b4811f0334265809d0076003405d808f1479034601d80cd09aa132a066c0d10bda02ec04e90b7019a) (q (ReplayFast.packedGroup 6 0x8b420285af1fea3bf41598fea80c316f4024807d0502085401e8421047608c41a4834f054213bc97c824101fe1a540048e0502ae10cc2d78bf30625012601e842100e616f403080bb0b36049c040804907b6127c2e284a281030a042e1942301ca02043bd8b1480c316f414082150c4a1b84376803d041201cc1a782a1024e508c072806101035444490811126b221f2030ccdf2132462403090ee80b70d6c05a8262807b002414082a9009a16f401e812b00fa170c277805b04f22de404080ab0482033c13784a916b22d54239900081030fc4121809f0039016e01e82a91192085400485bd0b8607b488184ef087a003c1408073066208ec118834905420e5476283f101e207a41d982410dd2020c1e285410d6602a41f080b501961ae48fd87b90e8214a45b682c9108618da01ec2a9041216f4039816b05022e7ca418065087a117c9e29001236a427c8e691cf077a05fc0c390fc805f33cc072401f96f200ea00bc73b24ea1d0c3ba8b731ac233d42408400801f00bc08c802f001e003453a8953002e26d402d8a6b142629b400f8693010216f4534882502c6124c01d80b714920d141be401f805e003c00b805b14d6284c536800d14ea124c53989b514e2254c3798479011e29248e784192171005e007803d005e003453a8953003e57bc0828a73038600ec00b86d514d9016e0178a7112a6003c01e89b508de043c05286c90d9a016c3eb8a690832582c3118a72814b072403c921c80b702dc3c2403d805e03cc00f89b5007a29cc02d808f85b600bc4a981c914e2003c0068a750cfa149c23c80790de61f6c5248a6b271e0e141d785f880b700bc08c8001005e00f453980f3003e26d4538805b0502149c23c91d719be47440be83e51ef5016e017803d14e603cc00f89b505da029201ec0f3003e00bc2de81f4803f00bc007801f2bde29ca00fc02f001e003453a801714da124c538852703aa1c0432e801f08da29ac08f86b52536334c18182fd24a254cc01d401f8002475a00bc02f14e2003c4a987011426196c535846d018e25d49b08a690b664d2417e8a48801f00f4017801714e6003c047824b00760d3412b8a71026a045452482fd11c200bc538803d12a6074400b8a7308e652943cd87d10a4e1a249f68a6a802f00bc00b85b514e9005e00b803d005e254c5388689001e0cc4316824f069200ec24a935d0f2e1e643b686cf003e03cc1e8807305620464051805b25ee04ca02dc02f14e2254c0048a6908424b9c1d983f0803f00bc316800f007a093c1a4803b14e2062408c8689066206ec53680a3092a4bdc0ab84210886400a00bc03d005e254c5388689001e0cc44da85b514ea093c1a481f5092a0b0c0ca8dc0801f00f400b801f00b618b41278217005e0d744a989b50cfe07d4007405b807a005c02d803b003e19fc0178953136a2ba452440c7805e046202dc03d002e16f410b401f807a005c10b862d049e0c242e0801f0b7a016c2ef8be51c1e08241e8928f02061ecc196405b807a005c10b802f061218b412785c1003e49446c88a6b002e00ec1a2803d092a119c8bd401f997a0cac0d0848e802f00f4017801704ae29c453a85b50496089401d801f022a292200fc02f002e29d4004803d0b6a08d4125805b15da4df42d685bf05fa047419b93c71c1e0b5400f82090fc62f743b9929b05ea108202dc02f002e00f453a824b007616d411a82570012016c00f844326fa4f1c19c8a49272e09548138cf321b9016e0178017014600f453a824b007616d4112823514e2254c0e8825700120ce40b092eb09224df45369337273629ac0ed80c6802f00bc53a803d0b6a08d4017801701a2292417e80f714d6016c03f810323c503de2da802f044a29c44a985630f361f4431140d1807a16d4017824b00760894538895303a20b844f1403d94de00be01780f701a200f42e181d2807b034407b802f03f600f4117816726161cf43dc873f0fa229e41a1862d0d2a149c0c2834904ae077c2498a950c461714546811f085e0f1c297403d81a200f40178135137d034601e8107011a073c00689c501a2059c345930b028a37844dc841904e219341d981dc820f034400680f702ce0c0c0ea81050d6a0bec08389631526295423682e51899041e06881d501ee041417d83030d6a059c0e28343020e253c4ac852702e9041e0e280d103aa03dc08282fb06061ad4a73807302ce4c2c39f87430fa21afc3f68107022e048c5254117838a03dca73807326161d0c35f87ed060616cc12e8701298a196c20c93611505041e53b90c715010346006802f154e0d0c0a7403d807a03440068963005e42dc55340d1805e045a01ec02f025604d4083803d01a20d0c249864881a300f401780d1216e2a62068c03d02ce4c2c0e5802f0d1642dc6f080d1027500f6017896105de059c27087430e7a1d0436987b90f8200f499e827c807b0d0c017896102ce1a2c249864d10761c449d1803d02861aba09dc02f216e29f208bc12b026a041e0fd90b712b903de083803b067e00bc0c18c9b02ce13843a186d3001a03dc4b08aa7022e29f454c89752b8a2a2207bc00d030600ec07b802f1936059c270873f0d96066409d89628333060c01d821f01ee239413e802f0306326c0b384e10e7e1b2c09d4183807600bc0b3819902ce041c00681f10076053c0fe818312a9) (ReplayFast.packedGroup 6 0x4009821900860a8c01d804b002611043df86068087012c000806300ba004c021845280cb081406b802102bd018e009803b007a03641b58295221a0eac043405d8002170c025859b0026114c02e8269001e018c4b3801302aa02dc009951a80c7004c110405d840609a40258013098e02b401780ab0486512c1f9405783ae184a025c0570462004c025823b1a160a7c01d80bf042638148f58ceb061a1ba43a786e1241a03f4432929700a9015e000804b0026086422087bf0f4d012e11d82a1009604a202ac0fd10ca31e4465889a8097079c00982a10096084c02b845100aa01740a8951f0f4d0176190835080ab012c16380130426015415081e700ae2e842cd946d0d2a0d4413981510f4e12cc21540578096084c2cd82a100260bfc30287f90b46248c0108c470f4d012e11d82a10462004c000845300aa166ca3681292a8208041398bff02a21e9c6308ab32bd500be167826a80530c8c7ff40259b661a2416f833d01a5004e009803b00e60094014823b04f20a3c0fc4029804a110c10880250002004c002803b00e605ac1428293007a00bc1e98029003a3bdc7df809d07420c8c7dc871b186e3eea017c025002600ec039816b007a015c118843d05260a3c00280230b6a57bc0df8ce106a20c3401f8909005e109a01fcf09201e0c447d8402f801e02d406586b723f649d43a0928925e20b247848311201d009602b802f0296051c0128499091d009602b802f002600142f98cf3270200940254033842a051c0a58033000a16d494f80670dea00fc01681470296123a01fc82100f60d42017c03f04760844009803b007a00ba01fc211042a004c002803b005e0a14149803d04620174009803b005e00f414981e704460c3401f4057802600ec03982150422304c1048057173e05aca41828f050a0a4c03282790352140c20f801d1f7e0e847dc405780260424009803b042200bc1478293097608ec142821500ae017600e8fb7074e3efa017c073005d015e609801307f60c34002803b051e0a4c25d8231007f33cc77e8ff506223eaa01ec28f019900765558cb48027004c082801c805b126404b401d8026110c00e402b823200ac81c8997174e312419e401d842201cc017801d042a004c108802d0b7a373414082830dc21bb4007939f00660034104803d055a04940c5829f007d00b60168013003a0dec025c423001500b600e821500264e7c211805c803b084400e85bd00960a04039803d0059012e009939f041208441518124807f004c9cf80570502508c05b803f04f21674846401d842a0204a228c1300264e7c00e804b001e084414080730b86508c0728111104e25ec3b2887c8097108400480330412084402581250b3e062c14f83db07864dea00ec42100d2018c1048215009602c4264841500390206009939f00d2099c00540138422004a015c1f70231005e0d8948b01a611dc19e4013802e0134494801300561ad40408419287e005c1f283d7009a0854104850306761c042d985b1094a1f8411684648103004ca62802a80ef15bc29387392b0500ae00980170b7a01cc0b5802b007b003c0068075016e011a015c01700260134a2285bd001e0824006837503720f4c05b8278802f004c00b808f0102085401e8077001a003c052841d018e00ac08c8b23014e31241a182e5157a25f2063c20900fe02ec00680c700f609bc56f82410a86586497e822903c5031e063815e814b004ca62808e8103004c04780a50662020400740c7804e16ca040c2810102005c00985bd001a029e81c81191646274c19e85e10a4e265a052c1d505f5023e0528013002e16f464880a7002e003c00982810b7a023a05bcb5912fe2d5c85e8cfc811f223404740a79a4a01d450e40a5801e004c00b82810b7a0cc4047c00d207204640a2808105de2e9c19e8996810301cc01640178026005c35a81d50e022cfc68d865b26c216ca01ec1d50d2603d42dd84ef167e0324708815f09ba139a00bc5bd1826005c009808100e6171467980e5007a0f9c11983db1862023c04fc07502bd023e27b8e0e807b331c01e40178026005c11e823b0d6a16cc01383c91a35005e118823b047a0cc4104800f0b7a0a8400b4047904e04440bc897b0cfa184419e80a6802f004c68b82151c0a020420c82810c4a1b9437b86e70e521b843a986ed001a01cc2e28cf307e603941d9808f1eda43c400b8046811f25ec1f08260802f0ab42b08531002e35c2023cf651fea05f48d74017802e0bc417980470a4e42f491a90c0802f15bcace80170c9a156200bc4f90bc214a419e8527002e267a040c28104a101760348794807b12ec7a5817d22ad004e0098d7d0502004c2118250805b508c072401d8012063c1f988ef078600b2009c00900e60824007803d08420074026805d1a820f5c464804900fa16f4281843d0b8616c4277910305d21a542518417070a004c13c8b790486146c2a5885d00c32d645ab92d316a9004e1188349094a004c5f94049809a10840398c13288a127c2cf866d016225ec43e88270f7a05ca00ec03d084201242de806101760074055824101de03ac98682150012381414085c3284616bc7f983df1fe1007605d859b00fa01fc004824309de440c14082150c4a1b843a980091c0a10842e285c302ae508c25186950a36199400e841721b21654337839708b2)))) (q (q (ReplayFast.packedGroup 6 0x381400980fd02a21e9c432943b0dc200f401f92251da100fe076803f0ef2001400983a71d2a39ec767850906463b1c2208ecb06e2164461f8c8f08fa0794741403f80264894766403d9c0a004c432943b0dc21bb490687a702a203f401d803d007e0ea484d8059000a43cc3bc80131a1646b41919195080611048d281e1281230fc041844708fa0f5201fc01310ca48948d4403d800a004c1d683ab21de42646e4825504620152010c021007600f403c83a7008500f600280130d2d0086010803b000a0eb41d48dda804300ec00280db2925005610980210476084c00a8021888600ec0028b87183a0eb401e40158462005410980130076110c021807900f60e840108c3700ae478471486e1066210f410382db001e018c01f8145023211e423781cb06c21d0c35f8791132e2644a7093d6807f003421e8085007600140098065171e0c3401f828d2b2638e47508e9909c63a7201fc0131c6a00fc0c88e6480c7004c01d8443008601e403d83a1004230dc198843d05b63afc21184210b6a101c459860b0702052422e838f16de018c46f8e5b02fa390a03dc005002604dc72e40578076084c221801500f20014009830905fa4a5402f823100ad01e60028013027d015e01d84430086004c1d08021088601e4211805680f3110c281808500ae10841eb840700ea1a542eb85c680eb18f432080dd00e2142c33781ee80af0e5472e817d1dc9010e002801302da397a00ac04308860cc4109803b000a08c400780150582015c08c81450396178403c899480af0014221803b2a66301ca49843d010a0f5c6028063001a0d441868057051a05f479a4065801a140c185853f070213a2031cebf084216d41fb80750f95005611880430886084c1d283ad00c600ec00283ad0fd210741fb83a509e2004c0a2801500f230dc841832680c70014221803b0fd2339400991e11c521b9437b80fb09e2003c198843d05b60f5c037801507ee02f42b8908507fe06cc210950d247a1ddc185800d0e8a18143008b8f114e495468b830d02b60c4469740158026478471486e10ea600ec00280fb002a0a347838ddd1ff9010e221843d042600140098309252a1a7402f823100264784042803b000a010c60395330582108c21083d707ee301470b876b0dd647ac27a884902fa4042021c03b000a0eb43f4842307ae010a02fc00d23e21c02021c0050076339400991e1010a0f7c210862d07ee04041468014807b001400982af052a0a247284021800a004c72c828d1d2d005601c8085000a0eb40ff91071e660c8c87c4005802a004c02180050042140c221823f007600041198861007a0a5402f8e63201a40443538fb280bf004c0ec403d802614ea013c3090381008611d8005802a010c009844300760004010803d000a0dac1dd82950345001601080150086110c01d8001000a021c14a900d16823c2a002c0430a06008400a806500c633e417f94132a5206bc86b80270086140c67c86010c0a166c002801308860e841218adf0a36017c25781c70359018e0328043087a00342da806305fa3aca031c5b50086008403140658086110c0108b2a80c7005400981c10615008600980430886005421e803b0002079c1e9823100c60864670806500f6023c0498021040202041a8402180c6010c00080150076110c0f3806500f6023c049843d07a6338411894132a520084040408f802603641498e628103000401d823d002608641e8830d11e2015c14989d9229101ee1dd8293201101960218443047a08c400a803b00c600040f38013043210f48f08e2900ca0e841d687bf1c650196370920d0076019403ac30d06a101961dd82931f5e3c1c63c900a80c7005402183d30b3610f46d785030886004c1e88231047a0cc400082ff282654a42d190d702de0c3401088b30aea017c1cc94b7143606fc031805700ca01d4777817d1c9501d6007801323c201d48ee817d1f0501d609780130a4610b430c85e113fa124c0614065a19e3dec18891da80c7004c8f08e290dc2483403183a1075a390476e8c791d09018e00983cf074a01bc8e0405da2f645d41eb81a480af3c2c7d983112021014e05a80b90151005614e801480a30fa4157402f84de024200ac00f0542010c0008013043200bc004800d047e087490b80c51cee0054590813111e2081421e82690f7e02dc5699032805f0a8c02883bb008605ac000801304320a840178cff075a0e8c897402f808600040098219005e2872028c2a10b7a0a8c00080130432003c0aa805100ae014c051807500b9014e02185030002004c10c8243063e0c94032836f00ea014a02bc1f3001e004c0aa897b104e15bc3e187050e5a094c0bc85c327c60442028c0430026000410c826900ae0034031802f80a200bc055892880c710f40098155001e090ca2580b70f7e0abc0d683a32065015e021800100260864166850304da0b3c0aa806300a2015c0174063848615142a4844f00a7170c34a400b80a60dec264800a809715bc179868b0a521cec93a91ef0f8609340ca82491121010e02180850426018c01d804b0026546c0a887a7052a166c03d80e319d61bd40e68277058e5364060831f15be0c94a8f844f1a4246fc07684b3037901ee0098cf31fde3fcc1d68e5680cf3fcc7d08dc91cad018e14e804280bb004c4bd887d104e02d434487568087) (ReplayFast.packedGroup 6 0x39c14081970a0600c40d5853e804f001401380398886065a013c23b0072009c01e80051c9e0eb47cb403d800a00f41d68cb8807b00140be8f20804f00144234019800a065c0138005032e110c00c4039800a41d473a83ad20f500a6464890907be17841644019800a065c18483d3252a0bf4184820700260a0421e823b01e2017c118850326224a5400c801b0b5a140c211842107020f5c25180750a0d0086002907f0d32408a00ec22717d9006e002906d072a05f47c94019a5320d4200ac00511cd004e108803b054e00ec08983050026005411d801b000a007400c401b800a006c835801d87ca065a00dc1a30b86001451a8f75032e149c1f2906e802b044c01d801d0036008400280151f2e05ec7904021802a001428c83ad1c9e05ec71b401b8486086c00782f9060a0b6c00d800501cd004e089800f05b600740a28019002a108c0068012803b0a9401d401b8b8600141ad808d146a3dd44738d030af615bc9da9289140a277c38386310b9a066a00cc005125a39c200ac00500a2411a009c119184e01041a18998800b006c00e8021000200740098219000a174c0098029003a001400980150ba6086200ac0130f4e110c00e8013001e005400280bb069e00e40aa801901b216f4015403980260064193828b07ae030c657832302fa396a00cc019041e00740098219000a174c00c80130053001405987a680430054002823b16f1006600c801b803a004c229820b003a001400982190ba61e9a00cc4430032006c009800101f9006e00e8019004200e400a8281000a07a437486c70002006c8a6910b01f2404200dc01d003200840098155028a006c1f283ad08c500860498888803700a400cc01d0026114c105801d0026055400c803f004200f400d814500020f940228039002a0a040f486e90d8e0074002804b000a12340be9108809700041dd80f9220901160028f7b091a3cd2021c00102a100f6000800523a2123488040218a4a006c010801d003200fc0098155028a0f9401e403f812604b41dd403d86f6008400e8013003205540028453033e0eb41d2812d028a0f5c2e9806e804300740098525000a114c2e9828a8033008401e8019003a004c229820b20120ea47f94019803a004c0aa80010a06402404988610032051201ec021075600f41d68fee807b00740098453075a0e948708ff71e0e401c63083231ff900860108001200900861d6900080370074009800508a600e42e988bf003617b427a801d002600e400a8281000a114c0f486e50dee02ec198823b0462003c2e988d110b220fc124812d247a1b7417b401b89ea007400980150502001422981e90dca1bdc37387290dd21acc370920d03e602ec198823b04620d3c00785d310b223441cf883f00a6092463c817d247a0c5c18a83070e06070c025867d0035006600c8f0a803b00541409423010a0084009801d1da6084c8d883ad2355007600a82a7002a0a04a1180130042007476780150042004c00e8e57054a05fc157401d99e6084c00e80150502008427a8005007a04bc01f81b721e500fe1d6803d807a0074010915502fe469a00ec021007a12ec00a800504263fcc6448fb7003a0a0400980452b1a1b9c39b86e102b21bb49068303040e019c7d082bb057a343c1198fab1fe214d418787d9048e09143198d1702ee129c1a3858f073900f611d801d99e600f401080131c7e395c00e817b055d00f601f8021002a0a0400980452b1a1b843768753003a084c103803d003a00840be8cc522ad00fe010801d198e3d2a01ec00509763edc77e8ff31a0a00fc01e83a51f5642147f48ddd1fd6100c594403f9a1e0eac7d0403d8026368a010c015010a0074010803d054e004c157800108e2010c7798eef09ea00fa021c01307de13c400a8281000a004c0f586e1241a00fc7508ee11eb208cc746403f802a0a040f586e50dee004c319921902fe396a01ec015054e000400e8005002a008401e8087010a0a04238803f2216476c80880d5025e12a201fc0390002005414080052b1a1b9437b803f00864424246900c808713d4319921902fe3ffa01fc001201205fc8eb403d802a0a9c1d6803d0042140c01f90e10fa900fe4309000807b008400e83ad21c245d2010c01d0042005415380131cc1008600a82a7000200740108087002a00f40bd80010302403201ecf7f054e05fc78540218042007404289af007a0eb40c091d8807b0eb48bf4029875a474a010c015054e008400e801506060214014803d23fa051201ec3d7007a05ec00080130346017201ec03d075a3de41738f6e807b0eb402e4029803a2f72010c01d09760e945ee8021186e3fe40c08efe804312ec00a828128921b843768039040e00840148d0f1f4a0c8c7d14029802a0a0401c84bb00420e94a2486e10ea6030410d90851bba0eb47fe40219e024efc784401d854a005200cc001200a40341eb8028802b00ec00a801d0026000422980050026174c00c401d8076001400080150042110c00e4021802a00ec002801300420364142829308863942010c443000a005401d837b075a1ed40cf4015842600ec0028013002a00f411d8015042600ec0028013004200f601e82af05123a5474f83a71d4500f601d8005007a021c14490f30752441201ec03b000a004ca8d83ab075a0a248774021802a081c10980850042)) (q (ReplayFast.packedGroup 6 0x54009800f00060434000800500e6304c014844301aa007c0068017013d0056009800f00060044002816500020054198810d000200340398209290600a40238091024900460018005002600440138073042a00a4059801913d603446a8841904550046001800f000a004c0088027001a01cc6098215005202cc0348019273e027c01b80bb002f027405b401180060034007800500260cc4118823d02ca005c05e80a3008600bc00d80470022354200dc39301920294b0d84bf080601c200bc2150412005a00cc69318a5005e059807300520cc4006810d008e02440364011801a1064015400984320024008401581220092005c21919fe0042001c0030026000410c8011017a002621e87be8007003c002801300e608541048003001200a40658a2d2a9227ac05a8f6d278a0b7a004c0030412001410a800f0026002406880dd0886006a004c073001600a2001c003000a511410482151826004c08680e3000f01cc01480bb006e0574148858700ea014402683a7011d000e003800302720594118823b06620824002821500e6002400780130052011c0698017003a002e211800b019a02ca005c42307ae0122003c10d00070014009800f00e608241988003000e0854014400793d63db400a40038026001410a85b500e600a4118823b0412304c004800f20d20c3400385df1c1e3db4a418002800f02a406080b102ba0d2c05a8dc11a66064a002c00b0026001434981d50726048401180b3042a028a002c00f0016001405f8013007201cc104821500fe2f942da8029005a001c01b80bb1192025405c81a70522166c8f982dd00ea01ec06791fb031a18cc3ce8af0800f002c11d82310026440c27785b517ca032400280bf018641a42cd830d019e000c494800700ea01640be8054800f000c28180190f52001c210803f074201e200cd43f07ee00641eb801a8033006402b87cb00bd006600c806302fa019200cc7cb006205f40224003816650fc001805d009601bc34c805880070fdc01080190806000a010c3a70042019a016c00b00660012013c0010179006604987cb0081002e01c821500e60014009800f0016009c00681d509de440c01481530ec2006408580c7014e03142b780b50cfa0cf40e1880f00b600d40b18b7a804f002c01c8209042a01cc00280bf002613bc014802d006e0a4403a8051074217c41d3805301d2023c479843d24364df4013882f2536305a016c013007201cc10a80290412003c0028331047600b401d882f018e029c05a803d05bd00ee1e992ac805b02fc05980ed01a1002e01c8005017e004c0a38141001600ec01685b2807700e4005809b001a01fc03e8215000a08ec83485a90b96110c05f80b301320fca005c0390282051c104807d042a01cc00280bf0026002c01d802d046d00ee0078013066208c401d400b82820b449e3934b01ae09cc336800b016500ee01d803d01020e9c072403d905e031c053868908e602d419e886b006a549a01dc3bb011a017441780c7014e091416f4039800200e401d4005833a0012017c0d901c2020a012c2190ba60042002c10d047200ec0178013004a000405d803700d601cc0598385007a018404b82410156108c00240619192018201ec009007901ae00980250076440c05d859b03aa037c0568c8123d21c0201dc01302a900be00980250176003c1bd80d501b601fc03e8089047200ec017850328620f94002402f80e6090c0178b5916aa2d5c23980768077440c03e807f0a06166c0ea91e50076037c0568c8121c24bf2012c10d004900f6076801a804b004c0078331046208ec09c803d02aa085404880250166034411d823d01d900a60408585011500960aa807f09de440c494843d01fe0904050817107ae00a4012403d8026075408d86b5047608c40aa910309de01ac0a9821500fe028401e80b3194a034201ec503007747941eb8382802702141098012806f00f404383a7006d00661408018802b0a0400a402f805e00ea019c28100650126024803a81c70a040844005800a053204ac28101290376002820c8023001400840dba9ce00ea06bc2810b19035600283f881a7097c01d40d1800a0a62067c281124502be14080ae819b049c01d40cb8502178a063c2810b11031614085da81870a0412d40c18502115205ec005032d02e61408db88167001445840b1850205a2056c2fb007502a614089e8814f0a049db40a58b5600ea051c00528bd0276134803a812f09bc01d4093800a4072048c2a10075023e0028f8c811b001480c4083800a40d2040c005207d01ee0028f9c80f300148374075800a3e5a037c00520a9019e0028f2480cb00147c24063800a408202fc0051e210176002901e80b300147904057800a3c6a02ac00520e9014e0028f8e80a300147cd404b800a41e2022c0051f2101060029050807f001482e403d800a411a01bc005092d00c60029066804f00147cc4025800a41b200ec00520d5005e0f68016803300ec7cf82e103690056aa380b5004a178a009c211000a009c00e85b50032004c14082db01ce003c00a8db9178a0d2c09e950700823dd200ac0050072065c073960b21c2071c00a401d804e00640098031001a075c002803905020c2c0cb8011087a3afc5c3859b058e41ac21183e5006e0072018c0130032009c10380308073001401c4031800a) (q (ReplayFast.packedGroup 1 0x3c0038209000201cc0148503015d001e000800d0d26013c0648e110016082422185d71826511440e93d7000e0684061400f8022000400980090022) (ReplayFast.packedGroup 0 0x260044000800900260014001800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33012 : (runProg 6 (evenMask 217) (s33012,get4 s33012 0) p33012).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h14 h36 h38 h40 h82 h84 h86 h88 h106 h108 h110 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33012 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3939 u38 38),(R (R Z7153 u40 40) u108 108),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),(R (R Z5009 u96 96) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2003,Z5979,Z2003,Z2003⟩,⟨(R u122 Z3101 122),(R Z6646 u40 40),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z4398,Z7296,(R (R Z189 u72 72) u100 100)⟩,⟨Z1288,(R Z5482 u87 87),Z1288,Z1288⟩,⟨Z2318,Z6120,Z2318,Z2318⟩,⟨(R u63 Z3268 63),Z6782,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z499,Z4630,(R Z7615 u40 40),Z499⟩,⟨Z1430,Z5583,Z1430,Z1430⟩,⟨(R u113 Z2573 113),Z6255,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3525,Z6893,Z3525,Z3525⟩⟩,⟨⟨(R u14 Z691 14),(R Z4848 u72 72),(R Z7727 u110 110),(R u14 Z691 14)⟩,⟨(R u106 Z1756 106),(R Z5748 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6535,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3704,(R Z7032 u110 110),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4018 u72 72),(R (R Z7198 u82 82) u110 110),(R u65 Z25 65)⟩,⟨(R Z1044 u22 22),Z5046,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6007,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3162 127),(R Z6684 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z244,(R Z4426 u96 96),(R Z7393 u110 110),Z244⟩,⟨(R u122 Z1321 122),(R Z5505 u87 87),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6144 u40 40),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R Z6814 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),(R Z4710 u120 120),Z7646,(R u79 Z550 79)⟩,⟨Z1480,(R Z5621 u38 38),Z1480,Z1480⟩,⟨(R u113 Z2636 113),(R Z6332 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R (R Z6912 u82 82) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z742 79),(R Z4890 u72 72),(R Z7754 u108 108),(R u79 Z742 79)⟩,⟨(R u36 Z1826 36),(R (R Z5811 u38 38) u120 120),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2955 113),(R Z6556 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3763,Z7058,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4098,(R Z7236 u82 82),(R u1 Z42 1)⟩,⟨(R u86 Z1122 86),(R Z5427 u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u122 (R u106 Z2172 106) 122),Z6042,(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R u122 Z3216 122),Z6722,(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u79 Z344 79),Z4490,Z7450,(R u79 Z344 79)⟩,⟨Z1361,(R Z5529 u120 120),Z1361,Z1361⟩,⟨(R u49 Z2511 49),(R Z6186 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,Z6836,Z3399,Z3399⟩⟩,⟨⟨Z593,(R Z4745 u72 72),Z7676,Z593⟩,⟨Z1513,(R (R Z5660 u96 96) u120 120),Z1513,Z1513⟩,⟨(R u113 Z2733 113),(R Z6432 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,Z6976,Z3617,Z3617⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z4963 u87 87) u120 120),(R Z7789 u108 108),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1899,(R Z5854 u120 120),Z1899,Z1899⟩,⟨(R u122 Z3009 122),(R Z6584 u108 108),(R u122 Z3009 122),(R u122 Z3009 122)⟩,⟨Z3829,(R Z7103 u110 110),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4350 u87 87),(R (R Z7261 u82 82) u110 110),(R u1 Z104 1)⟩,⟨Z1257,(R (R Z5451 u87 87) u120 120),Z1257,Z1257⟩,⟨(R Z2238 u108 108),(R Z6082 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3251 127),(R Z6744 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4538 u96 96),(R Z7581 u40 40),(R u65 Z437 65)⟩,⟨Z1398,(R Z5558 u38 38),Z1398,Z1398⟩,⟨(R u113 Z2535 113),(R (R Z6214 u82 82) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z6859 u110 110),Z3488,Z3488⟩⟩,⟨⟨(R u15 (R u14 Z621 14) 15),(R (R Z4811 u72 72) u87 87),Z7699,(R u15 (R u14 Z621 14) 15)⟩,⟨(R Z1627 u24 24),(R (R (R Z5722 u38 38) u96 96) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2796,(R Z6476 u108 108),Z2796,Z2796⟩,⟨Z3661,(R Z6997 u110 110),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4982 u38 38),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1960,Z5915,Z1960,Z1960⟩,⟨(R u127 Z3056 127),(R Z6616 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3874,(R Z7123 u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3973 u72 72),(R Z7164 u108 108),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5024 u38 38),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2010,Z5991,Z2010,Z2010⟩,⟨(R Z3122 u108 108),(R Z6659 u110 110),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z4406,(R Z7338 u108 108),(R u1 Z206 1)⟩,⟨Z1293,(R Z5486 u87 87),Z1293,Z1293⟩,⟨(R Z2344 u110 110),Z6129,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3272 63),(R Z6786 u40 40),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z506 u78 78),Z4678,(R Z7627 u110 110),(R Z506 u78 78)⟩,⟨(R u84 Z1440 84),(R Z5587 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2598 49),Z6270,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R Z6897 u110 110),Z3542,Z3542⟩⟩,⟨⟨(R u14 Z697 14),(R (R Z4855 u72 72) u96 96),(R Z7736 u108 108),(R u14 Z697 14)⟩,⟨Z1791,(R Z5752 u96 96),Z1791,Z1791⟩,⟨(R u49 Z2926 49),Z6540,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3721,(R Z7041 u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4038 u72 72) u120 120),(R Z7218 u82 82),(R u65 Z29 65)⟩,⟨(R u86 Z1057 86),Z5050,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2105 u42 42),(R Z6014 u110 110),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3166 127),(R Z6694 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4438,Z7424,(R (R Z270 u22 22) u38 38)⟩,⟨(R u122 Z1333 122),Z5509,(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6152 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,Z6820,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),Z4718,Z7650,(R u79 Z557 79)⟩,⟨Z1495,Z5630,Z1495,Z1495⟩,⟨(R Z2669 u20 20),Z6407,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3585,Z6921,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z746 79),(R Z4897 u72 72),(R Z7760 u108 108),(R u79 Z746 79)⟩,⟨(R u36 Z1833 36),(R (R Z5815 u38 38) u120 120),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u122 (R u106 Z2994 106) 122),Z6562,(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩,⟨Z3769,Z7071,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4110 u120 120),(R (R Z7244 u82 82) u110 110),(R u65 Z62 65)⟩,⟨Z1145,(R (R Z5432 u87 87) u96 96),Z1145,Z1145⟩,⟨Z2191,Z6056,Z2191,Z2191⟩,⟨(R u63 Z3233 63),(R Z6727 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4500,(R Z7463 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,(R Z5534 u96 96),Z1371,Z1371⟩,⟨(R u49 Z2521 49),(R Z6195 u82 82),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3432,(R Z6841 u40 40),Z3432,Z3432⟩⟩,⟨⟨Z603,(R Z4749 u72 72),(R Z7682 u110 110),Z603⟩,⟨(R u86 Z1531 86),(R (R Z5677 u38 38) u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2744 113),Z6440,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,Z6980,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z763 15),Z4967,(R (R Z7808 u108 108) u110 110),(R u15 Z763 15)⟩,⟨Z1906,Z5858,Z1906,Z1906⟩,⟨Z3018,Z6590,Z3018,Z3018⟩,⟨Z3840,Z7108,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4362 u87 87),(R Z7269 u82 82),(R u65 Z118 65)⟩,⟨Z1262,(R (R Z5456 u87 87) u96 96),Z1262,Z1262⟩,⟨Z2248,(R Z6087 u110 110),Z2248,Z2248⟩,⟨(R u127 Z3255 127),(R Z6753 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4545 u96 96),Z7586,(R u65 Z447 65)⟩,⟨Z1406,Z5564,Z1406,Z1406⟩,⟨(R u113 Z2540 113),(R (R Z6219 u82 82) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R (R Z6874 u108 108) u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4815 u72 72) u96 96),Z7703,(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R Z5727 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2800 u120 120),Z6494,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3668,(R Z7004 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z4988 u120 120),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1969,Z5955,Z1969,Z1969⟩,⟨(R u127 Z3063 127),Z6624,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3879,Z7128,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3994 u72 72),Z7170,(R u1 Z14 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5028 u38 38),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2025,Z5996,Z2025,Z2025⟩,⟨(R u63 Z3128 63),(R (R Z6674 u108 108) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4413,(R Z7346 u40 40),(R u65 Z225 65)⟩,⟨Z1300,(R Z5497 u87 87),Z1300,Z1300⟩,⟨(R u14 Z2352 14),Z6134,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u127 Z3293 127),Z6806,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4690,(R Z7636 u40 40),(R u15 Z524 15)⟩,⟨Z1454,(R Z5600 u96 96),Z1454,Z1454⟩,⟨(R u113 Z2621 113),(R Z6278 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3557,(R Z6902 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4870 u38 38) u72 72),(R Z7743 u108 108),(R u15 Z730 15)⟩,⟨(R Z1812 u100 100),(R Z5802 u38 38),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2932 49),Z6546,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3739,(R Z7045 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4070,(R Z7225 u82 82),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5054 u120 120),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u106 Z2112 106),Z6020,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3186,Z6703,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z302 15),Z4454,Z7434,(R u15 Z302 15)⟩,⟨Z1344,Z5515,Z1344,Z1344⟩,⟨(R Z2479 u40 40),Z6159,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3375,(R Z6825 u110 110),Z3375,Z3375⟩⟩,⟨⟨Z581,Z4730,(R Z7662 u108 108),Z581⟩,⟨Z1500,Z5645,Z1500,Z1500⟩,⟨Z2700,Z6414,Z2700,Z2700⟩,⟨Z3594,(R Z6964 u40 40),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z750 79),(R Z4952 u87 87),Z7766,(R u79 Z750 79)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5825 u120 120),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u122 (R u106 Z3001 106) 122),Z6571,(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩,⟨Z3810,(R Z7078 u110 110),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4314 u87 87),(R Z7249 u82 82),(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),(R (R Z5440 u87 87) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2203,Z6066,Z2203,Z2203⟩,⟨(R u63 Z3238 63),Z6735,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4518 u38 38) u96 96),Z7567,(R u1 Z408 1)⟩,⟨Z1388,(R (R Z5539 u96 96) u120 120),Z1388,Z1388⟩,⟨(R u113 Z2527 113),(R Z6200 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,Z6845,Z3455,Z3455⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4801 u72 72) u87 87),(R Z7690 u40 40),(R Z613 u108 108)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5694,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2755,Z6454,Z2755,Z2755⟩,⟨Z3641,Z6986,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z767 15),Z4973,(R (R Z7824 u40 40) u108 108),(R u15 Z767 15)⟩,⟨Z1920,Z5864,Z1920,Z1920⟩,⟨(R u63 Z3031 63),Z6596,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3860,(R Z7113 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z139,Z4374,(R (R Z7278 u82 82) u108 108),Z139⟩,⟨Z1268,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1268,Z1268⟩,⟨Z2252,Z6095,Z2252,Z2252⟩,⟨(R u127 Z3259 127),(R (R Z6757 u40 40) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z455,(R Z4550 u96 96),(R Z7593 u110 110),Z455⟩,⟨(R Z1415 u20 20),Z5575,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u49 Z2545 49),(R Z6224 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3501,(R Z6879 u110 110),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z659 79),(R Z4822 u72 72),Z7709,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),(R Z6506 u40 40),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3683,(R Z7016 u40 40),Z3683,Z3683⟩⟩,⟨⟨(R Z889 u22 22),(R Z4993 u38 38),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1974 u110 110),Z5960,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3091,(R (R Z6635 u40 40) u108 108),Z3091,Z3091⟩,⟨Z3883,(R Z7133 u110 110),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4006 u72 72) u96 96),(R (R Z7183 u82 82) u108 108),(R u65 Z21 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z5042,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2058,(R Z6002 u40 40),Z2058,Z2058⟩,⟨(R u127 Z3151 127),(R Z6679 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4417,(R Z7357 u108 108),(R u65 Z233 65)⟩,⟨Z1315,(R Z5501 u87 87),Z1315,Z1315⟩,⟨Z2401,Z6139,Z2401,Z2401⟩,⟨Z3318,Z6810,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z539 79),(R Z4698 u120 120),Z7640,(R u79 Z539 79)⟩,⟨Z1470,(R Z5606 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2632 113),Z6311,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3563,(R Z6908 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4875 u38 38) u72 72),(R (R Z7749 u40 40) u108 108),(R u15 Z735 15)⟩,⟨Z1817,(R Z5807 u38 38),Z1817,Z1817⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6551 u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3759,(R (R Z7049 u82 82) u110 110),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4079 u96 96),(R (R Z7231 u40 40) u82 82),(R u1 Z38 1)⟩,⟨(R u86 Z1112 86),(R Z5419 u87 87),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2119 106),Z6031,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3201,Z6718,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z314 15),(R Z4470 u96 96),Z7444,(R u15 Z314 15)⟩,⟨Z1351,Z5520,Z1351,Z1351⟩,⟨(R (R Z2503 u108 108) u110 110),Z6164,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3393,Z6830,Z3393,Z3393⟩⟩,⟨⟨Z588,(R Z4739 u72 72),(R (R Z7668 u40 40) u108 108),Z588⟩,⟨(R u14 Z1506 14),Z5652,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u49 Z2719 49),(R Z6424 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z6972,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z754 79),(R Z4958 u87 87),(R Z7779 u40 40),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),(R Z5829 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u122 (R u106 Z3005 106) 122),(R Z6576 u40 40),(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩,⟨Z3823,Z7098,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4328 u87 87) u96 96),(R Z7255 u82 82),(R u1 Z91 1)⟩,⟨Z1242,(R (R Z5445 u38 38) u87 87),Z1242,Z1242⟩,⟨Z2229,Z6071,Z2229,Z2229⟩,⟨(R u63 Z3247 63),Z6739,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4530 u96 96),Z7575,(R u1 Z420 1)⟩,⟨Z1393,(R Z5554 u38 38),Z1393,Z1393⟩,⟨(R u113 Z2531 113),(R (R Z6207 u40 40) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,(R Z6852 u110 110),Z3462,Z3462⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4807 u72 72) u87 87),Z7694,(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5707,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6464,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3651,Z6990,Z3651,Z3651⟩⟩,⟨⟨Z811,Z4977,(R (R Z7844 u108 108) u110 110),Z811⟩,⟨Z1953,(R Z5869 u120 120),Z1953,Z1953⟩,⟨(R u127 Z3045 127),(R Z6610 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3864,Z7118,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4380 u96 96),(R (R Z7285 u82 82) u108 108),(R u36 Z159 36)⟩,⟨Z1283,(R (R Z5477 u38 38) u87 87),Z1283,Z1283⟩,⟨(R u36 Z2262 36),Z6106,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3264,(R Z6762 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z483 u42 42),(R Z4606 u38 38),(R Z7607 u108 108),(R Z483 u42 42)⟩,⟨(R u84 Z1422 84),Z5579,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2568 113),Z6248,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3519,Z6889,Z3519,Z3519⟩⟩,⟨⟨(R u14 Z682 14),(R (R Z4827 u72 72) u96 96),(R Z7715 u40 40),(R u14 Z682 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5743 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2860,(R Z6519 u110 110),Z2860,Z2860⟩,⟨Z3697,(R (R Z7027 u108 108) u110 110),Z3697,Z3697⟩⟩,⟨⟨Z936,(R Z5004 u96 96),Z936,Z936⟩,⟨Z1989,Z5966,Z1989,Z1989⟩,⟨(R Z3095 u58 58),(R (R Z6640 u40 40) u110 110),(R Z3095 u58 58),(R Z3095 u58 58)⟩,⟨(R Z3895 u72 72),(R Z7141 u110 110),(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3943,(R (R Z7154 u40 40) u110 110),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R Z5010 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2004,Z5983,Z2004,Z2004⟩,⟨(R u122 Z3108 122),(R Z6647 u40 40),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z194,Z4400,Z7321,Z194⟩,⟨Z1289,(R Z5483 u87 87),Z1289,Z1289⟩,⟨Z2319,Z6126,Z2319,Z2319⟩,⟨(R u63 Z3269 63),Z6783,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4638 u120 120),(R (R Z7623 u108 108) u110 110),(R u106 Z500 106)⟩,⟨(R u84 Z1434 84),(R Z5584 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6256,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3536,(R Z6894 u40 40),Z3536,Z3536⟩⟩,⟨⟨(R u14 Z692 14),(R (R (R Z4850 u38 38) u72 72) u96 96),(R Z7728 u110 110),(R u14 Z692 14)⟩,⟨(R Z1761 u100 100),(R Z5749 u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6536,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3706,Z7034,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4026 u72 72),(R Z7199 u82 82),(R u65 Z26 65)⟩,⟨(R Z1045 u22 22),Z5047,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),Z6008,(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3163 127),(R Z6690 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z247,(R Z4428 u96 96),Z7412,Z247⟩,⟨(R u122 Z1324 122),(R (R Z5506 u87 87) u120 120),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6148,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,Z6815,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),(R Z4712 u120 120),(R Z7647 u108 108),(R u79 Z551 79)⟩,⟨Z1490,(R (R Z5622 u38 38) u120 120),Z1490,Z1490⟩,⟨Z2645,Z6338,Z2645,Z2645⟩,⟨Z3578,(R (R Z6913 u82 82) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4891 u72 72) u120 120),(R Z7755 u110 110),(R u79 Z743 79)⟩,⟨(R u36 Z1827 36),(R Z5812 u38 38),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2956 113),Z6558,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3764,Z7060,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,(R Z7238 u82 82),(R u1 Z43 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5428 u87 87) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u122 (R u106 Z2182 106) 122),Z6043,(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨(R u122 Z3221 122),Z6723,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4492,Z7453,(R (R Z349 u72 72) u87 87)⟩,⟨Z1364,Z5530,Z1364,Z1364⟩,⟨(R u49 Z2514 49),(R Z6190 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,Z6837,Z3412,Z3412⟩⟩,⟨⟨Z594,(R Z4746 u72 72),(R (R Z7678 u108 108) u110 110),Z594⟩,⟨(R u14 Z1516 14),(R Z5661 u96 96),(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u113 Z2738 113),(R Z6434 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R Z6977 u108 108),Z3618,Z3618⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R Z4964 u87 87),(R Z7791 u110 110),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1900,Z5855,Z1900,Z1900⟩,⟨(R u122 (R u106 Z3010 106) 122),(R Z6586 u110 110),(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩,⟨Z3830,Z7104,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4354 u87 87),(R Z7262 u82 82),(R u65 Z115 65)⟩,⟨Z1259,(R Z5452 u87 87),Z1259,Z1259⟩,⟨(R Z2240 u108 108),(R Z6083 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3252 127),Z6745,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4540 u96 96),(R Z7583 u108 108),(R u65 Z440 65)⟩,⟨Z1400,Z5560,Z1400,Z1400⟩,⟨(R u113 Z2536 113),(R (R Z6215 u82 82) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R (R Z6864 u40 40) u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u15 (R u14 Z622 14) 15),(R (R Z4812 u72 72) u87 87),(R Z7700 u108 108),(R u15 (R u14 Z622 14) 15)⟩,⟨(R Z1628 u24 24),(R (R Z5723 u38 38) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u86 Z2797 86),(R Z6477 u110 110),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3663,Z6998,Z3663,Z3663⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4983,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1962,(R Z5927 u40 40),Z1962,Z1962⟩,⟨(R u127 Z3057 127),Z6618,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3875,(R Z7124 u110 110),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3974 u72 72),(R Z7165 u108 108),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5025 u38 38),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2015,Z5992,Z2015,Z2015⟩,⟨Z3124,(R Z6660 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z211 1),Z4408,(R Z7339 u110 110),(R u1 Z211 1)⟩,⟨Z1294,(R Z5487 u87 87),Z1294,Z1294⟩,⟨(R Z2345 u110 110),Z6130,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3273 63),(R Z6788 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z512,Z4680,Z7630,Z512⟩,⟨(R Z1443 u96 96),Z5596,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2608 49),(R Z6274 u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3543,Z6898,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z7737 u110 110),(R u15 Z726 15)⟩,⟨Z1808,(R Z5790 u38 38),Z1808,Z1808⟩,⟨(R u49 Z2927 49),(R Z6541 u40 40),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3732,(R Z7042 u82 82),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4042 u72 72),(R (R Z7220 u40 40) u82 82),(R u65 Z30 65)⟩,⟨(R u86 Z1058 86),(R Z5051 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2107 u42 42),(R Z6015 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3175,(R Z6695 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u86 Z283 86),Z4446,Z7426,(R u86 Z283 86)⟩,⟨(R Z1335 u82 82),(R Z5510 u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2454,(R Z6155 u110 110),Z2454,Z2454⟩,⟨Z3352,Z6821,Z3352,Z3352⟩⟩,⟨⟨Z565,Z4720,(R Z7653 u40 40),Z565⟩,⟨Z1496,Z5639,Z1496,Z1496⟩,⟨(R u84 Z2682 84),Z6410,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3589,Z6930,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z747 79),(R Z4899 u72 72),(R Z7761 u108 108),(R u79 Z747 79)⟩,⟨(R u36 Z1834 36),(R Z5816 u38 38),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u122 Z2995 122),Z6563,(R u122 Z2995 122),(R u122 Z2995 122)⟩,⟨Z3773,Z7072,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R Z7245 u82 82),(R u65 Z63 65)⟩,⟨(R Z1150 u24 24),(R (R Z5434 u38 38) u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2192,Z6059,Z2192,Z2192⟩,⟨(R u63 Z3234 63),Z6728,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4502 u120 120),(R (R Z7469 u40 40) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1376,(R Z5536 u96 96),Z1376,Z1376⟩,⟨(R u49 Z2524 49),(R Z6196 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z6842,Z3434,Z3434⟩⟩,⟨⟨Z605,(R Z4750 u72 72),(R Z7683 u110 110),Z605⟩,⟨Z1533,(R Z5678 u38 38),Z1533,Z1533⟩,⟨(R u113 Z2745 113),Z6442,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,Z6982,Z3635,Z3635⟩⟩,⟨⟨(R u15 Z764 15),(R Z4968 u96 96),(R Z7809 u108 108),(R u15 Z764 15)⟩,⟨Z1912,Z5859,Z1912,Z1912⟩,⟨(R u63 Z3024 63),Z6591,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3854,Z7109,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4366 u87 87),(R (R (R Z7273 u40 40) u82 82) u108 108),(R u65 Z127 65)⟩,⟨Z1264,(R (R Z5458 u87 87) u96 96),Z1264,Z1264⟩,⟨Z2249,Z6090,Z2249,Z2249⟩,⟨(R u127 Z3256 127),(R Z6754 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4546 u96 96),Z7588,(R u65 Z449 65)⟩,⟨Z1407,Z5565,Z1407,Z1407⟩,⟨Z2541,(R (R Z6220 u82 82) u110 110),Z2541,Z2541⟩,⟨Z3496,(R Z6875 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4817 u38 38) u72 72),(R Z7705 u40 40),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5730 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2806,Z6495,Z2806,Z2806⟩,⟨Z3670,Z7006,Z3670,Z3670⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z4989,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1971 u110 110),Z5956,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3068,(R Z6630 u40 40),Z3068,Z3068⟩,⟨Z3880,Z7129,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3995 u72 72),(R Z7175 u82 82),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5030,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2027,Z5998,Z2027,Z2027⟩,⟨(R u63 Z3137 63),(R (R Z6675 u108 108) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4414,(R Z7349 u110 110),(R u65 Z226 65)⟩,⟨Z1302,(R Z5498 u87 87),Z1302,Z1302⟩,⟨(R u14 Z2358 14),Z6135,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R u127 Z3296 127),Z6807,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4692,Z7637,(R u15 Z529 15)⟩,⟨Z1455,(R Z5603 u96 96),Z1455,Z1455⟩,⟨(R u113 Z2622 113),Z6282,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3559,(R Z6905 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4871 u38 38) u72 72),(R Z7744 u110 110),(R u15 Z731 15)⟩,⟨(R Z1813 u100 100),(R Z5803 u38 38),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2935 u58 58),Z6547,(R Z2935 u58 58),(R Z2935 u58 58)⟩,⟨Z3747,(R (R Z7046 u40 40) u82 82),Z3747,Z3747⟩⟩⟩,⟨⟨⟨Z35,Z4074,(R Z7227 u82 82),Z35⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5055 u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2113 106),Z6022,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3197,Z6704,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z305 15),Z4456,(R Z7437 u40 40),(R u15 Z305 15)⟩,⟨Z1345,Z5517,Z1345,Z1345⟩,⟨Z2500,Z6160,Z2500,Z2500⟩,⟨Z3378,Z6826,Z3378,Z3378⟩⟩,⟨⟨Z585,(R (R Z4736 u72 72) u87 87),(R Z7663 u110 110),Z585⟩,⟨Z1501,Z5648,Z1501,Z1501⟩,⟨(R u49 Z2706 49),Z6416,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z6966 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z751 79),(R Z4953 u87 87),(R Z7771 u108 108),(R u79 Z751 79)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R u122 Z3002 122),Z6572,(R u122 Z3002 122),(R u122 Z3002 122)⟩,⟨Z3813,Z7079,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4318 u87 87),(R (R Z7250 u40 40) u82 82),(R u65 Z70 65)⟩,⟨Z1235,(R Z5441 u87 87),Z1235,Z1235⟩,⟨Z2204,Z6067,Z2204,Z2204⟩,⟨(R u63 Z3239 63),Z6736,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4520 u38 38) u96 96),Z7568,(R u1 Z411 1)⟩,⟨Z1389,(R Z5540 u96 96),Z1389,Z1389⟩,⟨(R u113 Z2528 113),(R Z6202 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,Z6846,Z3456,Z3456⟩⟩,⟨⟨(R Z614 u108 108),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7691,(R Z614 u108 108)⟩,⟨Z1553,(R Z5699 u120 120),Z1553,Z1553⟩,⟨Z2764,Z6455,Z2764,Z2764⟩,⟨Z3642,(R Z6987 u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z768 15),Z4974,(R (R Z7825 u40 40) u108 108),(R u15 Z768 15)⟩,⟨Z1922,Z5865,Z1922,Z1922⟩,⟨(R u63 Z3036 63),(R Z6602 u40 40),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3861,(R Z7114 u110 110),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,Z4375,(R (R Z7279 u82 82) u110 110),Z141⟩,⟨Z1273,(R (R Z5462 u87 87) u96 96),Z1273,Z1273⟩,⟨(R u36 Z2259 36),(R Z6102 u82 82),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3260 127),(R (R Z6759 u82 82) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z459,(R Z4552 u96 96),Z7594,Z459⟩,⟨(R Z1416 u20 20),Z5576,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2547 49),(R Z6226 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,Z6881,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4823 u72 72) u120 120),(R Z7712 u40 40),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5740 u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2846 127),(R Z6507 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3684,(R (R Z7017 u40 40) u108 108),Z3684,Z3684⟩⟩,⟨⟨Z917,Z5000,Z917,Z917⟩,⟨(R Z1975 u110 110),(R Z5962 u82 82),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3092 u58 58),(R (R Z6636 u40 40) u108 108),(R Z3092 u58 58),(R Z3092 u58 58)⟩,⟨Z3884,Z7134,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4008 u72 72) u96 96),(R Z7191 u82 82),(R u65 Z22 65)⟩,⟨Z1023,Z5043,Z1023,Z1023⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z6003 u40 40),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u127 Z3152 127),(R Z6680 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4418,Z7359,(R u65 Z237 65)⟩,⟨Z1317,(R Z5502 u87 87),Z1317,Z1317⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6140,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,(R Z6811 u40 40),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z543 79),Z4702,Z7643,(R u79 Z543 79)⟩,⟨Z1471,(R Z5607 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2633 113),Z6312,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,(R Z6909 u82 82),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z737 15),(R Z4877 u72 72),(R (R Z7750 u40 40) u110 110),(R u15 Z737 15)⟩,⟨(R u36 Z1820 36),(R (R Z5808 u38 38) u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6552 u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3760,(R Z7050 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4080 u96 96),(R (R Z7233 u82 82) u108 108),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5420 u87 87) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2135,(R Z6034 u82 82),Z2135,Z2135⟩,⟨(R u122 Z3208 122),Z6719,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4472 u96 96),(R Z7446 u40 40),(R u15 Z317 15)⟩,⟨Z1355,(R Z5521 u96 96),Z1355,Z1355⟩,⟨(R Z2505 u108 108),(R Z6170 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3394,(R Z6832 u40 40),Z3394,Z3394⟩⟩,⟨⟨Z589,(R (R Z4740 u72 72) u96 96),(R (R Z7669 u40 40) u110 110),Z589⟩,⟨Z1507,(R (R Z5654 u38 38) u96 96),Z1507,Z1507⟩,⟨(R u113 Z2727 113),Z6426,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z6973,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z755 79),(R Z4960 u87 87),(R Z7782 u108 108),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),Z5830,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u122 Z3006 122),Z6579,(R u122 Z3006 122),(R u122 Z3006 122)⟩,⟨Z3826,Z7099,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4334 u38 38) u87 87),(R Z7257 u82 82),(R u1 Z92 1)⟩,⟨Z1247,(R Z5446 u87 87),Z1247,Z1247⟩,⟨Z2235,(R Z6075 u40 40),Z2235,Z2235⟩,⟨(R u127 Z3248 127),Z6740,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4532 u96 96),Z7576,(R u1 Z423 1)⟩,⟨Z1394,(R Z5555 u38 38),Z1394,Z1394⟩,⟨(R u113 Z2532 113),(R (R Z6208 u40 40) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,Z6853,Z3464,Z3464⟩⟩,⟨⟨Z618,(R (R Z4808 u72 72) u87 87),Z7695,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5719 u38 38) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2787,(R Z6466 u40 40),Z2787,Z2787⟩,⟨Z3656,Z6992,Z3656,Z3656⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4978,(R Z7846 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1954,(R Z5870 u120 120),Z1954,Z1954⟩,⟨(R u127 Z3049 127),(R Z6612 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3866,Z7119,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4386 u38 38),(R (R Z7287 u82 82) u110 110),(R Z162 u20 20)⟩,⟨Z1285,(R (R (R Z5478 u38 38) u87 87) u120 120),Z1285,Z1285⟩,⟨(R Z2265 u42 42),Z6108,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u63 Z3265 63),Z6769,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z488,(R (R Z4610 u38 38) u120 120),Z7609,Z488⟩,⟨Z1423,Z5580,Z1423,Z1423⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6250,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3521,Z6890,Z3521,Z3521⟩⟩,⟨⟨(R u14 Z688 14),(R Z4836 u72 72),(R (R Z7723 u108 108) u110 110),(R u14 Z688 14)⟩,⟨Z1712,(R Z5745 u96 96),Z1712,Z1712⟩,⟨Z2870,Z6522,Z2870,Z2870⟩,⟨Z3699,(R Z7028 u108 108),Z3699,Z3699⟩⟩,⟨⟨(R Z938 u20 20),(R Z5006 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1990,Z5968,Z1990,Z1990⟩,⟨Z3096,(R Z6642 u40 40),Z3096,Z3096⟩,⟨(R Z3915 u87 87),Z7142,(R Z3915 u87 87),(R Z3915 u87 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3963 u120 120),(R Z7155 u40 40),(R u1 Z5 1)⟩,⟨(R Z969 u87 87),(R Z5011 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2006,Z5984,Z2006,Z2006⟩,⟨(R u122 Z3110 122),(R Z6654 u108 108),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u1 Z200 1),Z4402,Z7332,(R u1 Z200 1)⟩,⟨Z1290,(R Z5484 u87 87),Z1290,Z1290⟩,⟨(R Z2342 u110 110),Z6127,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3270 63),Z6784,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4646,(R Z7624 u108 108),(R u106 Z501 106)⟩,⟨(R u84 Z1435 84),(R Z5585 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2594,Z6258,Z2594,Z2594⟩,⟨Z3538,Z6895,Z3538,Z3538⟩⟩,⟨⟨(R u14 Z694 14),(R (R Z4853 u72 72) u96 96),Z7730,(R u14 Z694 14)⟩,⟨Z1765,(R (R Z5750 u96 96) u120 120),Z1765,Z1765⟩,⟨(R (R Z2885 u24 24) u40 40),Z6538,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3716,(R Z7038 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4030 u72 72),(R Z7215 u82 82),(R u65 Z27 65)⟩,⟨(R Z1046 u22 22),(R Z5048 u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,(R Z6011 u108 108),Z2083,Z2083⟩,⟨(R u127 Z3164 127),(R Z6691 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u14 Z249 14),(R Z4434 u38 38),Z7420,(R u14 Z249 14)⟩,⟨(R u122 Z1327 122),(R (R Z5507 u87 87) u120 120),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6150 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,Z6818,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z555 79),Z4714,(R Z7648 u110 110),(R u79 Z555 79)⟩,⟨Z1491,(R Z5623 u38 38),Z1491,Z1491⟩,⟨Z2647,Z6404,Z2647,Z2647⟩,⟨Z3579,(R Z6914 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z744 79),(R Z4892 u72 72),Z7756,(R u79 Z744 79)⟩,⟨(R u36 Z1828 36),(R Z5813 u38 38),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2958 113),Z6559,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3765,(R Z7064 u110 110),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4106,(R (R Z7241 u40 40) u82 82),(R u1 Z44 1)⟩,⟨Z1141,(R Z5429 u87 87),Z1141,Z1141⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6050,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R Z3227 u110 110),(R Z6724 u40 40),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R Z375 u40 40),Z4494,(R Z7456 u108 108),(R Z375 u40 40)⟩,⟨Z1366,Z5531,Z1366,Z1366⟩,⟨(R u49 Z2515 49),(R Z6191 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,Z6839,Z3417,Z3417⟩⟩,⟨⟨Z599,(R Z4747 u72 72),(R Z7679 u108 108),Z599⟩,⟨(R u14 Z1519 14),(R Z5662 u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u113 Z2739 113),(R Z6436 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R Z6978 u110 110),Z3619,Z3619⟩⟩,⟨⟨(R u15 (R u14 Z761 14) 15),(R Z4965 u87 87),Z7794,(R u15 (R u14 Z761 14) 15)⟩,⟨Z1901,Z5856,Z1901,Z1901⟩,⟨(R u122 (R u106 Z3011 106) 122),(R Z6587 u110 110),(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩,⟨Z3831,Z7105,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4356 u87 87),(R Z7263 u82 82),(R u65 Z116 65)⟩,⟨Z1260,(R Z5453 u87 87),Z1260,Z1260⟩,⟨Z2241,(R Z6084 u108 108),Z2241,Z2241⟩,⟨(R u127 Z3253 127),Z6746,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4542 u96 96) u120 120),(R Z7584 u110 110),(R u65 Z441 65)⟩,⟨Z1401,Z5562,Z1401,Z1401⟩,⟨(R u113 Z2537 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R (R Z6865 u40 40) u110 110),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z630 15),(R Z4813 u72 72),(R Z7701 u110 110),(R u15 Z630 15)⟩,⟨Z1629,(R (R Z5724 u38 38) u96 96),Z1629,Z1629⟩,⟨(R u86 Z2798 86),Z6482,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3665,Z6999,Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4986,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1963,(R Z5935 u108 108),Z1963,Z1963⟩,⟨(R u127 Z3061 127),Z6619,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3877,Z7125,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3975 u72 72),(R Z7167 u110 110),(R u1 Z11 1)⟩,⟨(R u84 Z1004 84),(R (R Z5026 u38 38) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2016,Z5994,Z2016,Z2016⟩,⟨(R u63 Z3125 63),Z6664,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4410 u120 120),Z7343,(R u1 Z213 1)⟩,⟨Z1296,(R Z5495 u87 87),Z1296,Z1296⟩,⟨Z2347,Z6131,Z2347,Z2347⟩,⟨(R u63 Z3274 63),(R Z6789 u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4682 u120 120),Z7633,(R u15 Z518 15)⟩,⟨Z1447,Z5597,Z1447,Z1447⟩,⟨(R u49 Z2609 49),(R Z6275 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3553,Z6899,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4857 u72 72) u96 96),Z7738,(R u15 Z727 15)⟩,⟨Z1809,(R Z5791 u38 38),Z1809,Z1809⟩,⟨(R u49 Z2929 49),(R Z6543 u40 40),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3733,(R Z7043 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4046 u72 72),(R (R Z7222 u82 82) u108 108),(R u65 Z31 65)⟩,⟨(R u86 Z1059 86),Z5052,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2108 u42 42),Z6018,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3177,(R Z6696 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u86 Z292 86),Z4448,(R Z7429 u108 108),(R u86 Z292 86)⟩,⟨Z1341,(R Z5512 u38 38),Z1341,Z1341⟩,⟨Z2477,(R Z6156 u110 110),Z2477,Z2477⟩,⟨Z3357,(R Z6822 u40 40),Z3357,Z3357⟩⟩,⟨⟨Z579,(R Z4722 u120 120),(R Z7655 u108 108),Z579⟩,⟨Z1497,(R Z5640 u120 120),Z1497,Z1497⟩,⟨(R u84 Z2688 84),Z6411,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3591,Z6938,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z748 79),(R Z4900 u72 72),(R Z7763 u110 110),(R u79 Z748 79)⟩,⟨(R u36 Z1838 36),Z5823,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u122 (R u106 Z2997 106) 122),Z6564,(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩,⟨Z3774,Z7074,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R Z7246 u82 82),(R u65 Z65 65)⟩,⟨(R Z1151 u24 24),(R Z5437 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2193,Z6062,Z2193,Z2193⟩,⟨(R u63 Z3235 63),Z6729,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4506,(R Z7471 u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R Z5537 u96 96),Z1381,Z1381⟩,⟨(R u113 Z2525 113),(R Z6198 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R Z6843 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z608,(R (R Z4799 u72 72) u87 87),Z7685,Z608⟩,⟨(R u86 Z1535 86),(R Z5679 u38 38),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2750,Z6444,Z2750,Z2750⟩,⟨Z3637,Z6983,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z765 15),(R Z4970 u38 38),(R (R Z7818 u40 40) u108 108),(R u15 Z765 15)⟩,⟨Z1918,(R Z5860 u120 120),Z1918,Z1918⟩,⟨(R u63 Z3025 63),Z6592,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3856,Z7110,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4370,(R (R (R Z7274 u40 40) u82 82) u110 110),(R u65 Z129 65)⟩,⟨Z1265,(R (R Z5459 u87 87) u96 96),Z1265,Z1265⟩,⟨(R u36 Z2250 36),Z6092,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3257 127),(R Z6755 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4547 u96 96),(R Z7590 u40 40),(R u65 Z450 65)⟩,⟨Z1410,Z5573,Z1410,Z1410⟩,⟨(R u49 Z2542 49),(R Z6222 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z6876 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z657 79),(R Z4818 u72 72),(R Z7707 u108 108),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5731 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2814 63),Z6496,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,Z7007,Z3680,Z3680⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z4990,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1972 u110 110),Z5958,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3071,(R Z6631 u40 40),Z3071,Z3071⟩,⟨Z3881,(R Z7130 u40 40),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3998 u72 72),(R Z7177 u82 82),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5031,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2028,Z5999,Z2028,Z2028⟩,⟨(R u63 Z3139 63),(R (R Z6676 u108 108) u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4415,Z7351,(R u65 Z227 65)⟩,⟨Z1305,(R Z5499 u87 87),Z1305,Z1305⟩,⟨(R u14 Z2364 14),Z6136,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6808,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u15 Z530 15),Z4694,(R Z7638 u108 108),(R u15 Z530 15)⟩,⟨Z1464,(R Z5604 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2623 113),Z6286,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3560,(R Z6906 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4873 u38 38) u72 72) u120 120),Z7745,(R u15 Z732 15)⟩,⟨(R Z1814 u100 100),(R (R Z5804 u38 38) u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6548,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3756,(R Z7047 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4077 u96 96),(R Z7228 u82 82),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5056,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2115 106),Z6023,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3199 u58 58),Z6713,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4458 u120 120),Z7441,(R u15 Z308 15)⟩,⟨Z1349,(R Z5518 u120 120),Z1349,Z1349⟩,⟨(R (R Z2501 u108 108) u110 110),Z6162,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3380,Z6827,Z3380,Z3380⟩⟩,⟨⟨Z586,(R Z4737 u72 72),Z7664,Z586⟩,⟨(R u14 Z1503 14),Z5649,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u49 Z2707 49),Z6418,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,Z6968,Z3596,Z3596⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4955 u87 87) u96 96),(R (R Z7777 u40 40) u108 108),(R u79 Z752 79)⟩,⟨Z1886,Z5827,Z1886,Z1886⟩,⟨(R u122 (R u106 Z3003 106) 122),(R Z6574 u40 40),(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩,⟨Z3816,Z7096,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4322 u87 87),(R (R Z7252 u82 82) u108 108),(R Z87 u82 82)⟩,⟨Z1236,(R Z5442 u87 87),Z1236,Z1236⟩,⟨Z2205,Z6068,Z2205,Z2205⟩,⟨(R u63 Z3241 63),Z6737,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4522 u96 96),(R Z7571 u40 40),(R u1 Z414 1)⟩,⟨Z1390,(R Z5541 u96 96),Z1390,Z1390⟩,⟨(R u113 Z2529 113),(R Z6204 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z6849 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4804 u38 38) u72 72) u87 87),(R Z7692 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5704,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2775 u22 22),Z6456,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3644,(R Z6988 u110 110),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z791 79),Z4975,(R (R Z7827 u40 40) u110 110),(R u79 Z791 79)⟩,⟨Z1923,(R Z5867 u120 120),Z1923,Z1923⟩,⟨(R u63 Z3037 63),(R Z6603 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3862,Z7115,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4378 u96 96),(R (R (R Z7283 u82 82) u108 108) u110 110),(R u36 Z148 36)⟩,⟨Z1280,(R (R Z5463 u87 87) u96 96),Z1280,Z1280⟩,⟨(R u36 Z2260 36),(R Z6103 u82 82),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3261 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4598 u38 38),(R Z7600 u108 108),(R u14 Z465 14)⟩,⟨(R Z1418 u20 20),Z5577,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2548 49),Z6242,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,(R Z6884 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u14 Z676 14),(R Z4824 u72 72),(R (R Z7713 u40 40) u108 108),(R u14 Z676 14)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5741 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2849 127),Z6512,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R (R Z7018 u40 40) u110 110),Z3686,Z3686⟩⟩,⟨⟨Z934,Z5001,Z934,Z934⟩,⟨(R Z1976 u110 110),(R Z5963 u82 82),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3093 u58 58),(R (R Z6638 u40 40) u110 110),(R Z3093 u58 58),(R Z3093 u58 58)⟩,⟨Z3885,Z7135,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4014 u38 38) u72 72),(R Z7192 u82 82),(R u65 Z23 65)⟩,⟨Z1037,(R Z5044 u120 120),Z1037,Z1037⟩,⟨(R (R (R Z2079 u72 72) u100 100) u120 120),(R Z6004 u40 40),(R (R (R Z2079 u72 72) u100 100) u120 120),(R (R (R Z2079 u72 72) u100 100) u120 120)⟩,⟨(R u127 Z3153 127),(R Z6682 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4419,(R Z7365 u108 108),(R u65 Z238 65)⟩,⟨(R u122 Z1318 122),(R (R Z5503 u87 87) u120 120),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6142 u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3321,Z6812,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z544 79),Z4706,Z7644,(R u79 Z544 79)⟩,⟨Z1478,(R Z5619 u38 38),Z1478,Z1478⟩,⟨(R u113 Z2634 113),(R Z6323 u40 40),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R (R Z6910 u40 40) u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z739 15),(R Z4878 u72 72),(R Z7751 u40 40),(R u15 Z739 15)⟩,⟨(R u36 Z1821 36),(R Z5809 u38 38),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2952 113),(R Z6554 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3761,(R Z7051 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4086 u38 38),(R (R Z7234 u82 82) u110 110),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5422 u38 38) u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z6035 u82 82),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨(R u122 Z3210 122),Z6720,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4478 u38 38),(R Z7448 u108 108),(R u15 Z320 15)⟩,⟨Z1356,(R Z5523 u38 38),Z1356,Z1356⟩,⟨(R u49 Z2509 49),(R Z6174 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R Z6834 u108 108),Z3395,Z3395⟩⟩,⟨⟨Z590,(R (R Z4742 u38 38) u72 72),(R Z7670 u40 40),Z590⟩,⟨(R u14 Z1510 14),(R Z5658 u96 96),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u113 Z2731 113),Z6428,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,Z6974,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z757 79),(R Z4961 u87 87),(R (R Z7787 u108 108) u110 110),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z5833,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u122 (R u106 Z3007 106) 122),Z6580,(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩,⟨Z3827,(R Z7100 u40 40),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4338 u87 87),(R (R Z7258 u40 40) u82 82),(R u1 Z100 1)⟩,⟨Z1248,(R Z5449 u87 87),Z1248,Z1248⟩,⟨(R Z2236 u108 108),Z6078,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3249 127),(R Z6741 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4534 u96 96),Z7578,(R u1 Z426 1)⟩,⟨Z1395,(R (R Z5556 u38 38) u120 120),Z1395,Z1395⟩,⟨(R u113 Z2533 113),(R Z6210 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,Z6854,Z3465,Z3465⟩⟩,⟨⟨(R u15 (R u14 Z619 14) 15),(R (R Z4809 u72 72) u87 87),Z7697,(R u15 (R u14 Z619 14) 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5720 u38 38) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u86 Z2788 86),Z6472,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3658,(R Z6994 u40 40),Z3658,Z3658⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4979,(R Z7849 u110 110),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1956,Z5871,Z1956,Z1956⟩,⟨(R u127 Z3050 127),(R Z6614 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3868,Z7120,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4390,(R (R Z7288 u82 82) u110 110),(R u84 Z175 84)⟩,⟨Z1286,(R (R Z5479 u38 38) u87 87),Z1286,Z1286⟩,⟨Z2295,Z6112,Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R Z6774 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4614 u38 38),(R (R Z7613 u40 40) u108 108),(R u106 Z489 106)⟩,⟨(R u84 Z1428 84),(R Z5581 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2570 113),Z6251,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3522,Z6891,Z3522,Z3522⟩⟩,⟨⟨(R u14 Z689 14),(R Z4837 u72 72),(R Z7724 u108 108),(R u14 Z689 14)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5746 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2880 u40 40),Z6524,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3701,(R Z7029 u108 108),Z3701,Z3701⟩⟩,⟨⟨(R Z940 u20 20),(R Z5007 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2001 u40 40),Z5971,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3097 u58 58),(R Z6643 u40 40),(R Z3097 u58 58),(R Z3097 u58 58)⟩,⟨Z3923,(R Z7147 u108 108),Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3971,(R (R Z7163 u108 108) u110 110),(R u1 Z6 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5023 u38 38),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2009,Z5990,Z2009,Z2009⟩,⟨(R u122 Z3112 122),(R Z6656 u108 108),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u1 Z201 1),Z4404,Z7333,(R u1 Z201 1)⟩,⟨Z1291,(R (R Z5485 u87 87) u120 120),Z1291,Z1291⟩,⟨(R Z2343 u110 110),Z6128,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3271 63),Z6785,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4676,(R Z7625 u108 108),(R u106 Z505 106)⟩,⟨Z1436,Z5586,Z1436,Z1436⟩,⟨(R u49 Z2597 49),Z6260,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,(R Z6896 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u14 Z695 14),(R (R Z4854 u72 72) u96 96),(R Z7734 u40 40),(R u14 Z695 14)⟩,⟨(R u36 Z1770 36),(R (R Z5751 u96 96) u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2912,Z6539,Z2912,Z2912⟩,⟨Z3719,(R Z7040 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4034 u72 72),(R Z7216 u82 82),(R u65 Z28 65)⟩,⟨(R Z1048 u22 22),Z5049,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2104 u42 42),(R Z6012 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3165 127),(R Z6692 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4436 u38 38),Z7423,(R u14 Z258 14)⟩,⟨(R u122 Z1330 122),(R Z5508 u87 87),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6151 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,Z6819,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z556 79),Z4716,Z7649,(R u79 Z556 79)⟩,⟨Z1494,Z5627,Z1494,Z1494⟩,⟨(R u36 Z2664 36),Z6406,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3582,(R Z6915 u82 82),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z745 79),(R Z4894 u72 72),(R (R Z7759 u108 108) u110 110),(R u79 Z745 79)⟩,⟨(R u36 Z1832 36),(R (R Z5814 u38 38) u120 120),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u122 Z2992 122),Z6560,(R u122 Z2992 122),(R u122 Z2992 122)⟩,⟨Z3767,Z7066,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4108,(R (R Z7243 u82 82) u108 108),(R u1 Z45 1)⟩,⟨Z1142,(R Z5430 u87 87),Z1142,Z1142⟩,⟨Z2189,Z6054,Z2189,Z2189⟩,⟨(R u63 Z3232 63),(R Z6726 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4498,Z7458,(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,(R (R Z5533 u38 38) u96 96),Z1370,Z1370⟩,⟨(R u49 Z2518 49),(R Z6194 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,Z6840,Z3418,Z3418⟩⟩,⟨⟨Z602,(R (R Z4748 u72 72) u120 120),(R Z7680 u108 108),Z602⟩,⟨(R Z1522 u22 22),(R Z5676 u38 38),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2743 113),Z6438,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,Z6979,Z3620,Z3620⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4966,(R (R Z7798 u40 40) u108 108),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1905,(R Z5857 u120 120),Z1905,Z1905⟩,⟨(R u122 Z3013 122),(R Z6588 u110 110),(R u122 Z3013 122),(R u122 Z3013 122)⟩,⟨Z3832,Z7107,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4358 u87 87) u120 120),(R (R Z7268 u82 82) u110 110),(R u65 Z117 65)⟩,⟨Z1261,(R (R (R Z5455 u38 38) u87 87) u96 96),Z1261,Z1261⟩,⟨(R u36 Z2247 36),(R Z6086 u110 110),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3254 127),(R Z6752 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4544 u96 96) u120 120),Z7585,(R u65 Z446 65)⟩,⟨Z1404,(R Z5563 u120 120),Z1404,Z1404⟩,⟨(R u113 Z2538 113),(R (R Z6218 u82 82) u110 110),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z6866 u40 40),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z632 15),(R Z4814 u72 72),Z7702,(R u15 Z632 15)⟩,⟨(R Z1630 u24 24),(R Z5726 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u86 Z2799 86),Z6484,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3666,(R Z7002 u40 40),Z3666,Z3666⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4987,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1966,Z5954,Z1966,Z1966⟩,⟨(R u127 Z3062 127),Z6620,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3878,Z7126,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3990 u72 72) u87 87),(R Z7168 u110 110),(R u1 Z12 1)⟩,⟨(R u84 Z1006 84),(R Z5027 u38 38),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2024,Z5995,Z2024,Z2024⟩,⟨(R u63 Z3127 63),Z6668,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4411 u120 120),Z7345,(R u65 Z221 65)⟩,⟨Z1299,(R (R Z5496 u87 87) u120 120),Z1299,Z1299⟩,⟨Z2351,Z6132,Z2351,Z2351⟩,⟨(R u127 Z3291 127),Z6790,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4688,Z7635,(R u15 Z519 15)⟩,⟨Z1452,(R (R Z5599 u38 38) u96 96),Z1452,Z1452⟩,⟨(R u49 Z2610 49),(R Z6276 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3555,(R Z6901 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4858 u72 72) u96 96),Z7739,(R u15 Z728 15)⟩,⟨Z1810,(R Z5792 u38 38),Z1810,Z1810⟩,⟨(R u49 Z2930 49),(R Z6544 u40 40),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3735,(R Z7044 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4062 u87 87),(R (R Z7223 u82 82) u110 110),(R u65 Z32 65)⟩,⟨(R Z1075 u87 87),Z5053,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2110 106),Z6019,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3185,Z6702,Z3185,Z3185⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4450,Z7431,(R (R Z295 u72 72) u78 78)⟩,⟨Z1343,Z5513,Z1343,Z1343⟩,⟨(R Z2478 u40 40),Z6158,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3372,(R Z6824 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z580,(R Z4726 u120 120),Z7657,Z580⟩,⟨Z1499,Z5643,Z1499,Z1499⟩,⟨(R (R Z2694 u100 100) u120 120),Z6412,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3593,Z6960,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4901 u72 72) u120 120),(R Z7764 u110 110),(R u79 Z749 79)⟩,⟨(R (R u36 Z1843 36) u40 40),Z5824,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u122 Z2998 122),Z6570,(R u122 Z2998 122),(R u122 Z2998 122)⟩,⟨Z3794,(R Z7077 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4118,(R Z7248 u82 82),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),(R Z5439 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2197,Z6063,Z2197,Z2197⟩,⟨(R u63 Z3237 63),(R Z6731 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z406,Z4510,(R Z7480 u108 108),Z406⟩,⟨Z1382,(R Z5538 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2526 113),(R Z6199 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R Z6844 u110 110),Z3452,Z3452⟩⟩,⟨⟨Z612,(R (R Z4800 u72 72) u87 87),Z7688,Z612⟩,⟨(R u86 Z1544 86),Z5681,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2753,Z6451,Z2753,Z2753⟩,⟨Z3639,(R Z6985 u40 40),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z766 15),Z4971,(R (R (R Z7823 u40 40) u108 108) u110 110),(R u15 Z766 15)⟩,⟨Z1919,(R Z5863 u120 120),Z1919,Z1919⟩,⟨(R u63 Z3030 63),Z6594,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3858,(R Z7111 u40 40),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4371,(R (R Z7275 u40 40) u82 82),(R u65 Z130 65)⟩,⟨Z1267,(R (R Z5460 u87 87) u96 96),Z1267,Z1267⟩,⟨(R u36 Z2251 36),Z6094,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3258 127),(R Z6756 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4548 u96 96),(R Z7592 u108 108),(R u65 Z452 65)⟩,⟨Z1413,(R Z5574 u120 120),Z1413,Z1413⟩,⟨(R u49 Z2544 49),(R Z6223 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z6878 u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z658 79),(R Z4820 u72 72),(R Z7708 u110 110),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5738 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2815 63),Z6503,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3682,(R Z7011 u108 108),Z3682,Z3682⟩⟩,⟨⟨(R Z888 u20 20),(R Z4991 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1973,Z5959,Z1973,Z1973⟩,⟨Z3080,(R Z6632 u40 40),Z3080,Z3080⟩,⟨Z3882,(R Z7132 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4002 u72 72),(R Z7178 u82 82),(R u65 Z20 65)⟩,⟨(R u84 Z1016 84),Z5034,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2029,Z6000,Z2029,Z2029⟩,⟨(R u63 Z3140 63),(R Z6678 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4416,(R Z7355 u40 40),(R u65 Z232 65)⟩,⟨(R Z1311 u58 58),(R (R Z5500 u87 87) u120 120),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6138,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3317,Z6809,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z531 15),Z4696,(R Z7639 u110 110),(R u15 Z531 15)⟩,⟨Z1465,(R (R Z5605 u96 96) u120 120),Z1465,Z1465⟩,⟨(R u113 Z2624 113),Z6310,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3561,(R Z6907 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4874 u38 38) u72 72),(R Z7748 u40 40),(R u15 Z734 15)⟩,⟨(R Z1815 u100 100),(R Z5805 u38 38),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6550 u108 108),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3758,(R (R Z7048 u82 82) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4078 u96 96),(R Z7229 u82 82),(R u1 Z37 1)⟩,⟨(R u86 Z1111 86),(R Z5418 u87 87),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u106 Z2116 106),Z6030,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3200 u58 58),(R Z6714 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z309 15),Z4466,Z7442,(R u15 Z309 15)⟩,⟨Z1350,Z5519,Z1350,Z1350⟩,⟨(R (R Z2502 u108 108) u110 110),Z6163,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3392,Z6829,Z3392,Z3392⟩⟩,⟨⟨Z587,(R Z4738 u72 72),Z7665,Z587⟩,⟨Z1504,(R Z5650 u120 120),Z1504,Z1504⟩,⟨(R u49 Z2718 49),(R Z6423 u40 40),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3602,Z6971,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4957 u38 38) u87 87),(R (R Z7778 u40 40) u110 110),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),Z5828,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u122 Z3004 122),(R Z6575 u40 40),(R u122 Z3004 122),(R u122 Z3004 122)⟩,⟨Z3817,Z7097,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4326 u87 87) u96 96),(R Z7254 u82 82),Z88⟩,⟨Z1241,(R (R Z5443 u87 87) u96 96),Z1241,Z1241⟩,⟨Z2214,Z6070,Z2214,Z2214⟩,⟨(R u63 Z3244 63),Z6738,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4524 u96 96),(R Z7573 u108 108),(R u1 Z415 1)⟩,⟨Z1392,(R Z5553 u38 38),Z1392,Z1392⟩,⟨(R u113 Z2530 113),(R (R Z6206 u40 40) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z6851 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4805 u72 72) u87 87),(R Z7693 u110 110),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5706 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6460,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3645,Z6989,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R Z4976 u120 120),(R (R Z7843 u108 108) u110 110),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨Z1951,Z5868,Z1951,Z1951⟩,⟨Z3042,(R Z6604 u40 40),Z3042,Z3042⟩,⟨Z3863,Z7116,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4379 u96 96),(R (R Z7284 u82 82) u108 108),(R u36 Z154 36)⟩,⟨Z1282,(R (R Z5475 u38 38) u87 87),Z1282,Z1282⟩,⟨Z2261,(R Z6104 u82 82),Z2261,Z2261⟩,⟨(R u127 Z3263 127),(R Z6761 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4602 u38 38),Z7602,(R u14 Z471 14)⟩,⟨(R Z1420 u20 20),(R Z5578 u120 120),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2551 49),Z6246,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z6888,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z681 14),(R Z4825 u72 72),(R (R Z7714 u40 40) u110 110),(R u14 Z681 14)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5742 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6514 u108 108),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3688,(R Z7019 u40 40),Z3688,Z3688⟩⟩,⟨⟨Z935,(R (R Z5003 u38 38) u96 96),Z935,Z935⟩,⟨Z1977,(R Z5964 u82 82),Z1977,Z1977⟩,⟨(R Z3094 u58 58),(R (R Z6639 u40 40) u110 110),(R Z3094 u58 58),(R Z3094 u58 58)⟩,⟨Z3886,(R Z7140 u108 108),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4016 u38 38) u72 72),(R (R Z7197 u82 82) u108 108),(R u65 Z24 65)⟩,⟨Z1038,Z5045,Z1038,Z1038⟩,⟨(R (R Z2080 u72 72) u120 120),Z6006,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z3154 127),(R Z6683 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4422,(R (R Z7378 u40 40) u108 108),(R u65 Z239 65)⟩,⟨Z1320,(R Z5504 u87 87),Z1320,Z1320⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6143 u40 40),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3323,(R Z6813 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z545 79),Z4708,(R Z7645 u40 40),(R u79 Z545 79)⟩,⟨Z1479,(R Z5620 u38 38),Z1479,Z1479⟩,⟨(R u113 Z2635 113),(R Z6330 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3574,(R Z6911 u82 82),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z741 15),(R Z4881 u72 72),(R Z7752 u40 40),(R u15 Z741 15)⟩,⟨(R u36 Z1822 36),(R Z5810 u38 38),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2953 113),(R Z6555 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3762,Z7057,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4088 u38 38),(R Z7235 u82 82),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5423 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u106 Z2171 106),Z6038,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u122 Z3214 122),Z6721,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z341 79),Z4482,(R Z7449 u110 110),(R u79 Z341 79)⟩,⟨Z1357,Z5528,Z1357,Z1357⟩,⟨(R u49 Z2510 49),(R Z6182 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R Z6835 u110 110),Z3397,Z3397⟩⟩,⟨⟨Z591,(R Z4743 u72 72),(R Z7674 u110 110),Z591⟩,⟨(R u14 Z1512 14),(R Z5659 u96 96),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u113 Z2732 113),(R Z6430 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R Z6975 u40 40),Z3616,Z3616⟩⟩,⟨⟨Z758,(R Z4962 u87 87),(R Z7788 u108 108),Z758⟩,⟨Z1897,Z5853,Z1897,Z1897⟩,⟨(R u122 (R u106 Z3008 106) 122),(R Z6582 u108 108),(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩,⟨Z3828,(R Z7102 u108 108),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4346 u87 87),(R (R Z7260 u82 82) u108 108),(R u1 Z102 1)⟩,⟨Z1256,(R Z5450 u87 87),Z1256,Z1256⟩,⟨(R Z2237 u108 108),Z6079,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3250 127),(R Z6743 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4536 u96 96),Z7580,(R u65 Z434 65)⟩,⟨Z1397,(R Z5557 u38 38),Z1397,Z1397⟩,⟨(R u113 Z2534 113),(R Z6212 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R Z6858 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u15 (R u14 Z620 14) 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7698 u40 40),(R u15 (R u14 Z620 14) 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5721 u38 38) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u86 Z2789 86),(R Z6474 u108 108),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3660,(R Z6996 u108 108),Z3660,Z3660⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4980 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1957,(R Z5872 u120 120),Z1957,Z1957⟩,⟨(R u127 Z3051 127),(R Z6615 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3873,(R Z7121 u40 40),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4392,(R Z7290 u82 82),(R u84 Z181 84)⟩,⟨Z1287,(R (R Z5480 u38 38) u87 87),Z1287,Z1287⟩,⟨Z2300,Z6118,Z2300,Z2300⟩,⟨(R u63 Z3267 63),Z6781,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4618 u38 38),(R (R Z7614 u40 40) u110 110),(R u106 Z495 106)⟩,⟨(R u84 Z1429 84),Z5582,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6254,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3524,Z6892,Z3524,Z3524⟩⟩,⟨⟨(R u14 Z690 14),(R (R Z4838 u72 72) u96 96),(R Z7725 u108 108),(R u14 Z690 14)⟩,⟨(R u106 Z1755 106),(R (R Z5747 u96 96) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6534,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3703,(R Z7031 u110 110),Z3703,Z3703⟩⟩,⟨⟨(R Z941 u20 20),(R Z5008 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2002 u40 40),Z5978,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z3099 122),(R Z6644 u40 40),(R u122 Z3099 122),(R u122 Z3099 122)⟩,⟨(R Z3931 u96 96),Z7149,(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33012 ok33012)
