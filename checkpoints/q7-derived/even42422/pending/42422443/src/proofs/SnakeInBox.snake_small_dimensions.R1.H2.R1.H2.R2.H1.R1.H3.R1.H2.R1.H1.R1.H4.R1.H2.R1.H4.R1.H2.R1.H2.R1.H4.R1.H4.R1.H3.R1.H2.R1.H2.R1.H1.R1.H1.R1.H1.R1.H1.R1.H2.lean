import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s23011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1044909887320743944) (lf 57349) (lf 57349)) (node (lf 138001394393259) (lf 1062930883168043028) (lf 138001394393259) (lf 138001394393259)) (node (lf 16443613413) (lf 9002893911361545863218) (lf 16443613413) (lf 16443613413)) (lf 3162419)) (node (node (lf 14161207443) (lf 114354578513968) (lf 14161207443) (lf 14161207443)) (node (lf 12175328519692063694858) (lf 1098971775351734308) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7584211051) (lf 8707836088069808390212) (lf 7584211051) (lf 7584211051)) (lf 3539297)) (node (node (lf 10847144912193109426215) (lf 1044946177043005514) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 51132995624981) (lf 1044953867785797668) (lf 51132995624981) (lf 51132995624981)) (lf 134706416615636) (lf 131953073193006)) (node (node (lf 96218744414351) (lf 936823494652854280) (lf 96218744414351) (lf 96218744414351)) (node (lf 1126021967331868826) (lf 882806686598234160) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 2105583) (lf 113262583201856))) (node (node (node (lf 2617319431) (lf 945837291984273428) (lf 2617319431) (lf 2617319431)) (node (lf 139101174472891) (lf 7674692292762348781588) (lf 139101174472891) (lf 139101174472891)) (node (lf 15503777959) (lf 891813887463702584) (lf 15503777959) (lf 15503777959)) (lf 3506497)) (node (node (lf 14429642899) (lf 936853737799548978) (lf 14429642899) (lf 14429642899)) (node (lf 1695823) (lf 936846584397053988) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 7969930299621600002122) (lf 1974385) (lf 1974385)) (lf 3457393)) (node (node (lf 26940786663461) (lf 1098992666073096272) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307530389) (lf 7453313359374526644262) (lf 119311307530389) (lf 119311307530389)) (lf 7047159865) (lf 102266795671606)) (node (node (lf 1466419) (lf 882780299929878536) (lf 1466419) (lf 1466419)) (node (lf 778327) (lf 103360267518000) (lf 778327) (lf 778327)) (lf 1056833) (lf 138552290541646))) (node (node (node (lf 335881) (lf 108858027065380) (lf 335881) (lf 335881)) (node (lf 11806492703664705568816) (lf 7748542319452104507412) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315742795) (lf 945857082992246840) (lf 7315742795) (lf 7315742795)) (lf 3195211)) (node (node (lf 745499) (lf 1062952873400983612) (lf 745499) (lf 745499)) (node (lf 7583965263) (lf 945859281344233508) (lf 7583965263) (lf 7583965263)) (node (lf 141303419314385) (lf 8707836094666878156880) (lf 141303419314385) (lf 141303419314385)) (lf 3416479)) (node (node (lf 31339370061833) (lf 1099008059235991647) (lf 31339370061833) (lf 31339370061833)) (node (lf 103367511432038939215151126) (lf 8707800042780114944038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16846250171) (lf 1687630)) (node (node (lf 93696104730989123407757334) (lf 8707908112678497615880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1013431976446263456) (lf 1062958370958917680) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293443) (lf 8043744299713359953998))) (node (node (node (lf 3288457225) (lf 972868785353195558) (lf 3288457225) (lf 3288457225)) (node (lf 1468229559387799623) (lf 1062930883168403476) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1639378441600868458) (lf 936852082760745020) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3277139)) (node (node (lf 1564833) (lf 1098986069003329604) (lf 1564833) (lf 1564833)) (node (lf 118211795902611) (lf 936859778536783908) (lf 118211795902611) (lf 118211795902611)) (lf 16577880243) (lf 102265856147496)) (node (node (lf 1342130966965346314) (lf 972852292208590856) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 794713) (lf 9002893906963499352106) (lf 794713) (lf 794713)) (lf 139104664527037) (lf 131956025983066)) (node (node (lf 3825655849) (lf 6936723450620822208532) (lf 3825655849) (lf 3825655849)) (node (lf 1990891) (lf 1044950569250865200) (lf 1990891) (lf 1990891)) (lf 3522847) (lf 828737104602660872)))) (node (node (node (node (lf 155655) (lf 1098953083654496264) (lf 155655) (lf 155655)) (node (lf 138001260044443) (lf 7305739396888977145876) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892455) (lf 9003056040948131495986) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 7748434236364146507923) (lf 6376095792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129207314800843) (lf 107756703318052) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 9003074065242245660740) (lf 7449960527) (lf 7449960527)) (lf 3309923)) (node (node (lf 96218610196615) (lf 1098989367538212938) (lf 96218610196615) (lf 96218610196615)) (node (lf 51133264076869) (lf 134148203970596) (lf 51133264076869) (lf 51133264076869)) (lf 974903) (lf 8264961095818015064110)) (node (node (lf 1071961176664260750) (lf 1044909887320358920) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510321755) (lf 945857082320945200) (lf 6510321755) (lf 6510321755)) (lf 2056383) (lf 123158187999296))) (node (node (node (lf 10134560903) (lf 1044916484390510612) (lf 10134560903) (lf 10134560903)) (node (lf 1564735) (lf 8707709960891962720276) (lf 1564735) (lf 1564735)) (node (lf 7584161893) (lf 7748542339243313807416) (lf 7584161893) (lf 7584161893)) (lf 3195205)) (node (node (lf 963870385950048390) (lf 1062954527366152242) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 114912858300615) (lf 882806686598234148) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695729) (lf 8707809069770579001418) (lf 62129722695729) (lf 62129722695729)) (lf 3277173)) (node (node (lf 31339370061863) (lf 1062964968028889170) (lf 31339370061863) (lf 31339370061863)) (node (lf 134704738771141) (lf 8560118003799113007142) (lf 134704738771141) (lf 134704738771141)) (lf 13872483031964266987576) (lf 117659958689846)) (node (node (lf 133603213631667) (lf 7969903241739952013320) (lf 133603213631667) (lf 133603213631667)) (node (lf 1827031) (lf 909834881834975280) (lf 1827031) (lf 1827031)) (lf 17249050865) (lf 138552693194836))) (node (node (node (lf 11275411590) (lf 118753631862820) (lf 11275411590) (lf 11275411590)) (node (lf 869299194305118368) (lf 9002920916466635718676) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16040960235) (lf 8707836081472738623544) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 119859250946194) (lf 909834883244310596) (lf 119859250946194) (lf 119859250946194)) (node (lf 16174948559) (lf 936856480001851428) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731804368) (lf 9003074071839315427408) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 95668786282536)) (node (node (lf 101716168335497) (lf 7231790284410349322248) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804250415303) (lf 8560262118987189125158) (lf 135804250415303) (lf 135804250415303)) (lf 68727732084845) (lf 1966192)) (node (node (lf 101717107859607) (lf 828743699055018004) (lf 101717107859607) (lf 101717107859607)) (node (lf 843877) (lf 111056849027120) (lf 843877) (lf 843877)) (lf 3440913) (lf 8265123242996786741326))) (node (node (node (lf 149538950479886) (lf 93464864096298) (lf 149538950479886) (lf 149538950479886)) (node (lf 12027736550504854511622) (lf 91262686642212) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175177963) (lf 7969903274725300846660) (lf 16175177963) (lf 16175177963)) (lf 3490135)) (node (node (lf 1826971) (lf 945864779774967878) (lf 1826971) (lf 1826971)) (node (lf 133605092909203) (lf 1098989367538040868) (lf 133605092909203) (lf 133605092909203)) (lf 9224480056519836713138) (lf 116559507521576)) (node (node (lf 128655344124075) (lf 1098953083654012936) (lf 128655344124075) (lf 128655344124075)) (node (lf 14564376788) (lf 936842187156095018) (lf 14564376788) (lf 14564376788)) (lf 1139548161054703804) (lf 138554572243056)) (node (node (lf 466985) (lf 9002758786880050085908) (lf 466985) (lf 466985)) (node (lf 7852597349) (lf 1044953867785797680) (lf 7852597349) (lf 7852597349)) (lf 3260709) (lf 891787499385962504)))) (node (node (node (node (lf 1196166) (lf 801722103908155412) (lf 1196166) (lf 1196166)) (node (lf 9224227824150619963546) (lf 7969822183543728963604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040927463) (lf 7969876246530466807864) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 1220754) (lf 129749620613168) (lf 1220754) (lf 1220754)) (node (lf 15906463941) (lf 115454224236580) (lf 15906463941) (lf 15906463941)) (node (lf 16175194319) (lf 9002947965552190685254) (lf 16175194319) (lf 16175194319)) (lf 3178861)) (node (node (lf 100617059360903) (lf 114362027835472) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933972254741) (lf 846767993437683750) (lf 48933972254741) (lf 48933972254741)) (lf 16577781943) (lf 7896071250339426730030)) (node (node (lf 62125695688745) (lf 7748461248061741924360) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057749) (lf 1062950674377408560) (lf 68725987057749) (lf 68725987057749)) (lf 1958079) (lf 8043708263219759530048))) (node (node (node (lf 13355835527) (lf 1098959680724262932) (lf 13355835527) (lf 13355835527)) (node (lf 516143) (lf 8707745989688981749780) (lf 516143) (lf 516143)) (node (lf 132506789388457) (lf 9002920936257845018680) (lf 132506789388457) (lf 132506789388457)) (lf 3342661)) (node (node (lf 5973155861) (lf 891813887665029176) (lf 5973155861) (lf 5973155861)) (node (lf 8781650092566125297862) (lf 945857082320945188) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 9002983996548232970314) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3375481)) (node (node (lf 57728185999399) (lf 1062968266563772504) (lf 57728185999399) (lf 57728185999399)) (node (lf 1098997070630109380) (lf 8707745999584586399782) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8389615675) (lf 119859250413626)) (node (node (lf 133053390700723) (lf 7969930263337716285448) (lf 133053390700723) (lf 133053390700723)) (node (lf 106390194929471084095537232) (lf 107758314094640) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 17248952513) (lf 138552827412566))) (node (node (node (lf 1171471) (lf 127550328922148) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 8707800032884510294036) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 8707908139066776682552) (lf 16846250187) (lf 16846250187)) (lf 3211601)) (node (node (lf 156136825651226) (lf 972885278027612228) (lf 156136825651226) (lf 156136825651226)) (node (lf 1728595) (lf 1044942872669356068) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 1062964968028864594) (lf 7852679251) (lf 7852679251)) (lf 105564391079976)) (node (node (lf 101166412513416) (lf 9002677715489687502856) (lf 101166412513416) (lf 101166412513416)) (node (lf 9076798002144061472918) (lf 882798990016774186) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68726792364093) (lf 123159127523406)) (node (node (lf 7010591510958326464662) (lf 909808493555646484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 945870276460675120) (lf 942183) (lf 942183)) (lf 3424537) (lf 860268901815189512))) (node (node (node (lf 3422724115) (lf 1044940128319766570) (lf 3422724115) (lf 3422724115)) (node (lf 117661570228358) (lf 972868784883023908) (lf 117661570228358) (lf 117661570228358)) (node (lf 16175177957) (lf 7969930296323065118788) (lf 16175177957) (lf 16175177957)) (lf 3293533)) (node (node (lf 15101075617) (lf 1062958376529264710) (lf 15101075617) (lf 15101075617)) (node (lf 1089990970954113170) (lf 1044949469739221028) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8389566549) (lf 131952670539816)) (node (node (lf 1941693) (lf 7674593206973476683784) (lf 1941693) (lf 1941693)) (node (lf 51133398278219) (lf 8707836073776157229098) (lf 51133398278219) (lf 51133398278219)) (lf 1056863) (lf 117659958689846)) (node (node (lf 12416630952) (lf 846758097833033748) (lf 12416630952) (lf 12416630952)) (node (lf 7315693637) (lf 129749620588592) (lf 7315693637) (lf 7315693637)) (lf 3211559) (lf 936823495659749384)))) (node (node (node (node (lf 2483200005) (lf 882786897200971796) (lf 2483200005) (lf 2483200005)) (node (lf 68723839311931) (lf 9002839851673342902292) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 7453376419664914595896) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 1237015) (lf 882803389875388466) (lf 1237015) (lf 1237015)) (node (lf 1712325) (lf 129749620228132) (lf 1712325) (lf 1712325)) (node (lf 16040911055) (lf 8707836089169320017990) (lf 16040911055) (lf 16040911055)) (lf 3309933)) (node (node (lf 1035923583082487942) (lf 1044949469739343952) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 64327672045589) (lf 972868784883105830) (lf 64327672045589) (lf 64327672045589)) (lf 8658002025) (lf 123156980039726)) (node (node (lf 4362477609) (lf 7231970428395444469768) (lf 4362477609) (lf 4362477609)) (node (lf 12839492374438441861204) (lf 909830483788398640) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658067553) (lf 117661569302606))) (node (node (node (lf 7305658333200028598407) (lf 105015708942372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564847) (lf 7969885233938512265236) (lf 1564847) (lf 1564847)) (node (lf 128108541542568) (lf 8560226100085774745656) (lf 128108541542568) (lf 128108541542568)) (lf 3260743)) (node (node (lf 1261056277933621256) (lf 945857083193573432) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 8781650092016033906830) (lf 1062950674377408548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107241) (lf 8707809073069113884752) (lf 132507192107241) (lf 132507192107241)) (lf 3539321)) (node (node (lf 57727649128485) (lf 1062977068226936936) (lf 57727649128485) (lf 57727649128485)) (node (lf 1098995421161226388) (lf 7748569350945473429542) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16980598971) (lf 1572928)) (node (node (lf 1499191) (lf 972852292477452296) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450662480) (lf 936857579513495600) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3219847) (lf 131956428636256))) (node (node (node (lf 11745222791) (lf 882796792805621798) (lf 11745222791) (lf 11745222791)) (node (lf 1459221260487139332) (lf 8707809040083765051412) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1941613) (lf 882808887232200764) (lf 1941613) (lf 1941613)) (lf 3342673)) (node (node (lf 10551960982613441822734) (lf 1044942878508122180) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 12470512453668838203410) (lf 972886377069330468) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16846332147) (lf 1098997064119582808) (lf 16846332147) (lf 16846332147)) (lf 131952670539816)) (node (node (lf 1044936279962468488) (lf 882780298319003656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 729175) (lf 7453367404769078444074) (lf 729175) (lf 729175)) (lf 139105067245805) (lf 131955623329876)) (node (node (lf 9076653868811560468630) (lf 81370034765844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 1062963868517138480) (lf 1925349) (lf 1925349)) (lf 3359007) (lf 105012487651336))) (node (node (node (lf 10403094675) (lf 107764957872176) (lf 10403094675) (lf 10403094675)) (node (lf 1486246157188972619) (lf 93461709930532) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16980484325) (lf 945863680062013508) (lf 16980484325) (lf 16980484325)) (lf 3440993)) (node (node (lf 1315106069458231300) (lf 936859779543466058) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 64327403610195) (lf 115454895603748) (lf 64327403610195) (lf 64327403610195)) (lf 139104664461525) (lf 100067235512366)) (node (node (lf 91277957943850287122169894) (lf 801715503818473480) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 120410684874907) (lf 1044932977064558640) (lf 120410684874907) (lf 120410684874907)) (lf 909375) (lf 8265123229802647207990)) (node (node (lf 94905178124558541550665770) (lf 936830091722620948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6778560549) (lf 1099008059235991600) (lf 6778560549) (lf 6778560549)) (lf 3359023) (lf 972852292678778888))))) (node (node (node (node (node (lf 90117) (lf 1062954524547579912) (lf 90117) (lf 90117)) (node (lf 138001394393243) (lf 1098959680723877908) (lf 138001394393243) (lf 138001394393243)) (node (lf 15906676933) (lf 9002902918560800620594) (lf 15906676933) (lf 15906676933)) (lf 3195187)) (node (node (lf 12013756563) (lf 114355585286192) (lf 12013756563) (lf 12013756563)) (node (lf 14698537163) (lf 97859890708516) (lf 14698537163) (lf 14698537163)) (node (lf 7584211047) (lf 9002983993249698086980) (lf 7584211047) (lf 7584211047)) (lf 3162467)) (node (node (lf 10847144907794660253702) (lf 1044946171204460618) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 64327135158341) (lf 1062968266563715108) (lf 64327135158341) (lf 64327135158341)) (lf 138554908639444) (lf 138550143057966)) (node (node (lf 131403384938639) (lf 945830694041813000) (lf 131403384938639) (lf 131403384938639)) (node (lf 1126021967331803290) (lf 891813885987192880) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 2105567) (lf 116561118134336))) (node (node (node (lf 4764803079) (lf 972882532805312532) (lf 4764803079) (lf 4764803079)) (node (lf 16980091067) (lf 7969840197942238478356) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266164902) (lf 8707755016679445807160) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522881)) (node (node (lf 12282159239) (lf 97862910967858) (lf 12282159239) (lf 12282159239)) (node (lf 44535523139655) (lf 1062947375842476068) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946281) (lf 936859779342139466) (lf 62129856946281) (lf 62129856946281)) (lf 3482023)) (node (node (lf 31338833174565) (lf 972892974609006674) (lf 31338833174565) (lf 31338833174565)) (node (lf 134704470319301) (lf 7674674288259443916838) (lf 134704470319301) (lf 134704470319301)) (lf 13872528069060857757784) (lf 105565330604086)) (node (node (lf 1378164161762451474) (lf 8707745983091911983112) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 778319) (lf 1062952873400696880) (lf 778319) (lf 778319)) (lf 8657969249) (lf 117661971955796))) (node (node (node (lf 11275411590) (lf 111057050353700) (lf 11275411590) (lf 11275411590)) (node (lf 106115557171361) (lf 7969903248337021779988) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315742763) (lf 9002956965054864048184) (lf 7315742763) (lf 7315742763)) (lf 3244363)) (node (node (lf 12550627475) (lf 891820491177246788) (lf 12550627475) (lf 12550627475)) (node (lf 7584096337) (lf 1098981670956531748) (lf 7584096337) (lf 7584096337)) (node (lf 1153054011731837160) (lf 9002983999846767853648) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3359103)) (node (node (lf 57728186064937) (lf 666607514057605128) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311441748167) (lf 9002947947960004640806) (lf 119311441748167) (lf 119311441748167)) (lf 16846119099) (lf 1736788)) (node (node (lf 101717107957927) (lf 9003074032256896827400) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564909216) (lf 1098987168514752560) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3318163) (lf 8265105228598277226574))) (node (node (node (lf 5436219407) (lf 1044926379995160614) (lf 5436219407) (lf 5436219407)) (node (lf 1468220762757849094) (lf 1098959680724238356) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1639378441399517284) (lf 8707800054874742849596) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293523)) (node (node (lf 1269911) (lf 909835989198389318) (lf 1269911) (lf 1269911)) (node (lf 133605361361107) (lf 972888576092618788) (lf 133605361361107) (lf 133605361361107)) (lf 16846315731) (lf 105564391079976)) (node (node (lf 12550791339) (lf 74772964999176) (lf 12550791339) (lf 12550791339)) (node (lf 123709622509781) (lf 7674755355251759988778) (lf 123709622509781) (lf 123709622509781)) (lf 1153060609606975724) (lf 138553095848026)) (node (node (lf 466999) (lf 7674593213570546450452) (lf 466999) (lf 466999)) (node (lf 133056612319460) (lf 1062964968028782640) (lf 133056612319460) (lf 133056612319460)) (lf 3178789) (lf 882810539452432392)))) (node (node (node (node (lf 155659) (lf 105013292859412) (lf 155659) (lf 155659)) (node (lf 7010609527555859234970) (lf 7453313349478921994260) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 9003074055346641010738) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 1220629) (lf 127556167467056) (lf 1220629) (lf 1220629)) (node (lf 128657491869899) (lf 108856349163556) (lf 128657491869899) (lf 128657491869899)) (node (lf 7449731119) (lf 7969903275824812474438) (lf 7449731119) (lf 7449731119)) (lf 3211625)) (node (node (lf 127005338443943) (lf 945870283775557712) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672078421) (lf 1062977062656868388) (lf 64327672078421) (lf 64327672078421)) (lf 16577880279) (lf 8855256906177794457646)) (node (node (lf 1071961176664227982) (lf 1062924286098276360) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605909) (lf 972878680487821360) (lf 68725718605909) (lf 68725718605909)) (lf 2023663) (lf 131954281152576))) (node (node (node (lf 11208302727) (lf 1062954525352886292) (lf 11208302727) (lf 11208302727)) (node (lf 532543) (lf 7748515297854340235284) (lf 532543) (lf 532543)) (node (lf 7584161833) (lf 7969903268128231079992) (lf 7584161833) (lf 7584161833)) (lf 3227973)) (node (node (lf 5972877333) (lf 1098976173398679602) (lf 5972877333) (lf 5972877333)) (node (lf 131405666967751) (lf 891813885987192868) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722499121) (lf 9002956974950468698186) (lf 62129722499121) (lf 62129722499121)) (lf 3309941)) (node (node (lf 26940786663433) (lf 1098993765584724050) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311307415701) (lf 8707691956389057855526) (lf 119311307415701) (lf 119311307415701)) (lf 13872528069060052320312) (lf 131953610063926)) (node (node (lf 133602945163411) (lf 909801897694150664) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827023) (lf 936856480001851440) (lf 1827023) (lf 1827023)) (lf 17249050849) (lf 119861129461846))) (node (node (node (lf 1376393) (lf 6376095780) (lf 1376393) (lf 1376393)) (node (lf 1153027620231151800) (lf 7748569341049868779540) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16846266603) (lf 9002983986652628320312) (lf 16846266603) (lf 16846266603)) (lf 3490127)) (node (node (lf 6241624085) (lf 936856487451033668) (lf 6241624085) (lf 6241624085)) (node (lf 132506252353743) (lf 945863679390810148) (lf 132506252353743) (lf 132506252353743)) (node (lf 1153054011597586640) (lf 972892974407680082) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 95668786282536)) (node (node (lf 128105521160359) (lf 7748299118475156291592) (lf 128105521160359) (lf 128105521160359)) (node (lf 9076798002144061571270) (lf 8707836071577133973542) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727329366109) (lf 2064508)) (node (node (lf 135802102669479) (lf 846758097832935444) (lf 135802102669479) (lf 135802102669479)) (node (lf 876645) (lf 1044946171204288560) (lf 876645) (lf 876645)) (lf 3457297) (lf 8265123247394833252438))) (node (node (node (lf 1225023082331226120) (lf 860285396771553322) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 127008023109831) (lf 828753594659684388) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 909834883042984004) (lf 16175177963) (lf 16175177963)) (lf 3178845)) (node (node (lf 1237135) (lf 972886377539240006) (lf 1237135) (lf 1237135)) (node (lf 1089990970954121427) (lf 945870276460675108) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 2007157) (lf 117659019165736)) (node (node (lf 1548459) (lf 747672308155727880) (lf 1548459) (lf 1548459)) (node (lf 15034163414) (lf 8707800044979138199594) (lf 15034163414) (lf 15034163414)) (lf 1153060609204256956) (lf 105565330604086)) (node (node (lf 106115288719529) (lf 7231889370199221420052) (lf 106115288719529) (lf 106115288719529)) (node (lf 7047258181) (lf 1062968266563715120) (lf 7047258181) (lf 7047258181)) (lf 3309861) (lf 909832137216704520)))) (node (node (node (node (lf 1409359877) (lf 860288693830090772) (lf 1409359877) (lf 1409359877)) (node (lf 9224227823600260169882) (lf 828743701471100948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577798375) (lf 882806688208945208) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 14228299922) (lf 134153237332016) (lf 14228299922) (lf 14228299922)) (node (lf 1663173) (lf 118753161773092) (lf 1663173) (lf 1663173)) (node (lf 16175194287) (lf 7969939304621831503942) (lf 16175194287) (lf 16175194287)) (lf 3195245)) (node (node (lf 127005875364007) (lf 114355585384528) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327403610133) (lf 882796790993518630) (lf 64327403610133) (lf 64327403610133)) (lf 16577650871) (lf 9298023799943902789678)) (node (node (lf 4362477615) (lf 7969822176946659196936) (lf 4362477615) (lf 4362477615)) (node (lf 6510321749) (lf 1098979471933243440) (lf 6510321749) (lf 6510321749)) (lf 9445859000902036996286) (lf 8855401031261475225664))) (node (node (node (lf 11208417415) (lf 91265840758820) (lf 11208417415) (lf 11208417415)) (node (lf 1581247) (lf 9002893894868871446548) (lf 1581247) (lf 1581247)) (node (lf 131957033582820) (lf 7748569360841078079544) (lf 131957033582820) (lf 131957033582820)) (lf 3162439)) (node (node (lf 5973155849) (lf 909828284765167672) (lf 5973155849) (lf 5973155849)) (node (lf 8191291231262545068174) (lf 972878680487821348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 9003074068540780544074) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3424633)) (node (node (lf 57727112241161) (lf 1098997064119607384) (lf 57727112241161) (lf 57727112241161)) (node (lf 972894631594852500) (lf 9002893904764476096550) (lf 972894631594852500) (lf 972894631594852500)) (lf 16980599027) (lf 123157785346106)) (node (node (lf 133053122240658) (lf 936823495458422792) (lf 133053122240658) (lf 133053122240658)) (node (lf 12986944728738600517712) (lf 1044942872669356080) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17248821441) (lf 123159932829786))) (node (node (node (lf 385039) (lf 129749620613156) (lf 385039) (lf 385039)) (node (lf 178127595274309) (lf 9002947938064399990804) (lf 178127595274309) (lf 178127595274309)) (node (lf 16846250155) (lf 9003074058645175894072) (lf 16846250155) (lf 16846250155)) (lf 3244369)) (node (node (lf 221207) (lf 107764958068804) (lf 221207) (lf 221207)) (node (lf 12470512453668972429395) (lf 1062957271447273508) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7852679219) (lf 1098993765584699474) (lf 7852679219) (lf 7852679219)) (lf 1376296)) (node (node (lf 127555698237606) (lf 747672307484622856) (lf 127555698237606) (lf 127555698237606)) (node (lf 9076798001593970114710) (lf 909820588183650346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672658419772) (lf 131955220676686)) (node (node (lf 9076653869361651925158) (lf 936830091722522644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 972891874627551280) (lf 942187) (lf 942187)) (lf 3490073) (lf 666607518017028104))) (node (node (node (lf 5570207763) (lf 1062942977796333610) (lf 5570207763) (lf 5570207763)) (node (lf 126457663250566) (lf 91265639432228) (lf 126457663250566) (lf 126457663250566)) (node (lf 16980517101) (lf 936856480807256132) (lf 16980517101) (lf 16980517101)) (lf 3318163)) (node (node (lf 15033958561) (lf 1062958370959122502) (lf 15033958561) (lf 15033958561)) (node (lf 1744981) (lf 1062963868517138468) (lf 1744981) (lf 1744981)) (lf 7852564565) (lf 138549740404776)) (node (node (lf 15839232170) (lf 7969741112153366380552) (lf 15839232170) (lf 15839232170)) (node (lf 51133398278171) (lf 828760191729549360) (lf 51133398278171) (lf 51133398278171)) (lf 1007711) (lf 123157516910646)) (node (node (lf 12886417576) (lf 882786895388868628) (lf 12886417576) (lf 12886417576)) (node (lf 7315693605) (lf 134148203970608) (lf 7315693605) (lf 7315693605)) (lf 3260711) (lf 945860934235734024)))) (node (node (node (node (lf 4630683653) (lf 891794096455729172) (lf 4630683653) (lf 4630683653)) (node (lf 8389107771) (lf 7231970434992514236436) (lf 8389107771) (lf 8389107771)) (node (lf 16040911015) (lf 7674737348549831868472) (lf 16040911015) (lf 16040911015)) (lf 3408193)) (node (node (lf 450583) (lf 891817741525762098) (lf 450583) (lf 450583)) (node (lf 1941713) (lf 134148203610148) (lf 1941713) (lf 1941713)) (node (lf 16040911023) (lf 1062958370959097926) (lf 16040911023) (lf 16040911023)) (lf 3342701)) (node (node (lf 1035927981128999046) (lf 1062963874087403600) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 64327135043605) (lf 1044926379994775590) (lf 64327135043605) (lf 64327135043605)) (lf 7852597337) (lf 131953073193006)) (node (node (lf 62126769446953) (lf 7453367386077380771848) (lf 62126769446953) (lf 62126769446953)) (node (lf 1826911) (lf 936852081955274800) (lf 1826911) (lf 1826911)) (lf 8658067521) (lf 119860592590926))) (node (node (node (lf 1122313) (lf 101161445556260) (lf 1122313) (lf 1122313)) (node (lf 1581121) (lf 8707754996888236507156) (lf 1581121) (lf 1581121)) (node (lf 131957033582760) (lf 8707800052675719594040) (lf 131957033582760) (lf 131957033582760)) (lf 3293511)) (node (node (lf 1269787) (lf 105015709237304) (lf 1269787) (lf 1269787)) (node (lf 1712209) (lf 1098979471933243428) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 9002956978249003581520) (lf 132507192074449) (lf 132507192074449)) (lf 3187075)) (node (node (lf 31338833158153) (lf 1062977062656868447) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098997070629994644) (lf 7969930279830390702118) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 16846315739) (lf 116561118134336)) (node (node (lf 31339772796967) (lf 8560262102494514708488) (lf 31339772796967) (lf 31339772796967)) (node (lf 141302345441489) (lf 972886377069330480) (lf 141302345441489) (lf 141302345441489)) (lf 3227907) (lf 138553498501216))) (node (node (node (lf 13892706439) (lf 891803992060379174) (lf 13892706439) (lf 13892706439)) (node (lf 1459221260487139332) (lf 9002956945263654748180) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 13429788193594314408036) (lf 9002893916859104002108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)) (node (node (lf 1319067) (lf 1044942872669577284) (lf 1319067) (lf 1319067)) (node (lf 12470512453668972421138) (lf 108857825738788) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16443662547) (lf 9003074076237361938520) (lf 16443662547) (lf 16443662547)) (lf 138549740404776)) (node (node (lf 127555698237576) (lf 909801896485879816) (lf 127555698237576) (lf 127555698237576)) (node (lf 6510288981) (lf 7748515309948968140842) (lf 6510288981) (lf 6510288981)) (lf 139105067245757) (lf 138552693194836)) (node (node (lf 1515577) (lf 1062930883167944724) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1098992666072973360) (lf 1990885) (lf 1990885)) (lf 3440927) (lf 74773166424072))) (node (node (node (lf 12013707411) (lf 107758515421232) (lf 12013707411) (lf 12013707411)) (node (lf 1486237360290619402) (lf 882798990016725028) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1941733) (lf 8707809066472044118084) (lf 1941733) (lf 1941733)) (lf 3473761)) (node (node (lf 1315106069458231300) (lf 945866978798223434) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 48933972369429) (lf 1062964968028782628) (lf 48933972369429) (lf 48933972369429)) (lf 1135041812513980628) (lf 102266258800686)) (node (node (lf 91277957943850287122169870) (lf 828737101985349640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003407855771) (lf 1062947375842476080) (lf 138003407855771) (lf 138003407855771)) (lf 115457138689183988937637950) (lf 9298167919530025418806)) (node (node (lf 94905178124558541550600218) (lf 945837291111579668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906709733) (lf 7969822200036403380274) (lf 15906709733) (lf 15906709733)) (lf 3440943) (lf 105012488011784))))) (node (node (node (node (node (lf 155653) (lf 1062924286098661384) (lf 155653) (lf 155653)) (node (lf 138001260109995) (lf 6936804515414115024916) (lf 138001260109995) (lf 138001260109995)) (node (lf 16443547845) (lf 9002920932959310135346) (lf 16443547845) (lf 16443547845)) (lf 3277107)) (node (node (lf 14161240211) (lf 115455096930352) (lf 14161240211) (lf 14161240211)) (node (lf 15772278987) (lf 101158828245028) (lf 15772278987) (lf 15772278987)) (node (lf 7584211023) (lf 1098986069003305028) (lf 7584211023) (lf 7584211023)) (lf 3228003)) (node (node (lf 10847144912192706764806) (lf 1062960575552520266) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 46734814781461) (lf 1098997064119549988) (lf 46734814781461) (lf 46734814781461)) (lf 2023543) (lf 7084369475098456277038)) (node (node (lf 855780147877691534) (lf 972852292208689160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 909828284765110320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056439) (lf 117660629778496))) (node (node (node (lf 4765048839) (lf 972858889748545556) (lf 4765048839) (lf 4765048839)) (node (lf 16980123837) (lf 846758099980615700) (lf 16980123837) (lf 16980123837)) (node (lf 1908841) (lf 9002902921859335503928) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 14429642887) (lf 1044940128856637490) (lf 14429642887) (lf 14429642887)) (node (lf 44535523106831) (lf 1098976173398310948) (lf 44535523106831) (lf 44535523106831)) (node (lf 70926084186217) (lf 8707800062571324244042) (lf 70926084186217) (lf 70926084186217)) (lf 3506545)) (node (node (lf 22542605918217) (lf 115455097012306) (lf 22542605918217) (lf 22542605918217)) (node (lf 117112149942421) (lf 7969822193439333613606) (lf 117112149942421) (lf 117112149942421)) (lf 13872528069060857757752) (lf 1490998)) (node (node (lf 1378164162030886930) (lf 9002893888271801679880) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1843423) (lf 1098981670956531760) (lf 1843423) (lf 1843423)) (lf 8657969217) (lf 119860995244116))) (node (node (node (lf 1122438) (lf 114355585286180) (lf 1122438) (lf 1122438)) (node (lf 141300197728441) (lf 909808494763917332) (lf 141300197728441) (lf 141300197728441)) (node (lf 8255266891) (lf 972878680756518968) (lf 8255266891) (lf 8255266891)) (lf 3260747)) (node (node (lf 14698111123) (lf 891820484734795844) (lf 14698111123) (lf 14698111123)) (node (lf 1513271053890756686) (lf 891820483057057828) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1085498367919587536) (lf 1062963868517236816) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3383707)) (node (node (lf 57727649128457) (lf 6789068426640514777096) (lf 57727649128457) (lf 57727649128457)) (node (lf 135804250415315) (lf 8707809049979369701414) (lf 135804250415315) (lf 135804250415315)) (lf 9298289549712696230074) (lf 1785946)) (node (node (lf 101717107957911) (lf 747678904554389524) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564843680) (lf 936859778536783920) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326211) (lf 8855401038958056620110))) (node (node (node (lf 5436219401) (lf 1062940778773078054) (lf 5436219401) (lf 5436219401)) (node (lf 1468229558850871302) (lf 9003056024455457079316) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1639378441600868452) (lf 9002947960054632546364) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342675)) (node (node (lf 1269903) (lf 936857586962661446) (lf 1269903) (lf 1269903)) (node (lf 120410819158163) (lf 111056849027108) (lf 120410819158163) (lf 120410819158163)) (lf 16846315699) (lf 7822284270745919422504)) (node (node (lf 15772016811) (lf 1044909887320260616) (lf 15772016811) (lf 15772016811)) (node (lf 123159866687700) (lf 7748569353144496685098) (lf 123159866687700) (lf 123159866687700)) (lf 9445872513900345131196) (lf 131956428636256)) (node (node (lf 4362543145) (lf 7969741118750436147220) (lf 4362543145) (lf 4362543145)) (node (lf 1876069) (lf 1098993765584617520) (lf 1876069) (lf 1876069)) (lf 3195173) (lf 882780300131205128)))) (node (node (node (node (lf 1161938600137375748) (lf 81370236092436) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 9224227824150620029098) (lf 7674674278363839266836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 7231970454783723536440) (lf 7047274535) (lf 7047274535)) (lf 3506487)) (node (node (lf 172051) (lf 127550328922160) (lf 172051) (lf 172051)) (node (lf 14027415749) (lf 111055640854564) (lf 14027415749) (lf 14027415749)) (node (lf 16175194347) (lf 9002920943954426413126) (lf 16175194347) (lf 16175194347)) (lf 3228009)) (node (node (lf 100616656707719) (lf 945870277333106768) (lf 100616656707719) (lf 100616656707719)) (node (lf 51133264076821) (lf 1099008059235991588) (lf 51133264076821) (lf 51133264076821)) (lf 16577880247) (lf 105564793733166)) (node (node (lf 35737416622121) (lf 9002812823478508863496) (lf 35737416622121) (lf 35737416622121)) (node (lf 6241869909) (lf 101161244229680) (lf 6241869909) (lf 6241869909)) (lf 2023615) (lf 138551351017536))) (node (node (node (lf 13355786375) (lf 1062930883168428052) (lf 13355786375) (lf 13355786375)) (node (lf 516155) (lf 7969876226739257507860) (lf 516155) (lf 516155)) (node (lf 13282160193960349040680) (lf 909828285973217336) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260741)) (node (node (lf 3825377289) (lf 882810542673657912) (lf 3825377289) (lf 3825377289)) (node (lf 131405532717255) (lf 909828284765110308) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129454063665) (lf 972888576361168970) (lf 62129454063665) (lf 62129454063665)) (lf 3342709)) (node (node (lf 57727649128487) (lf 118753631895640) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704738771093) (lf 7453367402570055188518) (lf 134704738771093) (lf 134704738771093)) (lf 13872528067960540692536) (lf 138550679928886)) (node (node (lf 133603213598867) (lf 8707773004689676255240) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843297) (lf 945863679390810160) (lf 1843297) (lf 1843297)) (lf 17249050817) (lf 123159664394326))) (node (node (node (lf 5033385995) (lf 14966030372) (lf 5033385995) (lf 5033385995)) (node (lf 1153027620231151776) (lf 7969930269934786052116) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943819) (lf 1062950674377703480) (lf 16040943819) (lf 16040943819)) (lf 3539279)) (node (node (lf 156136825372692) (lf 936856481008582724) (lf 156136825372692) (lf 156136825372692)) (node (lf 16175079633) (lf 972885277557686308) (lf 16175079633) (lf 16175079633)) (node (lf 7986913395) (lf 8707836095766389784658) (lf 7986913395) (lf 7986913395)) (lf 100066832859176)) (node (node (lf 128104447402121) (lf 7969660047360073564168) (lf 128104447402121) (lf 128104447402121)) (node (lf 8191327264458147414166) (lf 1062940778773053478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 68727329366077) (lf 116562057658446)) (node (node (lf 100617327796375) (lf 882786895388770324) (lf 100617327796375) (lf 100617327796375)) (node (lf 942181) (lf 1062960569982206000) (lf 942181) (lf 942181)) (lf 3490065) (lf 9298240000213807661152))) (node (node (node (lf 149538950479880) (lf 882810541734133802) (lf 149538950479880) (lf 149538950479880)) (node (lf 118211393151111) (lf 882796790993436708) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941739) (lf 8707773037675025088580) (lf 1941739) (lf 1941739)) (lf 3244381)) (node (node (lf 1564815) (lf 108858027245638) (lf 1564815) (lf 1564815)) (node (lf 1089988771796639890) (lf 972891874627551268) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7852679253) (lf 119858042454056)) (node (node (lf 15906349227) (lf 6789149491433807593480) (lf 15906349227) (lf 15906349227)) (node (lf 15034163412) (lf 9002947950159027896362) (lf 15034163412) (lf 15034163412)) (lf 1056887) (lf 8855301946572114755638)) (node (node (lf 105565532897448) (lf 9002776801278559600660) (lf 105565532897448) (lf 105565532897448)) (node (lf 7047258149) (lf 1098997064119550000) (lf 7047258149) (lf 7047258149)) (lf 3326245) (lf 909801897895477256)))) (node (node (node (node (lf 2483101701) (lf 828743701672427540) (lf 2483101701) (lf 2483101701)) (node (lf 1548349) (lf 8560117993903508357140) (lf 1548349) (lf 1548349)) (node (lf 15638257863) (lf 8707746009480191049784) (lf 15638257863) (lf 15638257863)) (lf 3522875)) (node (node (lf 14228299922) (lf 134148203995184) (lf 14228299922) (lf 14228299922)) (node (lf 1941707) (lf 6174408740) (lf 1941707) (lf 1941707)) (node (lf 16040943823) (lf 9002956972751445442630) (lf 16040943823) (lf 16040943823)) (lf 3244397)) (node (node (lf 819750800968704134) (lf 122609505894480) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 64327672045637) (lf 891803990382477350) (lf 64327672045637) (lf 64327672045637)) (lf 1112522164304265398) (lf 116559910174766)) (node (node (lf 62126769446959) (lf 828737104401334280) (lf 62126769446959) (lf 62126769446959)) (node (lf 8389402717) (lf 882808885621522480) (lf 8389402717) (lf 8389402717)) (lf 2105473) (lf 9298239982621621616704))) (node (node (node (lf 13355901063) (lf 6375735332) (lf 13355901063) (lf 13355901063)) (node (lf 1564859) (lf 7453376399873705295892) (lf 1564859) (lf 1564859)) (node (lf 1080992019110461608) (lf 7969930289725995352120) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3211591)) (node (node (lf 1261056277933637652) (lf 936853738202202168) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8781650092566125297806) (lf 101161244229668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 7969939310119389642832) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3449251)) (node (node (lf 31339370061861) (lf 127550328922204) (lf 31339370061861) (lf 31339370061861)) (node (lf 1098997070630109332) (lf 8707773021182350671910) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 16980599019) (lf 131953878499386)) (node (node (lf 133053390676114) (lf 8560226073697495678984) (lf 133053390676114) (lf 133053390676114)) (node (lf 12987084341976450695256) (lf 1062957271447273520) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3162371) (lf 131956025983066))) (node (node (node (lf 647183) (lf 134148203995172) (lf 647183) (lf 647183)) (node (lf 178126521409540) (lf 7969939277134040809492) (lf 178126521409540) (lf 178126521409540)) (node (lf 15772246187) (lf 7453367414664683094076) (lf 15772246187) (lf 15772246187)) (lf 3260753)) (node (node (lf 188431) (lf 107758515617860) (lf 188431) (lf 188431)) (node (lf 12470404365078758055954) (lf 1098986069003108388) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7718199347) (lf 9003074072938827055186) (lf 7718199347) (lf 7718199347)) (lf 116559507521576)) (node (node (lf 127554691580040) (lf 74770012209160) (lf 127554691580040) (lf 127554691580040)) (node (lf 1777753) (lf 93464662769706) (lf 1777753) (lf 1777753)) (lf 114852675792889672658288700) (lf 119860995244116)) (node (node (lf 9076653869361651925142) (lf 945837291111481364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1594336947366314084) (lf 114355383959600) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3391773) (lf 74773166325768))) (node (node (node (lf 5570453523) (lf 105015306240048) (lf 5570453523) (lf 5570453523)) (node (lf 126458200121478) (lf 1044926379994693668) (lf 126458200121478) (lf 126458200121478)) (node (lf 16980517101) (lf 8707800059272789360708) (lf 16980517101) (lf 16980517101)) (lf 3375457)) (node (node (lf 160531382312964) (lf 1098987168514957382) (lf 160531382312964) (lf 160531382312964)) (node (lf 51133264076883) (lf 1098992666072973348) (lf 51133264076883) (lf 51133264076883)) (lf 13724936101522781798484) (lf 7822347321140702724136)) (node (node (lf 1433647) (lf 8560036922513145774088) (lf 1433647) (lf 1433647)) (node (lf 51133398212635) (lf 936846584397054000) (lf 51133398212635) (lf 51133398212635)) (lf 974959) (lf 131953610063926)) (node (node (lf 1531963) (lf 891794094777827348) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 1062977062656868400) (lf 7852564549) (lf 7852564549)) (lf 3309863) (lf 945830694914506760)))) (node (node (node (node (lf 4630814725) (lf 909808494965243924) (lf 4630814725) (lf 4630814725)) (node (lf 8389140541) (lf 7305757411287486660628) (lf 8389140541) (lf 8389140541)) (node (lf 16577781959) (lf 7748524324844804292664) (lf 16577781959) (lf 16577781959)) (lf 3440961)) (node (node (lf 712727) (lf 891810589130145842) (lf 712727) (lf 712727)) (node (lf 1941701) (lf 846774590507466788) (lf 1941701) (lf 1941701)) (node (lf 16040714415) (lf 1098987168514932806) (lf 16040714415) (lf 16040714415)) (lf 3285391)) (node (node (lf 1035927981531652230) (lf 1062963868517261392) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307530437) (lf 1062940778772693030) (lf 119311307530437) (lf 119311307530437)) (lf 7852597305) (lf 8855401021365870575662)) (node (node (lf 7583703081) (lf 7748515291257270468616) (lf 7583703081) (lf 7583703081)) (node (lf 794719) (lf 945859281344233520) (lf 794719) (lf 794719)) (lf 1056881) (lf 123159127523406))) (node (node (node (lf 73735) (lf 107764957872164) (lf 73735) (lf 73735)) (node (lf 11806492703664705601592) (lf 9002902902068126203924) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131957033566376) (lf 9002947957855609290808) (lf 131957033566376) (lf 131957033566376)) (lf 3342663)) (node (node (lf 221195) (lf 1044936275599810616) (lf 221195) (lf 221195)) (node (lf 62128917192783) (lf 882808885621522468) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347177) (lf 972891874896052304) (lf 141303419347177) (lf 141303419347177)) (lf 3219847)) (node (node (lf 57728185999397) (lf 1099005865245966440) (lf 57728185999397) (lf 57728185999397)) (node (lf 1761367) (lf 936839988132839462) (lf 1761367) (lf 1761367)) (lf 16846315707) (lf 131954281152576)) (node (node (lf 93694038668630720082395158) (lf 8707836055084459556872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622460577) (lf 108857825738800) (lf 123709622460577) (lf 123709622460577)) (lf 3252619) (lf 138554572243056))) (node (node (node (lf 13892968591) (lf 909818390569893926) (lf 13892968591) (lf 13892968591)) (node (lf 15369674949) (lf 8707836061681529323540) (lf 15369674949) (lf 15369674949)) (node (lf 13429788193594314408036) (lf 7674755365147364638780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3195219)) (node (node (lf 1319063) (lf 1062957277017636932) (lf 1319063) (lf 1319063)) (node (lf 120410953392339) (lf 1062958370958917668) (lf 120410953392339) (lf 120410953392339)) (lf 16443662515) (lf 100066832859176)) (node (node (lf 1400875) (lf 936823494652755976) (lf 1400875) (lf 1400875)) (node (lf 6510288981) (lf 882798991627550762) (lf 6510288981) (lf 6510288981)) (lf 141304224719085) (lf 131955757547606)) (node (node (lf 4362543159) (lf 1098959680723779604) (lf 4362543159) (lf 4362543159)) (node (lf 1925351) (lf 972892974139195440) (lf 1925351) (lf 1925351)) (lf 3473695) (lf 801715506838388744))) (node (node (node (lf 14161191059) (lf 108858027065392) (lf 14161191059) (lf 14161191059)) (node (lf 1486246156383641610) (lf 909820588183601188) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2072813) (lf 9002956971651933814852) (lf 2072813) (lf 2072813)) (lf 3490145)) (node (node (lf 160535408844804) (lf 972888576562495562) (lf 160535408844804) (lf 160535408844804)) (node (lf 51132995625029) (lf 1098993765584617508) (lf 51132995625029) (lf 51132995625029)) (lf 138554908754148) (lf 1425454)) (node (node (lf 91277957943850287122137102) (lf 882780298319101960) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1126021967331868874) (lf 1098976173398310960) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 2105595) (lf 105565599039546)) (node (node (lf 103916399648923) (lf 972858889278455828) (lf 103916399648923) (lf 103916399648923)) (node (lf 16443580645) (lf 882803389674061874) (lf 16443580645) (lf 16443580645)) (lf 3457327) (lf 74773166784520))))) (node (node (node (node (node (lf 90119) (lf 1098983321566609416) (lf 90119) (lf 90119)) (node (lf 138001260109979) (lf 7231952420594004721684) (lf 138001260109979) (lf 138001260109979)) (node (lf 1099008067021611204) (lf 9002947954557074407474) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3359031)) (node (node (lf 14161436819) (lf 118760074313776) (lf 14161436819) (lf 14161436819)) (node (lf 15772377291) (lf 103358119936036) (lf 15772377291) (lf 15772377291)) (node (lf 7584210991) (lf 8707908145663846449220) (lf 7584210991) (lf 7584210991)) (lf 3260771)) (node (node (lf 100617059377319) (lf 1062960569982378058) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135158293) (lf 129749620588580) (lf 64327135158293) (lf 64327135158293)) (lf 974935) (lf 100067235512366)) (node (node (lf 1071961176664260774) (lf 74772965097480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057755) (lf 936849882931986480) (lf 68725987057755) (lf 68725987057755)) (lf 2056431) (lf 119859653066816))) (node (node (node (lf 9597689991) (lf 81370236551188) (lf 9597689991) (lf 9597689991)) (node (lf 138551351550138) (lf 8560136008302017871892) (lf 138551351550138) (lf 138551351550138)) (node (lf 7584161895) (lf 7674755362948341383224) (lf 7584161895) (lf 7584161895)) (lf 3178821)) (node (node (lf 14429905047) (lf 1044932977064927282) (lf 14429905047) (lf 14429905047)) (node (lf 100949364644900102929465358) (lf 846777889042399268) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 9002947967751213940810) (lf 62129722695761) (lf 62129722695761)) (lf 3178869)) (node (node (lf 57727112241189) (lf 1044950569250971730) (lf 57727112241189) (lf 57727112241189)) (node (lf 134704470319253) (lf 828753597075750950) (lf 134704470319253) (lf 134704470319253)) (lf 13872528069060857626680) (lf 116560447045686)) (node (node (lf 102816619585683) (lf 7748542312855034740744) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827035) (lf 891820483057057840) (lf 1827035) (lf 1827035)) (lf 8657838145) (lf 123159530176596))) (node (node (node (lf 11275411590) (lf 115455096930340) (lf 11275411590) (lf 11275411590)) (node (lf 141300197728417) (lf 8707773011286746021908) (lf 141300197728417) (lf 141300197728417)) (node (lf 7181262891) (lf 8560262128882793775160) (lf 7181262891) (lf 7181262891)) (lf 3342667)) (node (node (lf 14698373275) (lf 909834889686761540) (lf 14698373275) (lf 14698373275)) (node (lf 15101206735) (lf 909834881834975268) (lf 15101206735) (lf 15101206735)) (node (lf 1153054011731837136) (lf 1098992666073071696) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3506559)) (node (node (lf 57728185999369) (lf 6936642379230459625480) (lf 57728185999369) (lf 57728185999369)) (node (lf 119311441748119) (lf 972868785151868966) (lf 119311441748119) (lf 119311441748119)) (lf 2072701) (lf 1835104)) (node (node (lf 135802102669491) (lf 81367081975828) (lf 135802102669491) (lf 135802102669491)) (node (lf 9445746397715736690848) (lf 972888576092618800) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3375377) (lf 9298122896727891165262))) (node (node (node (lf 149538950201352) (lf 1098969576328912934) (lf 149538950201352) (lf 149538950201352)) (node (lf 1468229559387742214) (lf 9003074038853966594068) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 139104396091627) (lf 8707755023276515573828) (lf 139104396091627) (lf 139104396091627)) (lf 3473751)) (node (node (lf 1564827) (lf 936857580520210502) (lf 1564827) (lf 1564827)) (node (lf 133605361377491) (lf 1062960569982205988) (lf 133605361377491) (lf 133605361377491)) (lf 16309182643) (lf 113260972589096)) (node (node (lf 15772115115) (lf 1062924286098178056) (lf 15772115115) (lf 15772115115)) (node (lf 123159866687700) (lf 7969930282029413957674) (lf 123159866687700) (lf 123159866687700)) (lf 1153060609606910140) (lf 138553498501216)) (node (node (lf 532537) (lf 747678908178284564) (lf 532537) (lf 532537)) (node (lf 7315726437) (lf 118753430536240) (lf 7315726437) (lf 7315726437)) (lf 3227941) (lf 891817738707189768)))) (node (node (node (node (lf 1204359) (lf 747678908379611156) (lf 1204359) (lf 1204359)) (node (lf 9224227824150620029082) (lf 7748461254658811691028) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912794663) (lf 7748515317645549535288) (lf 6912794663) (lf 6912794663)) (lf 3522871)) (node (node (lf 696341) (lf 129755190755376) (lf 696341) (lf 696341)) (node (lf 1712331) (lf 114354578391076) (lf 1712331) (lf 1712331)) (node (lf 16175194343) (lf 7748569368537659473990) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 127005875314855) (lf 972891875097378896) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327403610181) (lf 828753594659766310) (lf 64327403610181) (lf 64327403610181)) (lf 16577781975) (lf 7600923345159537033262)) (node (node (lf 3288719401) (lf 7231952413996934955016) (lf 3288719401) (lf 3288719401)) (node (lf 8389369947) (lf 1044936275599491120) (lf 8389369947) (lf 8389369947)) (lf 1958111) (lf 7896134310629814681664))) (node (node (node (lf 11208351879) (lf 1098983322371915796) (lf 11208351879) (lf 11208351879)) (node (lf 516151) (lf 882786896999645204) (lf 516151) (lf 516151)) (node (lf 132506789404841) (lf 8707773031077955321912) (lf 132506789404841) (lf 132506789404841)) (lf 3293509)) (node (node (lf 5972860937) (lf 882806688410271800) (lf 5972860937) (lf 5972860937)) (node (lf 131405532684431) (lf 936849882931986468) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279995991999184976) (lf 8707836091368343273546) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3252619)) (node (node (lf 31338833174537) (lf 1044953867785855064) (lf 31338833174537) (lf 31338833174537)) (node (lf 134704470204565) (lf 882796792604295206) (lf 134704470204565) (lf 134704470204565)) (lf 2056315) (lf 1523770)) (node (node (lf 102266796662930) (lf 9002920909869565952008) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555800657) (lf 972885277557686320) (lf 53332555800657) (lf 53332555800657)) (lf 17248952545) (lf 131955757547606))) (node (node (node (lf 5033517067) (lf 127556167467044) (lf 5033517067) (lf 5033517067)) (node (lf 1153027620231119008) (lf 936830092528189460) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 1098979471933538360) (lf 16040943787) (lf 16040943787)) (lf 3178833)) (node (node (lf 1279072875734843412) (lf 945863680263340100) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 131956429430990) (lf 107758314094628) (lf 131956429430990) (lf 131956429430990)) (node (lf 8255348851) (lf 9002984000946279481426) (lf 8255348851) (lf 8255348851)) (lf 102265856147496)) (node (node (lf 128105521160329) (lf 8707529810309797806088) (lf 128105521160329) (lf 128105521160329)) (node (lf 9076798002144061571222) (lf 846770192460939306) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727329235005) (lf 119860592590926)) (node (node (lf 135801968418983) (lf 891794094777729044) (lf 135801968418983) (lf 135801968418983)) (node (lf 876647) (lf 1098989367538040880) (lf 876647) (lf 876647)) (lf 3375385) (lf 107764958093380))) (node (node (node (lf 1204243) (lf 936842187357421610) (lf 1204243) (lf 1204243)) (node (lf 126458200178887) (lf 936839987327189028) (lf 126458200178887) (lf 126458200178887)) (node (lf 16175177957) (lf 9002920942854914785348) (lf 16175177957) (lf 16175177957)) (lf 3277149)) (node (node (lf 8191210140627507527822) (lf 1044943972181205062) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1089990970819895442) (lf 114355383959588) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 68727329415253) (lf 123156577386536)) (node (node (lf 1941675) (lf 7231871349203642138632) (lf 1941675) (lf 1941675)) (node (lf 1794139) (lf 972870984175124522) (lf 1794139) (lf 1794139)) (lf 1056879) (lf 113261912113206)) (node (node (lf 12886417590) (lf 828743699055116308) (lf 12886417590) (lf 12886417590)) (node (lf 7852630117) (lf 127550328897584) (lf 7852630117) (lf 7852630117)) (lf 3162407) (lf 936853734980976648)))) (node (node (node (node (lf 4630585349) (lf 882810540257738772) (lf 4630585349) (lf 4630585349)) (node (lf 4362575931) (lf 8707691946493453205524) (lf 4362575931) (lf 4362575931)) (node (lf 15638257831) (lf 9002893914660080746552) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 1736853) (lf 882810542271004722) (lf 1736853) (lf 1736853)) (node (lf 15906513093) (lf 127550328537124) (lf 15906513093) (lf 15906513093)) (node (lf 16040943791) (lf 972886377337913414) (lf 16040943791) (lf 16040943791)) (lf 3260781)) (node (node (lf 1035927981531660455) (lf 1044949475577888848) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 51132995510293) (lf 936839987327270950) (lf 51132995510293) (lf 51132995510293)) (lf 7986913385) (lf 117659421818926)) (node (node (lf 7583703087) (lf 8560117987306438590472) (lf 7583703087) (lf 7583703087)) (node (lf 8389369941) (lf 891816085010481200) (lf 8389369941) (lf 8389369941)) (lf 1056893) (lf 116562057658446))) (node (node (node (lf 13356032135) (lf 97862910623780) (lf 13356032135) (lf 13356032135)) (node (lf 1564855) (lf 7674737328758622568468) (lf 1564855) (lf 1564855)) (node (lf 1080992019110461608) (lf 936849883737489464) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227975)) (node (node (lf 1261056277933637640) (lf 936849883938816056) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8781650092566125265038) (lf 1044936275599491108) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 945870277131780176) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3506553)) (node (node (lf 26940786647049) (lf 129749620613212) (lf 26940786647049) (lf 26940786647049)) (node (lf 9002984002601856041108) (lf 9002920926362240368678) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16980599003) (lf 138550948364346)) (node (node (lf 1089973376620322962) (lf 8707809033486695284744) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 12987084341976450695248) (lf 1098986069003108400) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3187075) (lf 138553095848026))) (node (node (node (lf 5301985295) (lf 860288695038050342) (lf 5301985295) (lf 5301985295)) (node (lf 178127595151364) (lf 945837291782946836) (lf 178127595151364) (lf 178127595151364)) (node (lf 9224444023324234301610) (lf 7674728343549600366652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293521)) (node (node (lf 778263) (lf 122608700588100) (lf 778263) (lf 778263)) (node (lf 12470512451469814947858) (lf 936857579513495588) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577896691) (lf 1062968266563747928) (lf 16577896691) (lf 16577896691)) (lf 123156577386536)) (node (node (lf 1044936279962468488) (lf 828737101985251336) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6510288983) (lf 7453313361573549899818) (lf 6510288983) (lf 6510288983)) (lf 114852675792889672121417788) (lf 123159530176596)) (node (node (lf 9076653869361651826838) (lf 972858889278357524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 1044949469739221040) (lf 1892581) (lf 1892581)) (lf 3490077) (lf 747672311309844488))) (node (node (node (lf 10134659219) (lf 105015708942384) (lf 10134659219) (lf 10134659219)) (node (lf 1663051) (lf 1062940778772611108) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 7969939303522319876164) (lf 1974509) (lf 1974509)) (lf 3408225)) (node (node (lf 160535408869413) (lf 936859785985917002) (lf 160535408869413) (lf 160535408869413)) (node (lf 48933972369477) (lf 972892974139195428) (lf 48933972369477) (lf 48933972369477)) (lf 139104664576213) (lf 8855392010868080934952)) (node (node (lf 26941189349415) (lf 7969759126551875895304) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003407855819) (lf 972875381952888880) (lf 138003407855819) (lf 138003407855819)) (lf 974943) (lf 8265105215404137693238)) (node (node (lf 67623924949019) (lf 909808493555744788) (lf 67623924949019) (lf 67623924949019)) (node (lf 7852564517) (lf 1099005860212703280) (lf 7852564517) (lf 7852564517)) (lf 3162411) (lf 972882532000006152)))) (node (node (node (node (lf 1105927) (lf 936830092729516052) (lf 1105927) (lf 1105927)) (node (lf 12953559227) (lf 7453331363877431509012) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 7969885253729721565240) (lf 16577781927) (lf 16577781927)) (lf 3473729)) (node (node (lf 12282159251) (lf 909832140035276850) (lf 12282159251) (lf 12282159251)) (node (lf 129756332376260) (lf 882803388063301668) (lf 129756332376260) (lf 129756332376260)) (node (lf 8855513644349823500462) (lf 9003074066341757288518) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3375473)) (node (node (lf 1384489) (lf 1098992671106433104) (lf 1384489) (lf 1384489)) (node (lf 134704738771155) (lf 9002812839971183280166) (lf 134704738771155) (lf 134704738771155)) (lf 7852466233) (lf 9298239972726016966702)) (node (node (lf 7583834161) (lf 7969876220142187741192) (lf 7583834161) (lf 7583834161)) (node (lf 778331) (lf 972880879511109680) (lf 778331) (lf 778331)) (lf 1056865) (lf 131955220676686))) (node (node (node (lf 73733) (lf 107758515421220) (lf 73733) (lf 73733)) (node (lf 11806492703664705601584) (lf 7674755343157132083220) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925227) (lf 7969939296925250109496) (lf 1925227) (lf 1925227)) (lf 3162443)) (node (node (lf 483355) (lf 1098979471933562936) (lf 483355) (lf 483355)) (node (lf 6510223439) (lf 936852081955274788) (lf 6510223439) (lf 6510223439)) (node (lf 132507057856721) (lf 8560262142076933308496) (lf 132507057856721) (lf 132507057856721)) (lf 3391869)) (node (node (lf 57727112224777) (lf 1099005860212703327) (lf 57727112224777) (lf 57727112224777)) (node (lf 48934106587207) (lf 8560226090190170095654) (lf 48934106587207) (lf 48934106587207)) (lf 16846250203) (lf 138551351017536)) (node (node (lf 93696104730989123407855638) (lf 1062924286098636808) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1153045214564909264) (lf 1044943972181000240) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3285391) (lf 8043735292514105196622))) (node (node (node (lf 113261375774854) (lf 936839988334166054) (lf 113261375774854) (lf 113261375774854)) (node (lf 15302557893) (lf 9002983966861419020308) (lf 15302557893) (lf 15302557893)) (node (lf 1639371844329750628) (lf 7969930291925018607676) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3227987)) (node (node (lf 1319055) (lf 1062957271447494724) (lf 1319055) (lf 1319055)) (node (lf 133605092925651) (lf 1098987168514752548) (lf 133605092925651) (lf 133605092925651)) (lf 16577880275) (lf 7896026211044618059816)) (node (node (lf 1342130966160039946) (lf 945830694041714696) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 729173) (lf 8707746001783609655338) (lf 729173) (lf 729173)) (lf 141304224719037) (lf 123159932829786)) (node (node (lf 4362543159) (lf 6789149498030877360148) (lf 4362543159) (lf 4362543159)) (node (lf 1990887) (lf 115454895603760) (lf 1990887) (lf 1990887)) (lf 3490079) (lf 860288693024784392))) (node (node (node (lf 12013723795) (lf 111057050353712) (lf 12013723795) (lf 12013723795)) (node (lf 1486246157188947978) (lf 936842186350477348) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1957999) (lf 972885277826285636) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 1368103) (lf 111057050501194) (lf 1368103) (lf 1368103)) (node (lf 64327672045651) (lf 118753430536228) (lf 64327672045651) (lf 64327672045651)) (lf 138554908754132) (lf 123156980039726)) (node (node (lf 91277957943849737030778894) (lf 891787497708060680) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 999919527894007962) (lf 846777889042399280) (lf 999919527894007962) (lf 999919527894007962)) (lf 2105591) (lf 123157785346106)) (node (node (lf 138001394393267) (lf 81370034864148) (lf 138001394393267) (lf 138001394393267)) (node (lf 15638241477) (lf 8707746006181656166450) (lf 15638241477) (lf 15638241477)) (lf 3506479) (lf 1044940126038065160))))))
set_option maxRecDepth 524288 in
private def p23011 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9c1be42b387560aca158c3ab05610ade1d582b683a708dc0e941d7846e075a0ecc23703b1084e11a8212841b08d4106420b846a082a1a9c3a906a50d461d48350869f0ea41a741d1846e07420eac23703a90d2e1d4834a869b0ea41a6424b8466092a124c23304910e161d3838487030e9c1c0437f874e0dfa1c1c3a707050f061d283c0877f0e941df43c5874a0f12690c3a91a4134ae11b8d2a9b8f0ff46de4dc587fa13f235ac0b50ba319e420dc6b50ba1062608a811b083606226e1c07d0129370600d82589b7f0f7c27e46698cfe19a2305c6b50c1536f624984c28307164c0c180ee9b4b016400846dd8dba0be4189830f1455295610b8da48dbb1b74183830314591b7652a831b18ed07860f081e503ba1b720f0c76b03c21b8a6d2c3931b4936ee10b80bf019d36e61838c789b2b365456589cd06022b3a1dcc39d077136de20b84389b6b123c24683e29b6719e4359c6b50d6536c620b84349b5f00ac0214dad9466320c17d8c7c9b57298c642830519a536a62bf85850ac5369e273808705d936961ce85a7076a352c11f4da388aa0f8a107c235041d368603e82ee9b3f003c0214d9d8056046a6cdc41f0836164a6ccc07d05d9365e29c820e9b2b36544ea82fd13b1365618b830515f135162d48d449b2710541394d91882e045a0bec05302f9084611a8210831708e40c54d8f830e363624d849707c5093e2d9824e9b170fac12c472383c6079c3914d89846a136426e82129b0f08d426c84dd0419058602781609b0b13fc26d833284b70fc412d462f8ce618ba6c1c3d907b61512281c4210a0536061ad83b49aff16b42b34d7d8586014c6bdc67b0b971a8c2e580689af316cc078824c9aef121c118819700a605ea6bac5ad049935ce2cd823c9ae30e742d182c3076d35be1f882569adb0fbc00a80fc9ad717dc2f143c78b660f1a0afc04f02bd180635d8600878f0e9407883c69ad335a41fb83f3191135a656983ef15a929b609b812b14d9359e5448125162506fe11781be848308ac1204d65802e095a6b1c1c30a0506ae0088ce5035607522fcc6c50bf103361ce83b7019a358633b85d58d8217526afc3611a1d357629a853307c5356e5478b17024a26026acc233049d355e1fe84349aab14dc2b342b58756017415a4d538a760b8c1c04d4b8c4219f633f867c9a8b12342c943c3874a0f0a699c3a7046a150c2c94d2989ce021c0d94bfb87aa2fec2314d2787da03ea34ac40f004a099a2e1c0c3002116f624984c68b730f942dc8c4707fe2acc608801d01fa17ac2e1862f0b72311c1ff8c11156600741fe8c4b07ca349a2dcc5b913262acc09f8d531a9630ac1f28d550806312422080f90bce16f434a8d331a521172699cd55080631246998d45189535562dc8993156604fc6a983e501f616e44c98c111aa60f9469a4d53802a2aca6a8c5a90ac5352e2dc89931a66312c1f28d4b1822100c5598c49027e0a346228c350a96129c07c84611a9b34ec2f34d4b9a9a18bc2e185eb0b72264c1f28d4b1565353e29b85629a9b0f9412b4d4b827e03e26a3c5bd0d2a117a698c5b70c4d34be1ea8bfb8d221aec34145bf8952117a2dccd33189616e4559801117f634bc2df4bfb89a2134c61f808717f516fe5598d47142200646998c4b07ca03ec2f485bf0d5234c46088403189231146a4c54b063213d26a3cab31a66312c2dc8d311822004403d8bfb09a60f942018c491a9203dc03e8c3f1a8e0bfc6224d499a5e2aca6a3c5e90b7e1aa427a8d458a9631126a1c4a71a83110422f4d31956600742dc8d3318960f940088d410c5e170c2f58d309a83349412d8a11060601f461f4d398886117a69bc54d08c116e669b802b164a0f945598127003a30442018c490b7203da69bcd371a722aca69fc25708c634f63158d3b8d5e1a5269cc02b164a0f9409380f89a6f2acc2dc847b189116e60158b25024e0f942dc468b8a9a13d22dcc5e50b721a2c0168c1f081634a42164d3387ca10145598c11003a34cc69ac5eb0b8618bc12b4d3395661014608801d07ca34c607c8d2f82722e2a696c5bf0d5213d2693cd2704b534ae28980a703a918fe31f86bb0c4d34a62548b8a9a4f0c546224d2587ea006c18d825a9a470fdc07e4d218a26029c1a74d1f81b20ed42ec86c50ce9347605b852b1a37174c33f86b69a330cb404b4d178592345624884c69a27037c06e818b0b16075a688c4930315343e117809b0a12070429586070d8a1ac2686c5370701342e20b814b1a130724232c0330235118623283cb08c1132e6828090898b13142c084ca9a0f11042314d0580f201dc07742b5893a0ad2681c239031115ae1d5849d057115a62b4857d0ad533e60018cf89a030eac15a463b8ce618ea319c6bb0c7d16de2db863294fb110c2208a7c8bef1aec2fb4cff8c6a190267ac44319e92d66221844116b119862df866099fb0004205826499f716e434546058b7e181231ac5b90c6933e6220827c99ef190c357865e8be317c435e860299eb1a442314cf38c7e1aec3484cf18d7a17c20c2c239030933be195825e8bdf1aec2f74ced80fa0c8404a4ceb8cf633a635185ca99cf0284052801099cb028c04f8010849b08cc1264503806e046a11fc22b047d13fe28183db09fd314625684ab18a1338e03d8ce189ba06ca66fc07b00213376017803301dd) (ReplayFast.packedGroup 6 0x54009880a8c1b385c3064edd89a20b5a76dc3f701f53b661d1805701b13b5e33185ea9dab08dc11c8ed3884200dc08e4ed187e603f4767cd4d1a0d3b3620582609d970d0c764c02d04e93b1e027844704fd3b1626d84fa88bb34ec22e4ec387e6117a760c3e70b7d3afe26e81b08e6f085c39b4ebd9a6a03ea75dc4db1d730ff42804eb7846e08cc0f74eb588163ace01182669b330d0c6cc4eb18686105413a4eaf89aa01d416b4ead8dfa06543a44eab864e370a754c4051d4f0ca412f4e33880a38ca42bc237046607bc39188569d4b1a1c2f44ea387fe097a6d0c4db1b41045611b823900560452259c48709653a161ac8e849d431ce410c872e9d3f181c30c4de78b4a067c6f34e9d9d360b0c160879c9d371e7c15f87b889cb1d2c10d872e85d30f7c13982e906a5138627284e08aaf14c42ab4e99803203d274bcd030316059408583e29d2b15fc1a84e938afe162c2614e5b80aa396c1dc4e91818e150c1c04e8f8b560f12746cdd904813a2e2d5847d0446159a744c51103b138a615f8e289d0f0e540684e85813a141c1a049c197ea270409b8b0a9d0704ec54b4e8187f2096273fce7f1d022adc09b8b8e9d03051409f8a849cff25ec4cb813912ad12be33c867b0d661a742958575095d39f673480108c1f183c3404e7b863e0d4a73cc50903c61492735c1e31cd539de05d83829ceb078c04d8e738a120702738c3590f5939be05383529cdb141c2934e6b81363812734c085010203ba702c59f06c23812733c5b11a2d399624e805d056d186e309861a8d3f137428045d19aee16942fc8619048110f634285d0887710ec1eb843c82230164088818a8b8f1a7c03440ab873a01ac2e38ce90b8a19ec05583b89cc70b741a74e61880213f272fc0210209394e24e8e528967065c2594e5d813e074272dc2a70c9219ea72cc0a706a1395e17883389b0316646c04e559b4a062a729c05d0315394606a806a9c9f0114726c00f012119361418e4c8bb7176c3264e4d8afa1604725c3831c9303946804e4783d63564722c57f0b0238fa721c11903ad390607283829c7b041c0c381850b1638f271fc107031638f607581d69c77108401b82749c1b087c7064e3982c636b602e8dac9c6f33ec3144159807603fc21281589ae735cc1da4ddd8a6e377271ac475098d38ce197825e9c6301ec0494e2f87b20f842804e2d8b6603c41e2423f847e0344715c5d70c4138a602a80689c4f37e412c4d138b5e344a707c5a908ea16f2706ce0f02c6093406d80df1c1938960d3801083f702fc10d81fa8d3f33a42ee45d18d3e12ca05cc3b90ba202e2711c57f0b0a159a710c5ab0a72159a70fc50b0b2513862708592891716c4126417b891605ea70eccfb0bc9386e2c0818a9c33188470bc67d0771385601680449c2738446f6c21b1bd938461ca8599076d383e0b1857d0b0208440728de49afb065c6be4e0d9bca161c10841fb8a6207ea705c5af07893826202825e9c0f1a2430d4e058772174405b4e0399f61a4a700c03b01fe05526ffc3f91bfb00741298dfb81f637e62f686309bef17e42e34df582ca115a6f9cce503ad37c623883e29bc7378c1a94def88ee13126f6c0bf072a37ae33b85d501a137a6161819f1ba9374e2428dd29bcf08fc6ec80688a7b14f406181ad042537960b18d029bc734a41094d819b020eda6f0c4170231377e16e837c9bbb0a0c1c1456f9a9a118a25bc0c70a860e0a258c4b70ade12c26edc5a5047d37662e686209baf169c11f4dd58b4e08fc6a583b69ba701541534dd187fa10e26e7c69d09691a9633e86a49b9b124c6814dad893a340a6c7c3ff082a10e26c5c6610c5936062ab8d738d1219da6b3cd7119d601aa6afc133152d093e119824e9a93009c01480ee9a8b03642bd4d238b32347e1ca83b49a2711dc2de4d0f8926061a30ac6150d0129b604384e703691b1e0078094830708e40c141ab846e06aa362c39d1a3d1b0e11c8d8e8d831b746d646bf94da359a35ec59f1b011aee0f18d0e8d5f0fbc6a446a983c6357a351c0171b151a8629a8d4482fb08c40be467f845635ca0afc44702bd19ce2d884c68c97038468946258032348a0bdc23102f50ede1ce83b6838308bc0e041bd845e06f20fcc22d03f105fe118817e82f308c40bc423d845608f2153c3a3054d176e31285da8c47189431146158c4a1852307c6250c1d036633f80d88baf19fc2eb46178cfe192a2e6c67f0b99174e33f85d2801b185c00645ed8c2e17b22e0c6730b8119c633986708caf19cc32b46638ce6198a34ec6a30d41192635186488bfb1a8c2fe46898d821afa309c6c10c251a1636286848b8b1b142e246118d8a1842303c6c50c0d1a1e34e86a88cdf1a74337466d8d5e19b2329c6af0ca5190e35786428ca31af432845e18d7617822dac6bb0b69196e35d865a8af71b1c2bd46858d8615ea1eac68707a91a0e34283d48bc31a0c1ea45df8d120f5206cc5df01b117762ee80d88bb7178406c45d98bb603622e2c5d901b100362e2800c8b83170400645bb8b7600322dac5b50019372e1f780fc83f708b40fd434187420d021dac39d07690ec61ce83b087670e741d94d0d874e3432127c0f1049d365e11a8d969ac710846b14dc98b4e09020b0c44702c1354e1d38d529a2308e46884cef87fe33ba0c3c239030d0ae61d582b886fb)) (q (ReplayFast.packedGroup 6 0x5dc081489b86c239c244bc3eb027237f235ec44106eb0fc41ba4391873a0e4427886bd1b66149a449ce370859223e331835905ad222e0128102910f14dc1be487987ce171c43ace1d01f121c62a3846090db102c011826490d7103472f485785ae0cf41b4483d8a2639ba41ccd8b04b120ae09080f890470074740468b87ee134c07d81a30c02178a080c68b0bc603ec1e683c9034617c4080468b8bde1804345480b80ea202a40bc3f9003a03f2401c3f9003a200a405c4d505b1201e76c857a9007389c07e47ef8886118a3f3c5a10a4e09043ecc6230d711f461b882d88f9f1054765468b82020f440d145c98bde040a1bac2591a7a117a11bc3fb117506de18384d10d15045630585c8809b215c77687cf009a3bc43e883ed036e045475e8896822b06dc02688750f9e045477887d107da0a5c14680f91152227c2f384a90882351a0dbc7cf022a0134778801d0532225a08ac04d10ae1f6477887d107da04540db801501f2178c2f285b719f61faa0dbc7e71de21f441f68375003206dc3f7863d0bda03da0dbc04d10ae08dc11c88a9100620ac01581b707be04721bac7d10fce045477883ed01f217ac2f2862f19f6095c1ba47eb8816008c21682c104c91f9e02688570f9e1fac77287e7100e110c40548078fa2013442b8ed50fbe201a405ceed10d51fae02688571daa1fac403ceed11351ffe07b87fb9a9a117a3f5c04d0fa2215c3f387df08823bb444f47e790ae01343ecceed1141013677887d107da1fac02682990526045420587cf01f2178c2f385e51a7633ec3ec85c711ee24442208d070bc2152c26a891f12161f8e202832304bd1f6677887eb0fa20fb43e780f90bca33ec08a804d05320a74128891b06eb0dd44054115809a0a4c14c829d0fd63bc43e883ed10ae3b5447888e511c6129c220845f0d3617b407c811f027e04543f347cf8fa23bc442b811f027204fc3ec45c7881616fe253842c86eb102c114404d8fd63bc43e883ed10ae3b543fd88c3081601343f18115023e21e407c85e70bca34ec67d85bf0536232c114c4ad085901363e888571daa230c20587cf1de20fb4114813f004603e42f185e70bca16dc3198d3b19f6099c132842d0582027402a88cb05360a3c46e85bf118e234c2e3844106ea013413f47fb8fd63bc43e883ed0ff604fc6fd88708ff71fac77887d107da215c3fd80f9023e04e43ecc1150fb11fee77887d107da34d23f5cef1002a00743e883ed10ae1fac3f7863d0bda03dc08f8115053a1f8a3f7c8570fa23bc400a8ee7003a000476a829d11860a5414d88c70ffe232a3f5c8570fa23bc400a8ee7003a0fb411b82390fd604540158eef023e047407b83d70bca201c67d880b0ff621e23f5cef1002a00743e888571daa1f8c3f3880305320a4c3f788130fd5201e778801d0bce34ec40385bf9de21f441f688dd0b7e110c220886c900f179467d85e30b6e1f44778813910ae005477383ed05320a4c77088570fa23bc400a8ee700023b54478891b120a1ffe15182648fa31f444038939102e3bc41f988570ffe045408f80f70bce34ec2318547046e08e4015811d0812178c2f083df07ae3bb445284d309fa24f2403c8071de21f4400e829d11b1201e42b87ff022a047c3e88ef101ea17ac317883d053a20e23ffc7d10ffe20f440388d910e218c42f688231de1201e12887d1100d20f677887d1107a0fcc14e893890e33bc400a82569073095c46c4823802a3be407c4817888611044388ee51201201e403888a90270a8c67c8cff19f9202e43c829d111d201e3e888d90ffe0a6403289168ff70f9c21684a910ee148428e88871d4e224a3fbc40b08591fce01580448fbf0f9c20584a7085a380c22f427d99fe09f23e8c857046e08e46c8814b0fa23bf441c47d19dfe215c11b82391b22052c0a687f307f20fdc3ef88170fa2204c417884f0166208a3efc8571dfe08dc11c8d910fe61f7c1f983f9029a02b43f1829d10051f7e11b82391b22052c0a687fb0fbd1fce11b8857047236440a68eff0fee047c3f980fa8fef006440587d08fe71fcc77f8857046e08e46c8814b029a17ac31788ad0fbe1f44403801904ae1f8c42780b10fed22d626d82ec909f0ff475347fb846e08e46c8814b109e1fea3f9ceff046e215c11c8d91023e1fcc40580fb0fe622b62f5862f1aca08dc42b82391b22052c77e87fb915a0a6445a47f39dfe215c11b82391b22047c0a687d1003203ec2f185eb0bd2196c31786871a4a1f8c1ff8f0704be0bcc18e87f30ff6134403984f5071e0b6245ac87700ca22d2783c23710ae08e46c8814d0fee052c28f87de9e0b152c7684f03898e10ca780c5ed01f53bfe11b88570472105c726811c9dfb08dc119872290db21b477288c69df7007408f83f91d7922ee25f8432909f08dc11c8d91029620e400e83f9023e204c42785eb01f5213e3178259062e22ea2efc63b0bbd20f642783ed07d620f2427c8d907f2213a2ecc60b0bb13be609b888a8c93192433341b7846a08dc03d81b69def02747368ef59a3602d2778c23704661c8c7784ead9d5a1ce2779c3e109f93bc60f788389ddf052408a4eed846a08dc11c8eeb836206bc1ef800f02393ba60b481729dcf3b5411b82390812102c08e802b0fcd3b9611a82391dc711540b44ee1895210b276fc0151a4d385e70e842c9017) (q (ReplayFast.packedGroup 6 0x2fc3984fdd815a29327edce5911353f661fe8fae9faf10641374fd587e6247a772c58b1f4e0d447238ee5006e05ec0a84771813a026c3b84fd39cde06aa7a0c58b1e8236d27e8c1c91cf70db41b5858b1e8239ec1a9831d080e36d27e7c3fb1f5d3c3e2c885870b1e160477f8faf07b2127a3bbc5090eed1ad6787861d1bf61acc35a47298a0e1ca27e6c21d0e053f262c885870b1e16047e44fcb806209ca7e4cd9b02393f1e199833b09b613f273dce7b06d539c61b08e708d6b13ac29440b583ce0d7c05a435d86ba0e4c35a4fc5859a38b27e1cfa90e2d39c624784910b160d541af8e711f4e1e9c16f8db48d8b0e2406086c49f8300ec05b4e8783c61be21dac395076a3a1a77acef50a553efe04786d49e833d041a94db383c636ca7dec58b1cde34ac0538ee51c8e0d4a4b8c971026e29ba7ddc2bf07713ee609b89728cff0f7c1f0849e8baf029c1b440b5811e08741cb867f0c3a188420d85d701693ea67d48db4814707540e980a302313ece2c3858b03523e967d981d89e833d041a84db39e7a36cc7d24fb788e6033a7d2c3610b3e3e927dac4730ac53ece0718212819f161c2c084f70ac502d606780b49f63104421a4faf882210ca24ac49909293ea61b18fa89f5b041c0aa4fab835207627d4c2df1f4f0d3c1a580a504e5391e27383e28c9707ac72381070c953e963068e6b02b23cb27d1c1df1e593e86623813915653e7e1f980f89e830b7c1b64b49826e2c02296c52d1e8115b667383508a5b04e40908b488a5314b42b685289e173c2c0a08e7e8aab13c42aa4f9d80be03ba1d8c3b11e5937ae6f583b281430d44050834a96772cec0bb8b669f37038c1a94f9981361ad27cbc0ff02a535ce6b985569e63079c7984f9386d63e4c1b64f95827204844ba42ab85563c840aa4f19863a0d4a59fcf19167d3e4e16e883c967f2bc40908b3e9e3304e478c4a75828a04ac09b8a749f233bd42934f8f8b3e0ee2237c46f059a13127c6c00f00bd1ad635a83b29f17029c0ec4e01811e1d626b0ce011cd50ed66b083b49f13023c3934f87805a0aca7c2c09b0b3a39ac05b84ad0ba61adc7964f8399d2019a050c0a105dd033606980cc936b26d40a2813912b906fe04d81be9f030e0c1be80c505d926d6578813713693dfe2cf860c9efb168c1dc4f7b82aa041c0f7815a8c1b39d41b0860c9ef3029408e4f778a12078c2954f75810603ba68dcd1b016d15262a486849ee70db416e836a9ee30cf41b54f6f881e09a27b6c0b71a36149a7b5c0a703ad3da600e80fa8b9317242f14f67801e01127b2c1b903dd222e207888a9ec7020c7a34f61843a19fa277c4ef0bc13d7e16e8e90819f034c067422d845a02fc2988f42817b02f42e04f5d8636200a7adc2731eb301640c24f578002095a7aac143025229d27a9c1e30e5531466288c3b095230e24a9c1410252254a7a8ce2d06d53d3e01483529e9b00dc08c496592a604b44b24f4b92c204ac5384e9f8b423a7a7a4c23d0fb214aa1c8c50907213d1e0fe81b49e8b0b741984f438a12026c6a24f41960204b45384f3f80ca2bd279ec59f06c20ee230bc6170d6d3cee2fa863b0d293ce600b8d3e85570aac01b82729e6f0d8c1374f3586b21a5274fce751d3e08f2799c6b507713cc61b08e198b4e38647874f2f9cd20bc2796c5090a553cae0168d929e5334c46b24f279b660ee2792c06f01213c8e0f3873c9e4300b41394f1f9126095a78ec2ab1dc93c6e206842c9e3304b45374f178b0e16042b347ff87e61ffa77bc3591ded3a5e6c68e969a7f0fc469f45bf87ce16fa1c8c5970721396e15f8e5a9dab020c76a4f15803203ea3e8c3010fa137061f58dc08b8f0f9c2e34f1387e2341a6a1c3e71a8517460cf85d08d53167c354491787f2245a783c14d1e0d3b662d88d589cdf028c76c486b8a2639ba099c13310d53c461908d989d1714e47454f0f8b4e08f2713c2c71c4d36861938da09e1b0fac6b24f0b9cfe04d40a189649e130fd412c4e598a263962783c3fd1b6d3bfe20884130b2516d62da85e301e90e461ad8390837f14240df4ef98f660afc3cd4ef1806a09c2777c2e707010ba600780a105d13bb6226828a9dcf053c0254ee5883209ca770c5910b160ea405283511dbf00c40774ed9821a075a741c141028e3a0a76ac0e901ce3af627081b49cdf39bc053831f06a13a9e1c483b49d0319b432f4e37811e1cea24ac49507c5389e1418e1d8c9a0f1406d80df0706381e2c38d009af7065c02982c31af635c22d9c0f10b660f0a6fdc5810b0e158a3e8c0730fa1373e19f8eae9ad71acc2934d47833a01aa69ac4dd09f934b6000825882bf18946b5815e99fb01c40d1493d9d4a03ea49cc13f1dbd247e00e8ebc9237070c0d8422987da04e41144917803a095a488c07b0121239615188e48207103401081330205242e18186a28bb7176c1534905829236ba480c371101523de26e807b036923c60e18ce284ab1984316825491cb0094207826491c70dc42a587b691bb18fc12d48d98882197c33086430c5a09fc001825a91a711041b88278919734b431648c7863a097a461c3e105e122ee22a828a915b13740da461f833e187a2a9ce070aa522a613783dd051505ee0ec81ee80af015c0bd43b19b660ec230fc5a5090a0b0430f8240914b35c4450c6a50969187e6e7861e913f) (ReplayFast.packedGroup 6 0x168c45045f586da3c641b545dd83ce141c7a445cf94ae0c0c51745c38b4a09022d3c5070eed12c65d7871d1525122e1a8889a876301c434543318d4a12c2155c5a70772352c6eb423185060aca043c087066d0726708861503f500e61aa8038807b00f40cf871283570afc3c041938e72064c37e4105804a041205ec09d1a3639b2031c59706c2347a01fc0dd078500e62b6889a801b00fc01c8def059a00343a3406181ba093201fc03f1d5a161c067403f9d5a11fc01f824f1af207ac10f8ffb0e2a177201fc00d076900f638981930e3d003601c803d035600e4198806103d6076c01e83ad0072162c01f803b02aa3f247f3803708ee39ec1a8800c80c30d8401c803d092206ac030859f077219ec67480630076056a031c067007e015402981e70e1d01861d68039007a12440ed803f007605540f781c9091e162c6f7847705563f441a885c3042a0eb4245403d807200f4198403f86c2167c1dc8e050cf603547c1403d9d5a076c0f5859f0072161c1b0803d00ca018c16183ad073a1c043958e9b0462026c05b86c50b9e1d842e282831ced00f601e83b10e5500f679e86790d66182c33a83610b3e0e740cb86f9045e026c7c2860d037e3cb47998061007a00fc08180710b8a02f42fa417b82f6067c38543b18b3e3584306433182b61fcc0a941ab857637ba067c22508fa35fa01cc331092210c406785810072092c112824f084a39c40d583b103c61c920d5c3310072033c127858b03550cc601c80cf049e0cc41dac6ff032e1d92198c5810072033c1258225043e08542cf836106621da41da87348663065c16186fb0ea61c0a0d5ce6f0e0a011400640cf9d5a162c01c80cf1cde10c42c581ab1b6906a604382ee82f706a43b640cf88223ab421880cf066205ec248858b06b20d7c2fe417b832617ea067cead092212ec21884b90b0e16040bd80cf077e0f142b180db109e0a7c7768d0d0ba7136c18f8500819f05ec756849109721c8c21286b50b0e16040c980cf042a159a0bdc17b00721c8c21285d282f71c8c212817a8d6b1dac35a87888c2f185c29147138f2a065c38945d38ed61e34284809b0b2e14ac2e986ba8bf70d641af85fa8ba703fc35b81510ba63f023a9c3951bd51c761fc891e8e1300947b74705882210c424684911f7906a60cb87048073076c0d48ff9097600e40f58e2d092212e41aa84251ffa0ec639287410e8e1d2c2cf82bf072a0ec235ac59f1e5a1e0435b867d1f7505ee0c98fcd02f5033e7a486b50a121c2201ccff903521c7401c83630ea605ac067417b83263d242848706819f10c425c814b0b1607bc053817b0d3e36d46fd8fb280733fe421884b90352052c1b4803902e636d40678fb28e3b3fe40d480f306da0dac3a9816b09221234218814b0822162c0f7871d014e3f2c7d588068ea73fe425c8173007310c401c471d83de029c41e8e4702f51c2e0c9870a8e2b0b1c716471185861d222fec7831f521e122fdc4910b163f0c38a415f82ee057a0d4c581035217ec25d83be8bf706a42d98eac8bbb1d4c04d872a835306a42edc4b91f9d16462c8819703261e4a2c8c711033e1c72198c4311ce106f61b0835f0f4d06a62c581a9082216040de843109223e9c19881eb0b22093410f85db04e63d022edc00f1dc236d417380c8866310440a78431091a12440f780a71dc906f60d4833103d606f42c8c58b01b60374121834f02e634a47f64331835203cc0dec58b0b22163c7878ce70ada0d3c13682af1cf906a60a7800c82ff01f419840bb94da23dc199403983de16042c8858f0b0e3bfc2c5844f1fbe0f8c0d48fed01c605ea006cff908ee3fe42488039098a0aec44d836b023e16442c7847f053206f410a815b02aa3fa40ed80ff0916087c0f582431fce1dc437e8fc90e8200f401f80610462003c01783a3012203bc7ea80bb019217742ed836f0bfa05fc223804f04fe191c046800c8917226c3a38e190e7106f601c815b1ff200e4262829906d6226c0ed8973091607ac06d87710dfa014c08f847f02e605540ae8fed01fe3f240d08d2902fe003c2fd80910c163f5419981bd1f1125ce01c81ef0b8705cc0aa8fdf1fde04342e1403980723fe421884bb0942226c1b5811f02d625cc0a88b3b1f6e01944de896112ee110c3ff4b3b8b1602440078db503563f224b9c03902d63fe425d849111360dac0a587411676019415f897712e605dc38c4fb793623f7461a4fab9f6e3eca01ccff9086212447eb85870b0205cc7ef8fab0916092c06d80dd01be052c10780391ffe36d27d5c1731fbe3fe421884bb11360dac2c58db51f563fd44c9806518693ffe0d680109f57052c0f78ce51f552cee59d86fc9f67089c7d981ee9ffb089478b4f539ea63fee0cb86fc9ff31bf40cb87489fef065c3de4ff583ce1ce27bac43108e213127a3c4410ffd37ae05f8dea9e83339c7a048078b22163c2c581d901de201c7a34d73872a35ca403c5910b1e01fc7ba47538e021d4c39587690e6a08c405f8597100d3fce67281d8900f14c428483a3100d3fc62d0823c9fdf3fb40e181549e9316847a443b5817e0ed27f6c58702d6083c7ef4feb82ee222a7eaca2d14ba3f544eb4fe992c226f47ea899e9fcf00cc7e44fe58e963f8e3a383870e892dc65a5817716e105ee0a5817a9fc30d7c1ac87a29fbf113c0b447318182)))) (q (q (ReplayFast.packedGroup 6 0x1314253881690f7100c1ff82bb11221314256881787460e7c1ce879f0f72389c3da43e58c4a0ffc201893b07ca012414989351206152c43386330d22341a312c6250092205c46d83fb11be23542a5887b07460e7425589750589205e312804911aa1a3c1ed8655052a237a347c83f119221ec32bc3a3073e0e7425682c50c9e195c319868f04f20f3c114465587460e7425388ab058a233c32786550b6e19bc7668831118a0c6418588191e222342312c049102e18926b7c3431ac60a7c141892a99fb0e8c1ce8fd6902f0f9449f86310bda205c67e4d63873e0e843d54cfd87460e741f2893f0c52194416284ad106924fe48b8253062a212a495c3a307421e62446c6370b6e190c313827b0006095a312c0490c4a22341fd892b07ca359440287d5003a35ba495c62d0cde24ac40287fd062a20c2495c6270b6e0f6c1f283a30742005c495893f061e0c5418d892d124a209c7888fbd11d924fe316866f127e20c40328888927f0194448488d9002019444646258c4a0122322c39f0f49189631283e507460e84022801f005a191412986270c5a16dc3378263106223b2322c045005a007c31283a307420c5449f86270b6e098c3228840927f245c4254933861e22fe18a892c90630e7c1ce88308c4b0f9445f801d1256245c31386310bda16dc49983fb125224fc7e78625105924fe1d183a1003e00b413188f2926722fc48b86270b6e0e8c1d08933003e00b413188ee92673bec021492b860624aa45fc8bf10a124ae12c8d8b11eb0e7c1d084d105a522fe1fd885291570e7c1d084d105fe22ac74082d291570e7c1ce854b05fe0e62322c01d073e0e74322825b0c5a19bc47688318a960e62322c31511d9012602488bf0c8a24fc4558143112919167db88e1009222fc322883107fe24ac058893291573edc470864510620e8c1ce829d1282129c1f382c50cb217b478a885490cf0e8c1cf844104f101260248fb3101101267ea864f0b6e3eec433893f029e0122433cfd50c9e16dc7dd86570d1e18047db88e10c8a20c476688f5053a250425383e710ce10b408f804890cf0f4420688670292140c6b181b919fa22aa766c3a307423b327eacfd51dce24fa7f4c13d1e293f9e6c58fd092570a744a083a3073e097c14982f3063a2424495844104f233dc7e8c39f074201cc16a4fc18c6619aa322c64512823edc14e88e08c8b3edc4708fd1127e0ffc7e0890904be0e8c1cf844104f2191433083a105e60c944958fdd9e4a0b527ebc4a705893f467db88e11f8224247e8864f1fab0e8c1ce82c5095a22527e8c3a3073e18cc13c8441053a25027e7c07d00213f362db8eb49f930e8c1ce879c9f8716bc1df4fc19f6e0a4c4704fbd8046098a7ddc3a30742007c016826311e93ede44a885507f23d240ce891e9e930e8c1ce8f489f67019444a41a389aa068a7d5c5ad04953ea617e880284ff110413f482b87f220aa1dbc5a3076d37c62358df08a5b00dc2964cdd99ba0472296c42104e5064629681909f4f143c1a84f95859a0f1a7c2c4e103613e0e3a584f10e85137e27184df0b253df6285859309c60d4a7b7c2ff15953dae1818af89e93245c7a482c49e9f364c20a8fcb006e34427a6c41702353d26329862a9e83136426b85929e5b052c6db4f1987f610ca787c50706b214aa2e1c19f0b8537262d18dc89dcb16741618dc90cf219ec359869d0a4615d425a4dc985860ee2585c1e71b9129d65f68bf306122eda098ca75161604f40988a689dc310742c94ec19dfe10ca74dc41702a13a3671d818b093a3f5a732c2c71cc92ca60908135165139f63a48e7b85821d0273bce8d00d139c61ef85009cdb0ff421983df1d71391e5d58bd5062e27e24cbc3df08651c4e20a84328e1f265c389870e9c230f7c7e54df9862e2eb26f5c047004e00b415b4de78582379a53acb8f14ea2a12018c275006234026b0cbb117be0c144ff4d5f88fa15a268fc5870afa130a68dc5870afa131a643c42f0862357221bc415086d303e0a5843a96af110476048a58b4622920dbc3ef036d1db61fc876c8bfb11642fe41bf83c606fa174c50b05d12d4e2898f6a967f10847a6488f80e6223a59dc02d1e9d17ee2fd8f7c9637006c35e4b0b9636048c54b4a75824e2c3a52bcd3d04a5265e387830f0622280a4bbcb3f12ed1c6e547880317551ad636086dd06220bdc52d419195262fa40938b18831b1ad40c8871b031a1e2a0c8c19103361c32336c66d0c5525de5478bd7024e2c5a4bac6510d261182403cb8b188e05144c94705900e1c124b9c1e70dc525ae220844316ad259646c89c086bb023c1ae48d9931604fc54c480b862a0962403ca751f2a25923caca0714320c0c5074793827625aa3c2c8171bf2245a3a9c753027a048c4ba47538ea6265a3bbc13f024a2ca23b6c3f107d62c2a3b0c3ed07e60fe46434753824e25b239ac73506360c146214735982e0c1c607472b91b2202a38fc4d309e907860eb81e08e272fb418d89fc8e1f2edc5d7831313e51c1638789890e0a2552387c70f1abe29a2387c13f024a2c6a385c989027a2552382c13f024e25aa380c6870dff134427a46c5930a2c640928a928d6b1b2c37181950de11a964c28a93027e2fa2345c3610ddd18562208b5289cf275c0568ab28353139c0d4460d80323b422fec3f11ad10d9e1a183668bf7) (q (ReplayFast.packedGroup 6 0x235c14c858f0b06131a278c2a3067e1e62264c14d1b5d126e19f8eb488030fdc49e86fe87d301cc18383e589a20b621cdc5c901f108c62d884c281db37246a585c281c308e424d859281af36d4264404985760e842b880d7073e0e8c2bb804909d603841f2823101da1f0431483e903ce38b43c840ed8746038415d83e51c5a1e041cd84f101d90e6e1f28525057613c402485770ae216ac29b8e8f01b63bbc28084010ace079c1cd452589e20da411844f184620f9407083a307420d8c3cc4403882a09ba118c0e107460e7c3cd82bb07ca0f1c07083a310f613c406d840304620b743cb87a1016a1e02278c2bb07820f92118c2bb07ca21ec1e380e1009213ac2b983a30ae20e843c787c7043a0efc2d781e704621f12201c3810afa0efa1f4c08f06be3e421f2cfc901c30f9407082bb0c9908c611885531fe10a261fe84328463012427585770ae2129c2558230850713c415b40e185121edc1f4828901c20e7415d82830cb20b743d343e990fe0a2615d8289077e0d8c070839f1c4e1e92144ce271ac5038615d80e105120bcc1b483be873713ac10a8ff1077e18741aa8d6a855f0a0c14f428985e6012427f80e100920aec1cf839d07421f2c29b82f305063e0426d8658818f031c2a1820e81c303841f2423184821f6429240ed89fe0122070c231050603840728ddd1c4e03b41cd80491e820bcc0de84fb06da101420083fd11a20a2449842318b16038407582af06a60d447138f7281c30f9415d868f07ca03841188343055a1d7a118c2bb04610f961cf874484d70ff427d40e181c20aec1df87b681c30aec34780e1050609aa070c0490576038426d849484d7012420283fd04d60a24464840311b50a2614488671206210c2538f48851318cc31386410ca233f448b885084d701241fe8401120e195c49d40e18b1619141a782ad0f7d012615d80e104d60efc32982bb01c20fa413588690afe19541f2804907460a243cb4653857603841f4826b10d215fc32986558caa398a434c3a307421e641f2c26b1c4e0fa2173c0c500210a2645f830f1f7509ae1d1839d04d61e72143c28706f909ae1f480e107ca0aec434887f05ce1254444826b0a760f8c1448e4a9113125415882b7051203ac7d383e290ff0e841ce87ac90d30fa414182bb0cb20fa23dfc0e301d6381c1c2468f85063402322c34d069603ac2c582b687d30e7434783a1073e1eac32280e105760fa41a7865581ba0f02322c2bb01c215fc1df423d9c5608f21f4c7b701c20f9415d86450caa0efc1e0857f0b0203741d1839f07421eac3cd82df06a2340413583e88cab1edc0708049073e0aec1df85ab0ca9191607082bb01be0f021f4c28507c50386070839f073a0fa43d944f181d60d4a1f4c4f10c8a0aec3a880e10f7e0fa417983668f7f13c4322875f857619623a8c2b10566161c720465986fa0dfc2c38e4889e30e8c1ce80e10ea10fa6070839f073a1d7c07083a3073a1d4415d864507d213c468082b101ca0d0c1bf44f18c8a0fa42c38ddf01c20e743d343e987420e743d680e181c2358c32282bb1c3a24ac070c0490cb20aec1f283e90c8a0d8c07088690f7e13c468082b101be09ac1e285af086521a602483e507d219141b186590f7e3ebc2ed84110942124c21c800d10fe22441f7845b0a962222070c39b1d1e1efc06f80e110d2193c680486987460e7c3cd453b8a7614fc1f1465987d20d541b182bb1c5a19623c3c4911a0119662bb85710f06079c29586590d72188c03282408c8b0e841d1864505061e64322828307d20f9402483a30f0e24d443487bf0f2d21a61f482dd10d2249a3c3c645073a0e8c14187510c8a0a0c1d183630f2e0aec1cd83e501c20124278c3a309e21e82070ce8f0b5614dc0708fb51d8119161aa8d630f6e191415d8e2d07d20e7c3c381e7011e15dc06b85711de919161b1864490d30fa402488ab052a24ea3dfc935062a097c46d47b7873e0e743d9468f873e1eca32cc57701ae15c468e46558f4a13c43db464f89223eba314c3a3073e0e743e483630f7d142e209850b07c5100e253840287d30fa4314868f094e01241d1839d0c9e1954179831d124a23d4740865c8cab18a4329c3e504bd193e1f28fb300921a3c253854b106219bc34b84608c530124347862911aa012434786291156233c32783e9094e0e8c1ce8655058a0f7c32c8ecb0bda1f9449c883e8c9f01243478629094e0e8c1ce864f0ca62312327c3e504be0fa434784a700920e8c1ce82f3063a21a432782c48ca73b3431b865305890fa6024851b125a0124347862911a2129c1f4854b08b60a4c47e4835864a097a314c3e919fa1944314893e8d1f01247db868f11be20d418a8936906b0fa446f851b12620aec12986270b6e196c76688f511e635bc494468f9f6e20d414a868e906b0a540248d07106a0122446c3a3073e223245fc8bf11a13eee18588d49f6f0a7414989070caf224432b88529f670bcc12f48698b6e196c76688f511d120d61f483a3073a05bc41a82570c4e18a4319865112ea0b142568868906b0e8c1cf839d0006007413d88350c8212b4740c6510589341e47f8843062a200a4bac3a3073e013c223828090f716ac1df445b8882219c679845a902f219c7e088308c4b17b449c440387460e7443382c50ca219021f2c62507ca0ffc201887b0576) (ReplayFast.packedGroup 6 0x2e2c559812116491a9e6a9828a87cb0fdc20086ff000a1a9c32d829307ca0dc46504f7d955e2e1c0908b22997732ec1928a529eeb134c5fd4f69825204d45374f6189c206ca341c40f0d053d56228828a86f70dec0734f4b8aa211827a4caf315de154455f4e9f8f420afc3dd4d2f87de152c67a43838a760e0a34bc3ef0a961a5c6ed468388820fbc2688d2f1a810f561f7844106e2134434183d50c86198474f4deb87fe3d246f5828d0572016c0234f4989223ec274ac1370e39352e1e083bf01ba3a52585cf3d1a962c2a781c57f0b16104c7814f438a1615b2143c2dd050d10de1fd84368aab0e5c2aa4a5b806600bc0774a2b827e37fa4cbc31b1bfd1dce0f187728b9f173c4cb8a5b062a28aa4cbc2fd05fe28ca2e7c5cf14c5139e2738997016602bc4e4499792ae02c44a144e789ce258226cc4fb132e135c26c84bb0982164a4cbc99709f50e961f980f6806b0e9401a4419874a106270fc3a51c3d3d061d28f849e170e947ce4449874a11221bbc3a506ed21a61d2886881c30e940704eff874a3df275ec3a51d793b061d28ec089bf0e9426f4e83874a3d0266ec3a519b939a61d28efe89c30e942704dbb874a39a26a4c3a51a91060e1d281828d430e943504d9b874a366a682c3a51a09164e1d2859281df0e94077470b83b63a0c785870a8aab165c2aa423d842e08f46dd4f2f874a137c79744cb874a132a1d5c4ab074d0e961d283aa9e7700ac0a68de09e7335346a0443587be10d2799c5e519f61fda21ac3db08693bd623484c69de71b4c777c1990e713b8617b8dfe9dbf005409d84008e031c042f143a7826e358a1d2c3a5074e1d1c1c487449d4f0ff479648c391860a2a74fc27f1c6b002c1f2471f87ee1c7a6f8c54709fd035e7ba8db501ae131c2178df0936316a471a475f8ebe26c2740c3590f31045673a811500d1398e0a9804a91970fd418a854b1196096a725c3fd1a6933d6763863319e9392632486589c8316bc16683be806b00d476f46ed80b600421c3c3870dd9359e1618d668bbf0c9c75d42658bbe099216cc07305b138ae5668961002e2c0c35e8ae29c53026c7994e1f87c61a842194e1d9e76041220cc4191dc1376e2a5846081d335042308c6f0a9631aa073c0e701d120e61858dda90570bf441c4195890e0652060c21d0181160e09085828eef007441547538eee1d4a3c8c4930f21381e2d885bc9bef0fb47f4481f8092207a441c0491105233602488cc8fe301243f8491980922462489c0491225217e024885e916f012445b486f809221ba422c04910892476024891c91f3012447c490d80922432490c0491241239e02488e6921f01244874d73845e3d0a2ccc5991ae5379e2868fd28eef04ec3bb41dd83ba3a7a6efc5a11f4504be2bb8a69150a04bc4aa4d558b5635526eac3951ba936763ec8368965311f40b9420d8416036c594820c8dbb105c0a68d9c8d830d0c71d46b587f20fac54b444b8dba1b0435a844a9bbb110c79c4ddb861e0be463c4dd986160c2417a8c7c8aef160c2bb4d8583ce170a6c0c649098535fe2cf8ea69adf079c7b044b5950a1c745c041958b4a065425a40e981d2164a41cc01d07f220e20d1c1b9034520e641c89009ad735ac09a812914e135ae5498123163133c61fc8f688c0706ec30181a28e0317bc08246038c0633c408246978e021a5a16dc3a1073e0b6a39bc21d0e6d358e00a8d629acb11046b1c3f30ff603e26a3cfcd0c4d34761f88d649a0f3d2c0908fb894bf34c412c4105881e0412225ca5f060a333a098c44b02611ad61aa86b499fb01046a34ccb8396046a65fc2251af12ca62be824c909b14c442645578436155a568cccb18fe0c0c66c4ab789220ac202bce291bee015a2b5c05d0ad51f164568a6d01063432307c3630f89138e27182ea80c7018c30781be945f16c40f9493f859214b230dc61b1ec10dde2c9837710d124f61b087469257345c795486989be0bba426c3951b010806229820102d1112e4268f5510d11126224844b0b2524561b0809b03c602da444c889049922fe48a88bf0e7924560cf819d0da108fe11f89d691eb0f6477948d7862237fa3b6c4db05dd1d863b0876d15a60f9c56848bf83321b62455c51303e12286519830b145d224e67d8f1a9123094c2068892911f295c23047c787c21f1a444c0df031521fe26981a490d32134535812d156d213609c8b288c93124c00642fb85f6223a1a0c143026a2c02153ca6d1a5502762838359013a0b042428055054e19241a047d98a263e2a3e3c1650d851f162d583c28f7f0aa429647b787be0f6c2194795823636440178d028f270aa41394791820e062a036cdd900d9176604d85d9037d1e3e10b8dda81a302fc10d80d08ebf32fc0a78c348e6b361427e43a98752387a347c3df07b610e232cc5af08ee0b342634657814e144c69581d90b37041c0f940c5818a0b941bf423f847e0c641868b04847f2c241898afe8183166c060838f047d195602a8de68ca707cc0eb464d843e35e2322c5b1049518a629c8d7e8b9308947d5458f8a5a3962198c2c3066235c22c1c123024a25ea2bbc793161d15ce0cb84870b46372416188a08ae31cd43ca41a380ea068a2a9c3dd07b210d22a1c2a91e550eae1d5884c8a4b0cfc34a43ab8a4a1e1446b83a507560a6474e89148a4b1e1446b829d0f0a))) (q (ReplayFast.packedGroup 6 0x6ac052804b029a053c7958ea304ca0a341498c2c851b0a341f2c29314150a36195832507ca19c41468293185119c61498c1887cb0a4c615428d853a0a4c6178b210a4a12ac31b8d3b1bb509960d5804b029e3cac751826515562724195832515662ad44ea8ab084cb06ac025814d029e3cac75183f7051a0f942688c21164e0a8c14e8025081e3134220826487cb284c1928c40851b0aec0d580a5009605340a78f2b1d460a341e084f1064a30741f28c3e878f0ebc1e344f18576284450483e5875e0a8c1e3cfa30f390f06677831d141d0a3602581ab029a053c75182f31e560a3467789df1412103c14e83d5142d0a3602580a5035605340a78ea305e63cac14e8371051a275459289d118910a361fb8c1f18460ebc255854b1a820e64338869883570294025814d023e3a8c1798f2b03560cac1978325138a0a3414e83c709e23d1c34183e50782147c64c43c186e209dc15d82a30e9e0dfc1be80db0afa161c1e084c71d39275615182bb1f4d1a0e64d8cd7169a334419f8f230a4913c615d8f2b0d06327466c8cd309e2352c2344683823e1a0c64a8ccf1f3a3352341c3710d0612ac1f98d410d221a6c4e7c6330bda09fc00180f88d070aec64f868319b50f1e14e828d138a3a8c0d5832f0096047c79583c7139e0a6466449cf865e273c14c8c90939f0cbc19583a50bc60bcc4e782991976330c19f83710f01273e14c8cc6878f0a744e28ea303560c94195804b023e0bcc1e343e58a3e33321e3c29907c90a3675181ab064a0cac05282f31e56273c14683c713aa147c64549d58522147c64b8c9313c63262146c9c5139e3a8c0d583250656012c08f82f313aa0a3414883e58a3e330465a8cbd0a960f924eac51f053232824e9c54b074a3a9437f43c7938a273c75181ab064a0cac052804b029a047c17989d313aa0a741fb8ca9166a32bc268833f078e1a524eac3f7052203dc2f185ef0cb6275428f8b4b16e2222a4eac8bb06de3a44771817511162d2c5a284d1067e0b4a4e9c4ab074a1ffc2f185e7087e110c2f78d3b1bb6147c5a38cad16de222c45d81751d2205a24e7cea303560cbc79589cf052632324e7cea303560c9419789cf052632aa4e7cea303560cbc19589cf052632c24e7c9c51d4606ac197804b029a047c4e7829d052632ca4e7c293166e149431e85ed0749271675181ab065e0cac4e2829315d2147c57149c59d4606ac192832f0656012c0a682f31e560a644e78adf16122bf44e28b04939f0a6414e89cf15de2b6c57c8a73160e0a8c2688025081e11041f78264939f273c14e89d30a3e2bda4e9c51f160629c44e8c40f07a9273e28f8ad8938b2bd4341c2a31f4d06ae14c80a50096047c75181ab063a274c149868313aa290414e8f4714b11a0e7958ea305e6012c0a681ab06520a4c34189d9139e27144ee89d1081e0f5414e89da8d073cac751804b023e053405281ab0652274c149829d146a28ec5318a6113ce2914255868294770bcc4f28a3b14ce291c151837101ee178c319865b1c6a09ea51dc4ab0d2e29241518a399a8233cc4694a3594763d1c51a4a379a9a376a4f2c3f307ee299a4f1c4ab0d2d274e0d5804b029a3cac51b89e3081e274c1498a3e93a73a8c18e8a4b0652294c52782f307aa0a7452841ab8096047c75182f31d9e28e40d589d3149a292c19f829d149e292c52883f3052628fc1b887810bc603e4001800504fe33dc16a47818c66196c13f800b05a91c0612783bf0b5e1e020d5c04b029e05340528a391d9e0a7477a8f9114ba279408f8fa31d3a19242638a430b6206ac0ef87010749290e3ce82a30526290a77ac11f138a275c77a89d49f4f13c41d78d4b0f3928e676780a500963cac51c8f91829a053c7c88fa3849e0f041df80df0b0216bc0c58eac9f233cac2344ecf9e561f8c7678a390a3e28f2767c0a50096047c7678a4d13ae0a741498a5d14863d1e2558f469d9f3a8c3f182d1014a012c08f829d05263e447d18cbb149e294451f83f70a963b3c07b4fa38a3e298c5248a671f3b0ebc15184ab0f3e39243ce4f918a3e27727c5cce706993e162558dda9e470fdc26883c78c7a18e42f68661078d3bd619f81e31c3911a6022889b00520d321e3c2d7000a03ea052c0a500960f1c677829913f10f1e0a78ea305322e1c4fc8bd3065e091e28f8bda814b029402583ad1d3a0aec0a78ea31e560ffc0228247078e3c8c2348ef50afe16a401c8e9f13fa2fac1978be70a962fb2791c3ad1e86226c5c589f583ce06aa1e3cea307fe0c741b58b3b0afe3bd42854247808a012c1d68e9d0576053c7958ea307fe3b6432282471dea0f1c18e836b0a162cea1e3c3ff075a3d0c44d8e4d13f9029615d804b029e3cac75183ff13ea0f1c74e842f014a3b64322824701b63bd47a183e3113627f41928d5317ce2f7477c828b1d030dc45e340a59d463cac025814f078e02943c5c1e70f1102965c589ef17060c945c4833f0f5a0d340528044878f0aec025814f1e563a8c1ff83c707820efc6a580db0afa16bc21983dd1d020c941c0828b0f022e2c5c18b8909e22e123c0c1e70f020b043c54e8193fa27bc74082c11e4527d615d804b029e3cac1ff8cef13de27d471680451f0a10cc2098e6f0e453e1671689ef085e16bc77a83e31bce1c8a4faccef13ea1e74151829313ed3bd62468ef49f03) (q (ReplayFast.packedGroup 6 0x1ce410e874a95b336ec4344ad7990e164a55dcc1114d71c7455943a98752164a2ccc21b0b3125b62bb8a8512ae04ac53545838b52159a2bbc5770b0604dc09a896c82473df47b481229563296c08c4aad94fe2e2a4dcc9b915fe04dc5f346a78d4e0f8a362cd070d892aae0a2813912c107fe0ff8ebc954335ac7c04a7f932604dc5594a7d9d063ae2285c5850a1501360268d9a94e72d3c5cd8b11172e09f45cc4a7185ce0dfa385c70b1cfd13ee74184fa82472a3c58b8123170d29be11a80ee94c71afc4be444786d616e213ec447009e0a8c13e88e494c3011c6c78dea94bb14b41378ef11d11163e2c787d894b3226c3b1852d0fb1295e580814712c114562098514949f34ac39145658b521592526c3eb07ce2ed2523c01b138d291634181d4948703ac685818a8a7b3a0c29e4a4188ae0f8a51fce691aad28ee6db8e888a57167429547cd8b3e165c3e645fd87ea0fe42fe8b0c94730ff42ad8ec0946b0ff474184fc93eb1abc53149e7882e337219bce8309be0cda285c4570a15278e2c284570d0527662d484c293ab3a0c73049d189be0bb2153c2a71a4127162c281ff03a922ce017811a8f171b8c70c86ee8ec70d547ed44b787f212da3a7c1cb0b25150618b85ce8a1f173c18d8daa87530ea428783e28a7b137c19c42138a7a084c2a083e28e1b1c3418b8319182d1c36609831b189d1c0618a8a128d5f0c44189830d19091a0e288850d07c5114622885928ce316742cf87b88c730db41b5834506711836643856688bb117434645d98492092c06f8e1a8b83107c665444981fe013427081cf08920f8a2cdc59b03dd06b60d683e28abb16b444444f18aba3a0a274c40b07d63c7a25bc3171bf911a60f3870c88c7366c08e43738a9615445d242e387e2295c22f41b7804e3e1a0d5ca11141e284c50489d5141504066ae8562809314ec7aa404787fe132402481db053a011c15d82a51d46040418e8f2b09e206ac1b9836a8203011c15d829d0092076c2648ea31e560ffc080804b054a1c0474e842f036e18342e4858b1b6a192474f803905c63f8c5f341b793ea1e2a080c04705760a7402481db09923cac1ff8293054a012c3808e9d08d210bc0528ef9020219245f38e8117b90406025842f0c19029629d837c808f0a7402481db0992029475182f31e560ffc14c8293008e0a940808323036e118c0b580b1197a032c62f446388c612dc2f185eb0bde196c2ec84e9026a17046478b391fd62d922e0c01900e602c42e0804f16cd13a65ea8bd112022dd225bc0191d3203f409a83f317b1118e5778ad715c22bac53f8aed15420dc46e78cf71d8d06de751829905260ffc0ed82a5020213747b381b28203022c19a8101016232f2080c1b702d613a46948100854b33940eb833f02ef15fc2c584c6820304045378ad715ea29f4550840f07de152c7ba4101803219c45ed8b4316da301c09a817700e206ec08041b7836e032c55f8c5d054a31920dbc0b11981011e1498299053a012426480a51e563a8c194831d0c7205ac0238569096e118c0db8cc50196318a231cf4915de2b8457583710ec506de00c83f301fa17a42f386871a761a0c2318cb7036e3182231c54b0d5e0f4c231468398ca032c663463989d218e400c83f301fa178c2f7867117b62d0c6488b6d026a3faa338c01907e603f42f38d3b0ce22da47828b628ce30fcc3f7854b19462cf40af8bd48c732bbc5708aeb14fe2bd41b88d2e89d32d045ec8cc9194a2bcc0af8b6a808f01247518329063a076c26483ff008e18e42c585871be601146c684e9001e06ba31cc18b004e0112023c4c90092076c14c829d07fe05a47ef83dd07c218e40da81b1001e027c0eb833f008e15fc06b463983b63d9c008802903a2183621986730e4517062e0801f008917660588ca0867f0cfc278c02900890dce1278722867f075c2098432854b152c30640499dce0124146c11f009506ae781835280930a4c02480a503560a3414c8aae851b0a3414e83c70bce34ec152829918750a961fb844108c6152c14c8c368357012426480a51d463cac15281ab155a30b45c283c70bce34ec7c2829d185d06ae14e81ab14d62cac7a38b0e83570a74151840f06e6178c1e38ab5150a0cfc1aa81aa878f0fdc78a43738b6e239219fc2f315722ad455983d5063a2ac2152cc1917060a74278404989920a4c02442659176368c7488d531dc610cc0728d108093029475182f31e560124132884f06460a6460d8aaf184e30dc61a8c3300320dc419f807305aa19942f6829d1f3e30ea132c299187901267958ea300922e0c5c98b85171a213c1918b8b13aa2e22024c049014a3a8c1798f2b04ca30c460c8b21116630b44278323185630a419f81ab00e6149470e82a50c72198416a8dcf06e61762132c0a51e563a8c14e84f105460f1c1328329063a2aec6298c4309560fcc51c4265854606ac13287e318950f1e55a83c7189913c65558c23078f00642558d6484cb0a8c0d58c3f1892234c255863315660fcc3488d4083570aec1e340a59e563a8c025814f029a02940d58265053219c414986831416284c50c884f09e11a0e195832f064a312c6128c43186227546274671941a0cbc61e42658356012c0a6814f1d460bcc795826505260a3414c8a0d1646306c192840f186e30cc1ea829d18750a3614c8c2684cb) (ReplayFast.packedGroup 6 0x3ab45708b6a8a4f385404644e5809601140a48f58896709f476944af8a121ca223dc36b1ee62b4221bc14b1b6109f66d6827c80b33a3402c805d04e109f65b2852d07ae3d6a0e2c65703dd02360b8808d038a0fec6bc816f052a0a6c60784330bb610540c38ead04f90f7e1b18e568417037c1e241c5811a11f4105817102de10ec14d811f03d602dc23d82f3038a13943d0420b82de0fec14d8295041622fc21b8db104f9082e08f814b07f610cc2ed83df082a061c4508ead1685071610581c488f710ec27f8f83023e06f41b68afc88db04ac090895c82ff11f41fd8b97086502d60bf833a811b02d404681711af10ee615d874b0e8e2134397408d82de11b423d847d016a0ee43a387110e8e076c0f8868319ca1b4c04687050dc608421dcc1eb016e055407f820d95d61d1a05bc7110e8d02363e686d3077219e433d841b19d2010405b80d519fa1d22031c747127a1d2c3e683b9041a19e433d87490e4a1acc34e84af0a1239ac7bf80630b32023429384b3020617c443f420d8f9a38a439241c5841a07143bf4b3f9b4a0612575cf7f0e491b8e5b28b3e8b37167c29340b582e2166c23e81550e0a22fc37986e315d602d45b5459b83e62e942cd847d023e3ab457084ff05e62daa5d2c1f3023e166c23e8ead15c22a1c5ca8ba516d63d74179809713e131366b083011bf1310e00b801b1285099e19e826698831d640cf873a987f2ebc6ff8a92987b1d240cf87389877070c775420b8122244403c820a842f1cbc10b8738984737fc5d84b9b8e3a2e9a5b2cdad0a5a1b0c708818496873a74584ca8f0e3a2eaa4dac9b5151e2f5c09f8980960b3e0c5f64207952a1c745d841c59b0e3982073c1c5038e081c07380ee893f127c2c94abf858e2d9224fc04d093d1ef6206839a8f43315c6ff8abe840f03bc1038b9a85d70d0c17544e38a6e138a160c7bd05821e82568cf9b06fd1cce5828733161120e6568883896133dbc56a4b0596123dac5674ad19bb22b4418a8c2295a337645a18c8290732b4441c8c8505ee334a57ecb050e3a320a3b3c71d18011cce18a82fd15f90ea63b3821b0e6506ce2c2858b0b1a0ea2041c0830365308e17f8c768a77308c22f43858a760e1261cc59f1e4e148e2cf8522986f0cb475c4c33806a0042618c5a90c190e962308d4d074930be03d8ebc985b093c7fa470d8e1a131a2b8cc871aa10dde1a283768a8b36d4263407f801e017c03f42ed85e60bb42b84205840a151220fc6db0d9e107c36b4ba3974a2e8c2a58ba0985311041d34c2793022a3c5eb8a2b175530960a88ab08e1b345477647018e1a281c3808a18984734f412b4c2189ee13e41f14af595ea2e0260ccfe10b711fee1f987fb01f90bae26f82ea981b0ffc6db4aff892604420e4c6d70db607243674ab1825e1b4a1a8ce5906a128de1f98a3701f12ab62208d62806300c4201469785fe1a5a537c00f18311516229854493770134558496d8a5a26ea4a9cdff1819107e6f68d2282832ab457f8aad0282107a2bbca6f01dd04be097896d0aee254a52bce6907c5075e34181d693772d4c1378ef1083a075a403c80714ae04f44dd4c1d9bfe25523cac4170f29306e1fd8db69833032452d446587fe36c2051c0a31b210d462328350937704ec4dd441f930a04ec549434b9c763484281834b069a107c2324aff95fe258260bc1e90da52e6e03f81b49143125415846e19d22089a357c8a10d5d086637986e304321b825ccc43f07c5173e2e78b8e842714dc06740c38186084a4f1c58b13c52e5e1eb8dbe8d9b07a40f186cc8cff06d433f8ebc970b37fc4f94af59bfe2a1203fc07f15e9173e2538b908a830a7c15b828a8a1f143c2e783190a812dc62d584fe96df1d2c0e4872e95b327cc17e89fa94df0dec56c4083810601fc53781b096db1b4c215874896d72a1c6ff8b94969b2d345764135826a1c725b4cb8b17020c444f74b67843e3b8a5b2c67f1d05114622684508db31b6416186d695e3110c53c4143828604d45784b6382721c7243ac3ed10e92d3e5d58a8f17b63d744fc4af981c234240c1471f8e3e2dca557caf9155d2d3638e8c70810f01ec0434b3982ca2ce25a5cb91170e129c5c74b4993f20c645ed4b47805a3c725a2cba513e20c6c5ca4b4385fa333a53aca7516862ebc18a8be696870c3c1858bb086830d047d04b41892a0ada534ca8f0f0a2eaa4b9c1e912e50446088801084fb29a43c28ba717522c4c5d5827d16a12cf65d98785152d2ce608983e2966f1a0c6f9423f847e1e1435742e388820b8a59acfa10e391fbe1f987ee8f8f0f643e347cd8b3a1f32143c53f050d2cae1668d12964f0b046e9404d81fe0132257c59d095d2c8e18f8ec4964327bc5c08a851eba2e4a4fac16b02d200440d6c0c30359228618489f48d5f2c8435788a0964331fc6418319145929a65458a8d14d22a3c13e8a7893eb0c3c4fa4b0f9f022aea39bc737161d2c4667281d4961f3a843c64b01969226ea51dca3b08711506180854118f92bfe09a898495f304e461c4af7956637fc608448b956a37fc609421186aa122a0d6c1ad04212bd604180ee95d71bcc10e86e28eff34a419c42e9835e0ba40d8461b8f761e2430d81fb0efd145627c8db4835b059c0d6820e87c30f8422985150b252ba6673834e948336d4520450f9b56143c6dc85ce95c3))))) (q (q (q (ReplayFast.packedGroup 6 0x16342e0458988ee30c2272c5ab1a9d11b62d7846c84430884314402f805e13920ffc58903fd15060728540825f047c097437786ee2742018c4150061107623a82230c190d3e23b84c6857f1d1c15f8740831f1b4c0c786fc869b2dbc3a34273869e0d3420e8272885b167c2d08788845325dc58440f7845203dc4ee422993ba280c09b8139085903de417829914a608a407b895100ca280a114c2991116254470a888b12a2299414e8a6714a60a4c025811f1492277451e840b102608a21abc4a70546350c1ab86929117280c032829914a520be38e8a3286af102c31a865104c20d5c16244e1827e005407c89710bc6167477b8fcc885b254453280f793ba012c07b8a33029e280c09a8a1881ef10b45298a61023e277414e8a6713ca03dc2f38d3b140627741f984ab1a820a4c524442d885a0a64519442d885a012c08f814d029e277450189e914321ddc2f185ef1c2a28f4445810502ea06e47a9442d8992130425d8a03097e299c5578a33155628f44f4804b081e0094250882f023e053c217843113ba28646788a570bc629242f78105113e06ec4f6842d09c2368a557c2c9008d2aae25f8a6714061284025854313ba05345248a5713d108a61148a0294c716bc6c0495d9ece055223fc40d08fd15d62ba8c388a9b339c1bc41899b9a0624531811c88e711cc2b4437397460dcc2a64497892e257222bc28f08ad2a96195809694eb01140158e6294e73d9c04a49ff93fe0c5c1888be693ff27f418489fe85df01e4048408389c2020a173c2e705dd045e2c2857f009a045a531c42f02b528e60a58464931b3bec025496f882a0a2248fcdb7184921d61958e308ecf0fdc00a813b01f51a36009813f080102763fb886d013a3ad2216caa510ea00746008a3910ea2a944c68c0907da1d9c58f840d024e247c60384a7085a1a3469d8aa5003a30044c68c09123e301c6a1896e90eb1d9c58f898d181210345528127123e301c5be822990ea08a24c6c91f180e298c4c6806516f9298e48f8a631802193e1ff80470c9e38547b3872894c71d9c58f8aa5122e18c42f6877716f9247e48f8b7c94af0fcc79c8776923f247c14c8c00923f1d9c58f8aa502421c723b3c7f30ece30245528b7d0272247c6008cf10bd618bc786898c923f247c51cc29d1815247e5528b7d0ece302409c891f1472300c52b8c0710f2204c4b74a578532247a51cc91f14720a646034a39852630145528b7d0ece302409c8d430d2228e434d491f954a2df43b38c0902720fb448f8c00947318cc2f6852d12f3349c1508cf88ecf25e45be8aa5026e019460382990ecd27560b58d0292f313244c6497187da04fc79989388a770fc429d496f852630124b6c3e7085a380c69c488f94da1f62174ca6d107a0ba2049c32d0125170e1f884a7111d01b60cf806d0b85257629a8df483cf079c39d495389e212d22b2cd1b0ac9230e6db88a180963092336c66d04b1221e1bc83688ab325b441e44f1823e012c38544b98b6236f2073c1e30d49020e073808288cf16a41fe855908ce12e42788a5689f70ff42c98c8709f511b61658d1483cb11b46ad419b8336079412047939b9e362c411455d844a1572362c4150f2506463628887120a064425846c59dce12c43628ea7175e2a4c53a8802910f1524258487f85fa208a3b5c593038e3d023a7cb7912f204fc541422b845e08ac3b541178396045a2e0ca5b0b811276729849d0e9d118e2c981cb08c5213614e856886e7153c1b98bf88a9b2fc42a68bf2840b138410285928ff70dc467a4615888618523e6cd4f1eaa158a236c46d12e1171e3bc8fca88bb0f9c253845d0b8d1f0e44380c88bfb17f46b4477b806e00423bcc3d71ce10de60d98352810b02141bc88c28d4b1dec1c787788a931a945558b008947128c2a447a19e5e3e3417840c79a66071c063477f80321fea35fca630d7e2564090896e8d6b1ad454483ed17650b861708ae88eaf041c72941af835e3d82357cc1d12f9038628880e08aef0e741d083a30f85050e2bb8143155d15de5eb8a8f027a2e1a293c04d023906b60d681688a17165c05e4449821e11220b6c47702d913960c0805e89b3251c513813f139511fe69383ed1c2d07fe2be81fe84cb0ff4132444f8b16142a1f0c44f07c10f562af8a3887730bfc1ea438d87fa136205ec359017907fe2c381fe8567258c4b4831512b1074e1ca8756836715fc0d9412f8e1636c409741d192a62a9a01fc1d303a215fc01f42b185620acc2c0820a847b0e3411e43b19a020acc24c8274845b2d245ea418580260ec20b8cbdf13fe0c1c5f9416d853a018a084c109002102365ed8bd505fe2f42031c08d009602340b8814908fa15dc11981eb08b2139410a816d048a087c0c28e2d00c5061673089d508fe11641dc82c7157e0614028822c89cb05c423e84591af2018a0b8c29b011a0524293847d15c205bc0b8829509ca3ab453945999b3a07ba2bbc29b0aee02342cc8e4f1ff22d3c71680b68b3305c4046847d0aee047c7278ead15c22d142cc422d8e821d2c39787250b2e0e8c1164577811a05240b78f67167d0d1e1a383450aed08fe357823e8e531bb415b4711976637fc54b46e38bb627e45e883051755195e284809b1ed9018e0f581db016e018a2f8cc231529176e5d582359bfe2a3a0d7c235035d0e1617383848b33) (q (ReplayFast.packedGroup 6 0x23040b588728c7f09c40b7842311be19ac46a431b84e205bc211831b11be235431f866b902e195614788c88c7f0c6c46a842306160c6417f88d1103233b4467431b884618fc18a8303063624cc67689248c7f09c40b7863f126e212c00e845b0d1918fe0b784230cd6006c2bb880502de108c00d85770c7e24ec26488651c2a23cc32a80848c7f108c00d857702de18fc70a88f28cd71bdc0b7842310a61f5441880450fe619ac01688330b6e021442046f782de108c00e8577105a393c402468d851e23fa2bbc3f50aed19b614788fc8cab34c469245d1851e1fb22bbc66d1061116e46e886684e3108c0b7891d122609c422d88cd106219bc31685d088b7244c138816f123a108c149881711f109c60b7891d0846152c1f7831506160c64466890f103e33bc48c829311f2116c2548882810b0e8c1d08708806b0d0c15482710aee02141de80348ca70e8c1d086410c6618d43138d2d04c518fe784861f9a623b3209dc13b0faa051c428413b827a04ec400416f884605bc14d8295053a21bc47c88cd122625d418a86330c4e1746411884486370c5418d88268adf0a5447c44238846250414d892088df219c67985c08847108c42a446387460e847de44239242108c2f1863310ce118a211c423002a0fcc44a813701f1108e404892108460a6447044239242108c231c28f1211108e1d1839f088209e432385ed051a33c21dfc63f10cd0ec639f87690ba21c0a1a7c649069d0cd601a8d9284bb00b439441dd83ba1c9a11ec36d13f908ae7c180f6841716a450f410f87e615bc07c40d985320362086c10f021a357423140d981b216ac75483be82e305c423789fb05fe03da06cce8b01b20bcc1058cbf0479082e23e84e482030b1c1058b4081b311f40808cbf0b56158c2b48539042a353c391822b0e8a1ce43928731073e3fc404d81dd0c4203fc06c805500a61d0472986fc82030cd408082c7059a109465f8ff508f104062d5825d0202105420b8cbf0ad2158c10a8dfb1b520f1406e80df0ca60adc64387390e9219543a043358b56158c65f853904ba04046fd8da90a8e1d0c7fa861f122229b44f48335001e3d9c1b1868d084609c4163897101be0a4c1d8468d94da044c61d819317122e3c4bd8a8517261a344f7461f96223fcc08781f28bd30da41e140fb92f62a145c9801507ee100407d8b890bd234a4343871e847b3fd43a187450e5e1ce42d0808f047911e63a087390c3e1d2212ec479080a15a40b5825c88df05c4180831917c9097665f8479080a15a42d583ff08de08546fd825d05320a4c1e280df1a0634040c98097080a1bdc73e822c8def1d6439d86550e991b9637a86f70caa1b92445c4eb0ad108ce119888a8c5308cc314418984660622233c23308cd13ee11984fa8ed708cc3b5449d84661272231c23308c5081611982048f4308cc3d0434784660d1a24fc233093d0bae11982ea86ef08cc1bb4a23846628fa510c233185d287e1198a7c943b08cc61949bb846626ea4e8c23313a1286e1198a6e88a308cc22843e184660f821eac23307a90cde11983368a7b08cc29e4a19846628d24f3c23313cd28161198a5a871b08cc1c64035846600d220cc2330831280e1198e1e93e308cc7854869846621a24f6c2331dfd27a61198ebc89bf08cc26f49e584663a0a4f0c23319b927761198e68939708cc6dd497784663522350c2330d41132e11984ca928f08cc68245938466164a077c23301dd0aae0cf82c3055522b611985a90a6e39a23e3c2331aa21a84610426b8d1e09aa093c12717422e5425b8a868d9738346be86ca8cff0c5c4ee407f846601fc33f4083846622b47c680828f7b0fb43de468382c605ca20ec1070f8e124c22e841d08621a0a084c1091ca9224e53f8aba8b7f0ef419d44d983d6172222ec4751d26107611984750b522b5c26141a7834e2c421abc233085e392c26e8d5d0b5236d420e876a825b0a3c5204129823e012c382412792ee28a40948a1b1396049c5138299144204b41ab8a1f088213244a383ab13e10d5e0948293143504b64f089f1139604840948a1b053228844bb8a2913960a4c7a38a1e824f049c4498a20824f272c09389471272109409384d912ee28a44a389cb094e179467d85bf079e358a093c9cb024e25dc5148129143628941498a1f0882224c510835701ee152c22e812c86af224c510812914363aa45118293143e25dc51483570259049e08f81271b5e2782449c1290532286a096ce15143904a60948a2713962d8c4f84129825227942648946825327844bb8a2907e227c40948a27025a12a44e5877711261792094c9e5128e3b9c4f089cb13e22814094871c93cb272c74a89f093bb0c5407b4977853a11dc0318a05143627c409a89ca806312440188ab690af2dc41e2430789a20c1c039885692e30b1c1e2440b97ae102c5dc487787e60fb45fa4325864a3a8a119c23310ed25460a78a6090ef3bf475b8876847314242cd4233847208cc0c948c789b63c42051c417014522d61a188b4913f1924118489183662ba2445c4c1097628d2417c023081e04ac44f478397320dd20ccc78303321ba2409ce0b06d51e261f58890857b0af479e46ff92f62e045c18b8f1a8e3c32314c4dd07fa387c27e43d7918e0f5c76542f985f21bfa306c34506c90bee2f584d105f517061f88d408b1b) (ReplayFast.packedGroup 6 0x1e0038271000e00d471988cd006a3aac48888cf11321bdc22d400b918a0a644734007800e002c75580348017002c3e9806f000e0e8c1cf81330f360b7438f87968267000440d881f0552207414d882d012b0efc68e406f903e0e8c1d0839d0845002e0008e151035001e00080071036385400388210002206c01a800b10520ff420a8439101a047c770400b800e1f4c41082f7001202cc40a4009806a0e7c1d086a30c4e17bc32d82d500ea01bc4088ce10372070c09940078016001c41186270cb60e7c1d080091fba2432004c03500120ff40058001073e0e7441186270cb6025447484151c9a10cc3628d93070a0b2c3d94095873e0e847ee4009801600241cf83a1124e246417b88230c4e196c16a807500de229c335809482df047c6ff400b908a002400088511082211c20a82f702de1f5400b800b046e1984429862d04b505be0008e151081002672780088087225c43e4009806a0e7c1d080430fea0bdc3ea88230c4e196c16a807500de00243ee404387d6005c00382590c4e196c515800b806a0e7c1d0884705aa01d403788370013025447b868d19c1001e17b816e80030004004831b05b616dc313800b000e243c48c87f10d460c2448940078002002400382da8013000400483a30742010c1308927105201f413d8263003e004213dc00104c2001c48c42618086002401a8261121a3aac40f4261800e3b320b7c3091249001e005831b052a0a3c00340438016000418d8043125e05bc129c3171259021614d89308087002c000831102de2144005831102de00044118627016216dc45e8085120a218a005c0010502233446d865d1d99000614080430002116c320863500150006021828f052a0c6c00080078b6e189c129800711f9094e31b864307460e7c44683cb04f1001e48388ff07e20c24129400180860a3c1d1839f0742118c042826304c2001c00083c904ae189c319827b0fda132442e4043852a0c6c14083a307422334487891d07e21744489830904a6189c2db808504c6217c00f814d00850a5618d828107460e7c1d0829b052a2334487891311f20c2432983cb079209e467f82608ca70e8c1cf83a1111a194c131800704f5174614088cd0fe20fc479484628adf005409280f8863700242b7831b0ba20a3c47d45d1801215bc14088cf0636174414d89288ba30e8c1d083f110ce223431982630c4e3d5a2b7c281063615bc2e887e508c6197631b864308b70a6c147845b11bd17462b7831b050200d414d828f11be232443386410c6a021476688591e0e236a2b7c31b0ba20fac2b78ecc8ba317442db8627122e214401a8655863e3aea2e8c3a3073e0e84231826304c2001c000801f0792095c313863304f601142e8831a8adf16dc4468627122e0f46147884286370a0446683d10fe2005c18d43d18ade16dc31383d08adf00d40428ecd0e7d0f4614088cd122e211218dc4630c6e16dc321862707460e7c12b83cb07e209e42b7891c85030024049c035080a097c14c832312190026004809305020a644874281812609a6754803481270024049803511a20a0440c832d04d10a0614080931fa2197431a808510b20c6c01a83fd1e0e3cb43f280ad115d0c6e04288590746236c43687e505eb241453a428181260bcc134827106022352134c0090126234414080750cba18d4042885904d21fcc3f24269919a00d41d183a100463ad413488db08120ff421982cd06d90a06045889900f61ca2004c09300120bd4489829911a90026004865f0c86197431a80930746002c14e8299123a244c14988d311f1002e766831b11b50026049803507460e7c1d08fd105aa0b4c005800907a60f4413486370c860a041388e330caa2332099c133101d1ca604a827190320a6440f409387460e7c1d0809305ee09c416a82d3000a1ca2138c3a30742197433086350c5a098413183c91a59024e13882fd125a09c417e830505e6024c03a865d0c6a1d32049c09308c616dc3138f0d006a24d445183fd0d3d024e3fe88271ece024a138c2710c4e16dc32d8463010a3b347e8873084e30e7c1d0873b04e1024e04980348e77197431a8463010a1cec76687318e621d367668085006a1d343ac8f07101e1eae1968a728eb31fcc431474d88c61f4c68c80348e77197431a808508c619942f6803502de1cec3f888010fae0ff414d8db7100a047c1f88f150fa91cee0b7865d0c6a021401a873b0e7f217c78389188e77006c0b7865d0c6a19942f6873b10a2012c1fc811f1e291cee04284c90536096c43247318ff22184264892e8e5300241e68a5f04c51c7e1888309104d1c261828fd08def33dc03a468d806a0e7c1d08327065a3a4469087aa8cd700d447b8ce307460e7c1d0839d064e0cb47488d210f960b1c3e0463f9d8a243230fc3490b2515de1808fd08a9f0ff426089dd0871108e3d682c70f310c6e042846310b213243f242db9d9a118c400427185a60b541e6800504b101d626a807505b505be30f8dc0806b00d414c8270806b09c40b78423063600d446f883f0a9e178c6b6454f8c660a3c22dc867119100d622d831b04e205bc2118315060624cc49b8925109635b42f185b70c66118c43388ed006a23fa22dc63f0636005c138816f051e153c49b845b11fd153e21183f504b218b433786270c6605bc1cf839d0aee0e64483854f12ea))) (q (ReplayFast.packedGroup 6 0x6c41fe89e31fb204aa098c4dd036a08940b581b1013e003c7b18131080a0a4c06c89e3025612546c6820181e627c2098c4dd044a05ac3e281b114da23dc2af855b053e1c34100812b0ed6073c2888187045206340218d57026225cc57a422982a2054c1fe833e840313740da816b044a0a7c2af87c50e1a08a40d8809f001e29b447b85470b16113477682ad092a12646108dad07fa080408f800d0086024c388826915122ed443c8ba684d3170c131c71d153108a626e81b5001e1f1413182691dda125424c8dad07fa04640c6822884d313740d88a6d11ee157c2ad812b0ed6073c0c38123031a1b8a131c4dd03621f1453688f70abe156c08f826303261b8a131ce3d093a3bb43b5425399d6372211bc0531ced08060f987791c85045e08b81288377054c0ad802b0a4d000600084a2830700046a24157800210f20a3c0011ae504ee00085c4826b00042bd413380021a12095c55f0ab6164a066ca01062e2fc204acb07062e276a049c093148e2a22049c01d003227ca042ccdf162101ee23b857080eb0db411f406f830626ea021cc4d15b2358201ac5a3019a0d72013c0270f760e5c3d3402787260e543d4400785ee2e72001c4c1000e110414c8003159e2ec422c84a1074e24ac4d0400388b2001c14c8441082a12ec26084a10006345c79084030a5a0cf41a186bf00162b2c1b880270f021a4422f84610bfa151c50c40279b2a3464399400b88820fcc1d3845f133a1a4434d8371139d000e220800b0d221a6c31985ed15120fcc20a8027175a0dc4469827f0542000c790852d0d7e03e2013c6c10f9e2c4c2b7897c801712847618a8880130ff44f283e2800f11641478415097613042508d171e42100c2968f4f0692164c14c8ba918d6266c596812b158e0fcc6b1856f16b2179c1008d3b1e963152000c03500120ff40008415000e002c42780431199001e0038027121e02140008009000e009c4878415006a0ff421984a108de19b2013c06f1226009c0048001082a00d46e8811f07fa10cc0378883069e37fc2d482f305fa18fa037c009000200d41fe8415008710cc23b806f001213040008415006a0ff41d1839f073a0a3c1668d17014a1f22013c009000200d41fe8415086611dc250884510a611bc1e840018002210400088ed0002002400388eb006a0ff401385d311d1009e000800711d600244738299118a00d41fe887f0c4e196c384807510362274196869e8013000400488e7004e0a6446240278002002442088ef000e23ac0138043103623b46768a2b05fa23a2021c00100122104477802711da0c5c5154009804e001c0048043121e211448c88b704d2233403d8093028e2432049c007121e00d446380ad103d01ee48980438012009c003807b0126010c4978849026624b2021c09300f60024013803b006a0e8c0218095126a22f4493813b015a0bf4414832d026a240c15487bf02ae1bd209ac027117a02b4414882b1c62229a04ac043012601ec004802700760e8c09f8135026623fc04a829b126d04ce099814785fa28aa099c133117104d615487bf02ae1b9a099c1351109010e049807b004e00d41d1839f07422144423884b00860bf4406832d0f2e1e8c3d2826d055229c2049c009004e00ec00383a101262124428883b06861b040a381328127001c013803b0012024c40386c10ea504ce0ab86ea81271c7403dc009004e00ec01a83a1001609a446d883f115e04fc03d88cf063e0d0c45a86c11b4e055c42c8e5d113206ec36f407b801609a446d8027107e002445780ad103204cc03d8899012601d2099c035001609a440c832d0e51002601380350012002c13488cd11b620fc68c88d5103201bc4678577012718943324009804e00244228919027e1c72004c027000e002449788490126248c51582fd1259024e003803501263aac4124093800e094c5154009806a346400489351052024c11b89268127214438486610c5a21fa004c0351a32009c03780930086209c17e8008812720844238925062e225c442406f806a0e8c1d0831f06861e641638364804f001c01a839f073a01bc0498133004e1fe43ea8d190ffa1f4c18b88230c4e18b432d866f0e120e643fa854704c30c7c27f40279c2a009a11bc31f027b0d0c1b44027827a001c000803511ce23ac42088e9051a007418f804b120a01141b6836910b6007c01383bd077621f41a3800d02ea1ef209ec007000200d470a88eb1082241468c885b11da206c43e85771dae1dda099c00102661f8470a88b0826701bc0038001006a04cc3fc87e90faa04ec3fe8cf10bd618bc411887f05e60c5c3fa87d309b63662099c06f01260fac00381331092007409e82371e02191a11bc007121e0a3c47e8867010904ce00080351c2a04cc3d5881a8267024c000806f1c2a21046fb85eb0c5e04cc18b88ec826701bc6e08093800223bc70a880080df000401a800b00de3aa470a88c480df002c01a8ea90fc9010e1828fe70d45002e003890f05322342003c00b00de001c05787d48017010c099806f0126200420a803507fa001c005831102de10e2099c06f000e002c18880af0faa225c3ed406f9c2a010e00080930fd2001c0058311108202c44588ee7008623ba005c001001601bc0498e150fc9024e057800680df001c14c891307460a741498093123a23e44698cf70aed) (q (ReplayFast.packedGroup 6 0x2662132c0f91e2a00544a4425d959e27340658abc82e32b3c5658d951201057e0528029023e12845d88a8912fa0fcc00a8d6301f2110c2f38b511a7611842a8816b1729041623b80a50052268c0568c1502962cc46448ad30c92022c218842f0a7a0f8c08286390b2611442298c6d02be2d7a082c477014a00a44d1842f023e0d8c0b88c67105e04145af81b907c106c62d781b08467392c02685888453152c2a88c5a844f0a0c1b54201975a37fc548417188da3cda052c29902e202940148293023e1284100822700ca2bbc6148ca2844f128454a8aad179108064b189b3130e3d1c4d541d1886213ec2d48ec482e302940148477053233145f88065137d0296677843108ee047c0e88201014a0a6412f831d044e0c64275817100ca32e40738af2844f08042a5843104be0c7414984770532346c1be80a509d615c42128fe506aa38b41b1878d0f62032c2ee40a5838611dc10084eb0ae207446778431085e128414c8293014a089c0328a4b0d2e2942113c9fb1402238c4fb42019d460a640e883290526080479f8a9a84030a6418e832903a233bc23b811f040205c40328cc884030ca40e8811f094208045568bce840301941d38441194d07466778029086211dc08f84a1109e097c149831d03a2080407b8969135e0fcc105cf391e2908062508201134e252c4af84410efd039e00c80e68403128434b41d1823e253c4e189ad136e13443e886650bda0f1c4b341c3863a3a8a0d8c37713a221a41c1834506f505c65008be3002605c45008bf901ce2a620d6c64901a5039e1e385e30cb610041c783e880cf3dc416b402988ee019c0bb80c3029a053c2188045054a00a401680e706da0dac2fa82f3040215c416e82df1b6a19cc3918fe50361039e2188477029e053403382a5085e047c12785af08da0d3c2638047091a039c39181ac81cf29cc705829f01b61a9a033c1c3008a00a423b80c30ae212ec7b381091c2a130455782bb029a053c218842f023e27b41f18b5300760d5432c836d05e60a1c0338fe50915019e743805300ce33a433d81d11f1e039a0e8c3b30ee5070e166836a835b27bc5428b811eba2bd45c980c316d10636324811f031a1284166871d06da14f41f1843f0ffe268c51880ad18290636059818d1552256405689cc831b192425082cd06da0634179828f002e0b8c4ad418d89420db4179853d0f0502ce55c8967015a276a042c4311e5a0534037811f010a02cc2734189887e0dd2059c18901661c740578a06831306244ca898f128a0c346ff41898e3a02c44a44085829a11dc08f84a1025901be01b84311e5a05340378c2d06d63fd43228ed9122205ac06f8e4d1a560622037c03719de10c47968477085e047c0378645010a0bcc19681d10ad22b8208ec193096902161b683691c6234ac3638b2b023901be0b5803719da244467784311e5a11dc08f84b51c920db41b582f3065a34ac673848b0ae212cc1bc82871fc900de726803708623cb40a68477085e047c2508e41113601bc03cc293025901be008811f094201e408e806f0312037c76c87231892264c559896b1ac501be0c0816b00de251a03cc01100f201dc08380850afe278c68b816b13e201be32280f2806f10c40c680dd01be00dc008807d04e62ba403782c90f0d00de0c680db086211dc21780371e8615b47c5848d02ee196415d828f0706113c6d0815d02ce15c41a6418d88623cb421782ef140a339c66f801101de34ac03e89e100ba09ca096c4b1031a1c744cf8c81074e1104032812d18d106364b08acd1606005c29d844115c60194096c28f1699046668c814b085e11dc0bb8629025a07bc2d88e671c5a0db4194834f057e0462096c1d90fb203744094119823e035e5478bab1c8e37fa061c18d08ee030c0b9842f02320c7c7838ea907fa035c68d829f08aa0994729849113ea06b412e40d7818606342c482328187063423b842f02320ff40b580c30b5213dc643812d01ad030e1fe8119063e06340618ee709fa08cc26b8de7008a2cec7a88722818705ac0c68477085e047c08c831f05e63b9c75483fd15ea19240e1828f136219cc061420196760112061cd350186004427e88f5044e1b8401685411b11030e061822683873b9c0c6811905e6047c7548af50c9205ac23b842f07fa0a7c26089e50012290429a823283632ad44018c12831b3b9c098c3fd1185046608c87791ba1046627f847706da11b47958119059a05da08cc5af085e0ff450186a109f6136c25d885701ba221a069c20b09fd02e61fa880a81570674161859f00820d840f485fb1c0a02e42bc80d501a602aa070c3bd01e501362b0804c80df06cc1428272809b088c26e8f630abe156c10a88f714da06d40d8809f02d608940988299051e070c02682cd058e288c07084f90666278c1de81f300de37ca070c1b51b3e29b4070870b12361c12070c6e5117e010a026c1c302620a3c14c816b044a13740da800f036229b447b855f0ab60854070804d0232076c3b58f1d107a0804167818d1fb21254021812909f21ba2100c2bb097604a444d878a81c3157c2ad84dd04fa125c070856b07c6371c167411989ba06d46cf800f184a01360268118838713740da8131044a06c404f800f1ec6157c0e182cd1a2e107410041c389ba06d40d8822912ba070c7b3815a84531374098828f02d6) (ReplayFast.packedGroup 6 0xc23b84a1023e130414c833707c610fc1478049053201bc1648009014a309423b8003085e10c43248e4900ce130419b83e31ece3c84022828f0676226c01c8287089e059c00280c901e625da052c28f0532000c033833b029e10c403782c905e6392423b84a1023e00b41ab8a591f8e07bc64380ce80f705741a6406780de39243248431000611dc08f80a500ce034c03d4067837a12841c6825f051e08fc0338c81145a2b3463f8c83003228da052c06f069e16c472481bd0862000c23b84a1023e097c0968ee7029a0a943918b0e80df01bc04ac0031c8224f2042c2cd037901be23b8003023e01bc5f58a9307e627f4250829304162f1a037c00313fa11dc5f58baf15260fe400184a1023e3c546ff85e705e61c3c69d887109fd012602480679bfe2b8c5818b1b13ad012656687ff190100b67158dff18d23204614899e80533284018804700ca26a2005c00b0052226c001803702a211dc08f84a117d62a4c4c28191002a38cc5f68a3717cd00a60058003006e10bc08f814f1d92226c58c8b8b1776393466f8fcf16ee180c5ee4021809a34d2005c003006e10c423b811f094224f45f58a930ffe10fc0d9800b02a2064441a8ae880173d0c448802d1f9d00260018084800b172439a4003801600140018477023e00240108dff05e606b4066402180120014001811f094237fc1d282f31be100260058005000600a421784a11886012401084c10976034c00482f30311008601081190009012623b800515321924069831f15f6002c1198aa30052259c0018095160e310c024828f15ce0954480404980de2a62010c00b005211dc01080b3004201240148c25014a00a44b1800307e21284724810515b624fc03340a58042002c0248649000a029472480b905e6365430681d08173002c02480031c9200a40108c430c920014218842f09420dd412d843f0c4e18ac1f180090c0234ec26e84db0b6216a4230855101721b847f240b9954e2a7456081a30e450126014800b0092002c002800308ee047c2508dff05e6033427f8547074901264aa89c7015a2a12005cd19000b002c250847700520294001802101d2057c32485fd000a2c344b38add062a005c12c86270cb601bc001831508ee10bc164804904de2b9c19e834315f613441b882d280df01945794005894211dc0528003004203a400581610bfa001400b806f0c5634ec69c84611bb62a042a8816b158501be12c80b905e61ccc1b38ade800b0584250847700520294001802101d2057c32485fd086210bc002400b82c2128423b8029014a000c01080e902be19242fe8431085e01bc082800592d20acc6ed86910d32196c31782591a4a00144a1800b06d6257c19e8edc80df128423b8029014a000c01080e902be05842fe8967002e095c032862715e616dc1b584c1067a01bc34a8a7682c3128423b8029000600840748e4902bf255454c8a9b002e376c69e80b881d3008454a8e4901d101be1a780a5005210c423b842f1e5a01bc0c640e980060294014802112c611dc58385fd094203a456d8105802e095c29d8627079e16dc7b88eb281d3000c05280290042258c00b8a950c9211dc583842f0942019c164804904de2b941a187330d79019e0148963152a01945774049886210bc26082c904de012430f40238cfe37fa010c11f0e3a000a005c32100fa06c41b64003800611dc052800b14622ed47248ad3023e0db41b582f3067a008418f8c7b00e6008c1e682d70cca17b474c4023814a000c23b8bb51c920db4010831f18f60dac19e82f315a600a44d18015023e03e42f1865b04663abc5ff4021814a11dc0018bb51c920db40058a3115a600a44d18015023e17f407c85e30bde019463a84c10209002e23b80a500062b4c01489a3002a2ed4724811f06da0dac68c82f306420cf42fe8c7b01f2178c32d8eaf12222ffa001c0a5005211dc08f84a102be392403385fd000601bc612836d06d60bcc190833d0046058464289a51666002c00a8d63004215bc63783cf0886178c2f3839b16c217bc69d81751cbe03a45b38f6482c312840b089a118f22cbc2b785eb0cc63abc4888bfc82c3152c1d2402389422b3c56a8acb1bb61344348865b1e4a0b5a001c0a500ce057c7248649086210bc0018023098205841f184530c72164a0b0c53d06d9008e0018477014a019c2fe8029023e128401182650bce34ec0b580e988c208a46428d3718b1008e052815f005203a2001c477014a019c2fe815f0052047c250800300461a6c2f6826501d309b44ac40239a7211845b0854b16b9000e23b80a500ce17f4014811f0942000c14780e90d221a6c69d85f70bda09945678959139a2b5453d8ac5158e004c2a580230ff6013c0b08acb0b7607d40388a6d153d019e0af843104ba05ac0b88b2309fe0cb403341718c9211dc21785a9190e0d3c22b800880cf0294250811f086200a40af825d02d609a44ac8d35153e019c23086910cb605c41384067814a10c469a8a9f14f600a44ac8acf1c92019c32f8643071e3b1c138cac7051e09b60328ac880cf2b2c26a89cd00e63654033426987e609942f185e70cb634ec69c846108be2d745ad89eb07a60c041c782d884bb057c32480a5005210bc08f84a10b1213fc196825d07e609942f38d3b08c2117c21f8009098209a44d0806518e509a62a88c5700ca)))) (q (q (ReplayFast.packedGroup 6 0x8c018c08f0e8500be018829b006200bc14e8c10805f2e2c017834114d500c65c58ab3013e3044018802f166900c6559809f182200746248b8b0102264c2dc803119e2179c69d80f300de053462380a916ae01da037c0f31566027c60885b90102264c5c5803119e2179c69d85e30c662bdc624815300de307c2a18f2b18560a842208f1304f20e2c622406f81e6054c5928ab3013e30442dc808113262e2c0188cf10bce34ec57b82f3003a31241f9840f051e30ac789806f0a8e0e3462540f38102012c4c94031823e0d0455080311b61027e14c8c49171602044c98c35005e311c1a08293185611043ef809e8153311c6248ab3183e21e461a82991575027e70a8c1e805f02044c9802f0c9e3042017c081132616e404f8f3b029a00bc6d8409f84a22c3a040c08117160a6461a8293053a30ac624844107562aca04cc0f31e3102065c5803b112501de3df8c2a806700cc04f8f4d023e038c06e89e70dba020404c81191a1601dc01180eb01fe04140548e371882077410e80fa8153008c2128e010b3a0d7c35d8f88813f027c0838120813f027c05380810132046403b8d0b08ca10d41768742813300cc68584170006378408d85d7005d02060408033082e046c04f8de115fe10ea040c121020e132403b8d0b013203fc04089570e4a000c01184250a12070430386b10a121aa4057852b1bbe1d94127873c8103048408380ff084a1c9404086a90e8d020604c80ff1a1600cc03b84c90242041c39285090382181c358811f0046000c06e8425049e020430780990a12070430386b10c32047c011801901ea000c075842501521674295812d1cf23d7405782df131e0ffc74b40a98e7a35bc3b44081803203d40548081025a1d7439e85a11e1d04b6284859d0a5639e405782fb13210486001811f09920464685807700460374071841713c206e405381cd02423ab4127889b088e0542090c97b16e62a140c28b928233105c066407780ee00cc00841059ab209242c089d481f30f741ec815081ef27740a840f39d3610ea074c57d078902565e88bdb151e039c4fc40878cd204d2032c299008f011c02ec1b70089016654d8803176d00be02c802f0982000c2d88973186a012c4c9806517150166001804b184a021c017857f0b5e105c02e850300b2058c1534087800600bc2bf85af0096309420b827d00bb0d4444d402f8006012c001808708ee16f424984a1005e343c3ca8c0d1a560b3444d8141025900be04a805d005e309204ac4770b7a0254166816b0c8a03cc2654095810e000c04a80e90062309420b80f701be22cc76c8d2b000625cc48f85b906763f8207bc00308ee16f404a80e90062124c6f280f71db225cc7798b2081ef000c48f80f7054e1b342dc8b21127a1b4c0788eee81ef03dc07885bf12e6306207bc89b028216e44b985c9083d03a60018130812b000c5308c0d1561021e0018493010e06bc0078f4d0129021e001804b184a000c23b84931b6e30340e681cf07fa164c0438163138a05ca043ca21054e27a4536844b010e3f840a086d481a708746ea402381d2283414d80f71426285c4f789c9140e00740118a1501f204e46a68d268047281c00e80e9141a0a3c505844101a6251426489df024237fc011810f05e6151c1c640f981d2283425480f881ef03a414c8a0c81d3046450383e50232281c07483ff04be0464503810501d20ffc1e0815f01ee0a8c3898a0881ef04645038105141e0c8c07b8a13053a285c0a786510d263e144f7414f8232281c50980e9020a0f0450883af053a285c0a782c4820b284c08c8a0701d2041407b884f06e20b441ff815f0e26284c50883af04ee0aec0d582b10ea21eca0afca1314220ebc0748119140e0aec0018fc314c2251402086ee820b046450380e907fe0a7450b810502a310cc0018438820b04645038409020903a64f78119140e0aec074414f895627ba08cc119128a26344e4411984a227bc06989c8820b0a4c50983b9141503e62e0828f141503a60748945051a285414e8293142e0f9c50684ad141611046a187df0d221a6c3498a090c6617b467d8f1b13be14b44bc89c881d3019450640d39d2a281a066c2890006374205cc0030a9d00d604783930069028e051800f036902ce4a3877a814b11dc03c40958006228203cc003098901be22080f9021e13bc2f14067833a012c4c440498006055201bcdc507fa16a423385448063000c02540298b4239da005c9ff13e60c345d7400991361d8c7bc8210800b08dc38c4003812a00242d8800500063e54005834f051e0a6423b84a1023e025c04882f31ece00b2004c00500060024720800a801300147278005000600dc23b811f02a200241798029053205dc0f789111fe500a625080790059002604b800580de019c0048005069e16c423b81771a363924218842f000600a444d82e115d20b7c16e83e300720a4c52080f302ce032450e402980de019c00480050c9210c4217800308ee047c024817709420a4c0188047016602941f980291a82110434d8d630bda3c544a640b3808e05dc2508ae905be0f8c21f87ff014b330403289bc809301bc033800908ee00140bb864900060a4c02480319a0200c417086ec8093000c004800515da01bc023806512c100260378005069e16a4033843100063f1a002c06705e601bc3248431085e) (q (ReplayFast.packedGroup 6 0x5cc016800302ba063c37e874700ae1d0203ac003005a02e403a82be8173063c0124075945e3452016c157098212fc15d80b9092600dc001817302ba058c0a7824d1112036c796802d03e207240e585931b060a6409b82f300e904de49e80030096130425f8d17051e3d3c1bf8aff1f260b944dc81d30eb500b60ab84bf0982124c00182990172290c01b828f1a2e3d3c0a1802d05e6370c41c402d8096128401680850d16226c7a28fe50082258c40189a0805b0644715802d026e200c4cf414386d633b445583528173050c01bc0030d1e00dc25d80f90b5211d40b9847307fa02e47968539029a05a20afc15f02e500de23a80370ac9057e07c80f71e5a14e4729816882af053c24980030b62381c60d8888829f000c0f9414d911207ca0a2c55b01ed050e6e280030d1d001e5cf80071729050605f8531030503be07789cb05cd01961498064822f047c2a9811682733944702413583c6195a095c0cd172e104c208812a826323640a2813912cd04b62708ba682470f54040401d802e00744aa40fb8b1a03ea090c2f70f25039e17f80e6815710ac055411b8b4a066a08cc3df0675041626f87a08003129400040fb95f226ea07ac37906d503ce2d48565098e13dc28a40d7858e0092061c0410da502a616780a88163152461f40a99d3a009204fc585138a28840ea409d91360dac0174095972e0332046c00314c502063db8dc480fb38b415f40778dde0e1c3794063818610ea012c025009601f2012c02501022f6c7048a68804b2a3c08f807717ae018c4fc801901022f6c534832317a201cc5ea82f3004a2f4c69385e30cb60a4c5e2837106b20b5203bc06313f200945e9807701622e1a03bc02517a6018c4fc8a6912a201da040c06313f200945e98077051a020403189f9004a2f4c18985da810300945e9807d0102254428d8bd6810300940468bd280fb018c4fc802517a601de057898080c700945e9806317ae01dc28d808080ef018c03e80770bb501f608f804b136901de0128bd300ee2eac1848bd480ef00945e98e3317b60c2c5ea4063804a2f4c0318bd100fa0bcc17b807680fb2f5403e8bab00c62f447d48a8e811b147c5c3407d80c62f44547802517a601f423b8e3317b6193c1fb89810a3e2e1c51c8b17010e2ee4292863d0bda15ba043c3ff015101f603e80819c662f6a03eca8f17b20fcc0318bd1004a2f4c2a5807d0d560be203ec63b00c62f445478bd90a96193c4c08edf170e00541ff807d094228dc79681e480fb018c5e88a8f004a193c4c08edf170e0ffc5e98a39162e14940548bb880c700945e98063170e177c1234063951e018c2ef8bdb1dce0c944c0801517aa2f640128bd306162eac41186310bda372a031c3fb08ee01f441a806280fb0c941fd802508ee01f45e98bd517560c2411a407d823e36c409140779d462eaa012c09500ee047c06b802517b61f8c0404025810201f418e807d00ee047c04a89f9151e0f1c2f28cfb0bc616dc1fb8025130202041688881011a2ee47518bd7013a3ad443687f7099e133428c8e85090a021a046c07d00ee020401286c11d46055203ec09513f22f5418c809f00ef020404682f300ee01f407a80f319de08b2079c081011a0bcc03b807d01ea03cc5ed40f5819a09ac3b688ad087501f6040808d05e601dc03e8ea31c8d01de0468095045a00944c08bd7151e24e42f58ea900ed03ce5d5831517a90276012898117ae2a3c49c85e519f6178c2db83ed136a020416888811772102c43687f70bc2027428b8519091211042228156812b33b4040408d811a02040e1871a811b00944c0808105a22f5c547808d177224e42f185b71d6a21b474280550b96199a046c08106860094613831d06d10206046808117b60cb419480f2810302340128081151e025419589f9078e047c4da8c0d03c902560408bd109a20252079c0f313f102560128981151e005404a8bd7136a349a04acbd5004a26045478767170e2eac00a8cf11196079407a8bd881032f44268808d0bc6196c04a832b010227e204ac5eb0c5e0234179802513022eac00b8f08811b2f4404a8bdb011a27e407d85e30cb60c1a07dc08d13f22a3c04a8bdb004a0f1c08f89b503ca3034079408d804a2604547801501f62f5c4da8d2701f62f5c04a8bdb17a200944c085e30bd618bc046890b1755023632d8bd1012a03ec01289b513022a3c00a8bdb10ea2dd45ea808d120210045e2854b05222f6207dc09517a22f6c6778bab0606200c54740f587f63cb204ac09517a234644fc830117a90256012809503ca04644da4095812a34644fc409597a202545eb87790199025611a8bab151e101434f8b7509aa00944c089390bc6196c040c29317aa1f445e24025851a00942ed80fb1c8e009607d8ea9045a020414680fb13f22a3c7548bdb078e178c2db8ee717ae241458b840d012a0c741eb8bb9004a099c1b44095851a03ec7548094810303ec0408ea901ea2984751811f05e60c7404ac09517a903d60408ea917b62e1c28e8bd6810303ec4fc8bab010203d207dcd1917b62a945d580fb060633b45e840fb951e012c552816f175503d60a1871d151d03ce5d58bd1060a1c6a054c41502a10206040804b17562f44182809f823e176a040c08101860c7c7364081851a2a3c5d5899717b501de5eb862f17563c344c0406f812e) (ReplayFast.packedGroup 6 0x11dc002809d0b2a002411d8ff5004e090430e860b0006014406a80551a221e4407f8e7301361dba001c00908ee001404e859504763fd401382410c42173400184c5057601ac01d8f7a800b015c04c82cd0012005c10a8f31001208ec2168ff50009005e08f8477004e01e400b8a8705321c745ca4017801208ec570800308ee347c2c14005804e0012004c0850e72000c6f782cd01720bcc00185b108ee08c424784911d26347c6f784b9023e1284013807b018a02fc02481490a5a149c0048e4d0532024c066836b1ebe3f9400b4049800637bc01380491ece024414c800308ee08c46f78049168e047c25087110126038c3c484e91629038e0498b1308fe2a22062c003018901ee001807b018b07ac062407b800637bc15d87470e9608341ca807b0006047c23b84a1004e2fc45f78b55081a25b205cc02706da13fc05c4085800611dc0138def1a3e3a4c4ec848f059a038c0428097006208f2062c0c502b503ae5fa8bf70a962fba074c51d1535039e5f880e717c503960ef872081c711dc3e340cd97762ebc2748be8818b012c0018a74817f11dc04e80be811f13fc04740bb8a62155204ec0031b79026e23b82c900f1005e5f78bb1130e005c5de84e9176102660138024811b3d9c178404797362a2a016c477052e0a440168047013100b60b684f114ea02ea013c027013602340c740278136023404e804b0b6238342498fc501c605b425c85bd005a089412181f10da603a413e8dcd1a1e03340728db70b1a03ec1478d83022211ec0628027137103a60b5802c81c7026c04e86451db2037c0b58dcc819b0d5413e8fda813b026c0468ef2813730f404d86d3033a1d22046c4770136064c249800308ba131404684c305760274722810703b6061c0ae816316de186a04ec09b0326124c001845d011a3a4c68f84c505761c8c0c981ef013a038c066874681c737940b180e501d609f46f140cd8e6e3cc439c40bf8006347c0dd409b813616c40018649113e05b476c80dd017e05b42358471148a11240eb40bf8136000c44f85b1069e0aec0b6824f1f2e083204dc0e30136033405f40e38136192c0f5824f076903363268e0d076902fe04d8747019a1d043a4872f0e4a015465f84850b3a1d2c05f8531028d026e0668ff91c1a038c117809b0e821d243978055057a12142d185090cf219d43058133027607dc0df40e38c961c92066c0e31ff236b40ae8e5301fe38e43ab87470e4a1cbc65f8e750e96033430440e39ff2394c07f8757075a02dc10640cd8c2607ea04cc16d013102ee0ad86d2814b04c44e040a39fc200ba04fc5b71e6902561ff8f2c81130fcc07e408198a22d2a031c053032e359a02dc037010217241fe8151082e03e4010802f166e1c8a01ccb85138d00de031803707fa05445cb8f2d1ca60544208841501f205b40af817300c215f42d6816901ca016c0f78e25041d00de01c803707fa05443bc8b9700c605b40794039806e02241fe81510ef20bcc5cb8547082a104c0b681db0042109421d8e9d023e00e4660875f15da00546ff810f18e211041498ca0806f02240318037059d022603183fd02a22e5c3bc8f2d02da00842d585b31c420f0c0f780dd1d12036405d406382460ff400181f3048a051404a40218caa213c031800312de02941fe80f90f6e027c0718e6500420a7c1458e9701ca037c0748380804300841fe80630006038c06684170f6e195474b86c301ca03ac0b18c371d7e02246d2402187fa027c1dd80f70a5e018c00180e30146033420b84131f5e1edc1aa84eb084a008471f81db14861b0c0ec815d034214a435886b90c22188c10b8ff103f21df2071c06300061edc6e280630006027c07c80a507aa3a2c7744021819a105c03180030f6e0084744812301c6365c6e24021813e018c00187b7014a0ff40108e211b89028e04f8063000632fc040409f884a0d540318003014a25bc42780cd07fa3ebc209836d013e028c07a87b90f3a065c078871881eb13ac07a879f023a1424283877510d61eba08ec52318721adc15d867d055e35fc3da40f589d637242b982c30cf230e435985090a0e14a40ed80f501e238fc3b740f58e2e21ac38340a38caa018c001896f01f2213c052835507fa13ac21282a1059e0a7c13b828b1f260a8474e8671014615d472d40a38ce21ee40518617164d028e2a685a6813f027c06684130caa018c001896f07fa3ebc15d82271d39027e04f865500c6000c4b783fd1f5e03e442780a5053e0b3c15c80eb01e9027e147802480c7018c1fe843b123e04ac01b4033882e05440198157044a052c0f9403382ae089421281610066000c04f816b1b5a11e204fc03302ae0ffc0b0811f044a0472019c43b0b5205840198157044a053c1ff83fb07b605ac05184bb0f2a35446d4809f03aa1c045908a6d06720662051ce0f02ee028c6f0416182ae08947fa415787f615a20a7c3fb044615a20a6cd4d01f9050e1118e20826f14240f1859a82173d9c7bd40f18216394a047c08f0455031e0788d58817306f4582400b93fe002c5d840a5800605fa03ac44b03cd018615b828f0571015e15d80a4806f000c0f8803700c202e403a82c900ad02e600180b8806f000c0f88477000603e40b98037017335e40f94037838e00dc016807502d2130425d80c70409018600183fb097a28ec03081f280af))) (q (ReplayFast.packedGroup 6 0x84026806500de07140c9800880cb076c527405d8ac6138c287405b86d221ea00ac47d10f632fc2b480211fea009c00a40598b5613946fd833909be046202bc4951dd900e63ab8038804b10947cb4015801200942e78002801305b400a8009004a000c2538b3c802b3aa400a403d8da200f4069400380061d22028c00300b5013e00181168097000c03f4049800602da023c003093d01160018b6c807b000c36c402d80060f5200ec003181d001e72680451222393404b8327065e0bcc0b68d19006e00740138009007a081c388802d051e001c5388155002e01dc2d982c7010607b2016c02d0049001e21080ff007a064472682bb051e09d45388d2115d23b4c0f785850b66383406783610d4a0ea408a800700a2090c059401d806e05b404b832f0ec2022c27581db004e012400e82570c4e16dc025804715162efc09f897e809734641978191006e05b43b0832705e6022c27581db00ae012c3888be1009e2a5a02bcd19065e064419382f3006e25544c186af009f048409488f10e9d012e270849b152101265d98a89025a25f201ec11f069604a2016c00300ad0056149802d02da002401e804900962a5c5e58989002a3b42025c00305320094016816d009500f602c829305320094016816d00123854146805d007a05ac02780eb0c2a1f7a02cc00305320a4c016816d06e6009401e82b5109a01646bc817302ba076c1d8405980060a64035403d800602a406c803c809300b40b68009009203aa01ec003058100b653a8059007a0194016800880cb262400a845905262f2c0758ed0807b000c385815b0de200f401684a70011016654b80e91509013e5e1854b1779012e02b80088093000c14c8057004900ee001843a802f00ec112804b12e607cc00b403b809600ec036804f0ad213e4024800305e6009c02c86d9004a0a6404e4059800607cc097404f807601b478b856909ee13e40b985c91aea033c11081f101be14d40b48b390315012601d806d1c4615a41978327065a2ba400182f30876009c44d80b0807711f4013856909f20bcc0018d79009607cc4b9812f01b22bd200cc003003100e600180a88057000c36c804e803700244aa8a891bba29e200ccff70e05004e04b82f3065a0164179832b0642004c401800907de25f45d88bad002a152c26884f50d5a17b4044401386420cac179800907de012c08f8dff1762274c5d640098012004c4c58a990032012c08f801b05e60cac6ff8bb48037025c004401997d6004c4c5802b176a01945fa801b17d600ac00c8bb4805700ac5fc8a990026262c004804b1d56047c7708be280570c3c54c801313160a346ff4013802600ec052800900562a9401c402b802600ec052803917d6004c5fa80190037146c5fc40199c660022009c013176a1e1454c4013800600247198bf907fe20d45f18bf11d460bcc6778beb05262a645e680150a3e2e4421b8b1d024a24445bd8edb1dae2402004c01900122fd454c8a0100262ed401b8f5d17f10026004842512ca2a6400d801380122a6401580a510ee2fd4500898b002602bc5f58d270532178c2f280250b6e196c67d87eb17823aa45fc8049063a039a024ca01060e04f45f1402b80060064500803717f210ec08f83c70bc616dc015803d85320092015c019010e025403d40199722280400480ad13150026500804b00122fac0158bf5003214845c8401994022a6400c8905163a012c0048beb00562fd470a8bc1023e349c04f85e28057047c0328a9911ae2ed2004c00900ca0122004c04b023e280454c80090c6217b401e400980560a64004402b94022a64025811f004a002470a80451d522fe41e385e30b6e00ac03dcbc1163a23941498bcc8093012c54c811f00371c745da4009976a280400d8d2517f200845fa8a4d04ad00160ed81e08007000c02580090092026403d85b1000a01f2049c88f1a41020e2c78a5c80f7000c0f940498092000c00bc0c3002d01a6025898680a7014c0344079843602ea03ac1070219002615d800880d30b0c129806880e711dc73e829b013100be7f0809700ea00ba036c02708ee02dc14d802480d702dc012404f8d9e1b6c70986d6808712045fd403d90ee3c5200fc0930072007c38e8af11a7d007e0498a89003e2d4201cc2631769007e0a687ee801b007c0ed800d0b660aec025803b00d601b439c401f801a16cc7fa800d0096047c0178299004e2e345c0830915e9003614783bd008a008453a8d19003e01ec03c83bb1d52012c08f8f67058e00341b78e9106fa16142c3853f167604241b4816901060bcc013809300720804039803d1bfe16d45d4804f16a100f65418a99151a1cac544400d804229d468c81db077a01144bb802b010a01ec754807907760d540258f6709d60b3404d800d09fe05ac10f820303fa0d8c0f78b3f1f4a141401e87e70e7100f601d803d0a161642006c11f007609340b981630412010c01e800d0b2e04d405e859302f6144c2c840438086027601c85f10196049a04dcf670191021603d83bd1ece01141478e8b0f8625da03dcf67063e1db403c83bb0042012c03d815304c214dc2b3804d197e166203dc02105e901e6010816d14e9001e0038b6a80d7000c3a44057894e1d22004c099059a0024024c003182d005e013897a80131d1c001802701863cf433d8ce90271001623b8d148007) (q (ReplayFast.packedGroup 6 0x1b4a000c001000e1ce46bc85b306c61c5412781eb043e12bc00585970e821c943b8872f00aa12141178140800b0004002800e800f001c3a080550006067c004823b1fea00a2005c001000a1d2a003c003033e002406b8001801600040c98739000600240064001800e0894000874a800f001c001874700da05cc0ae8d770bfe19f449e8dc8800f0004005800300121d1c0368703044a02ac79e83610d9219e426c86b30df2222c09b40018e8e000c00083951af500060008747072a002c3648027008201a2000c00b0e8e000c00480011e7a36cc33b85d5000e065c37c83950022034437d4007800600243a38f3d0cea17e40008361072a00540034011843e092c2bf8e6f034e0042003c00b0df900060f580030e8e0d841ca8001032e000c02987468003002c003800300121d1c00086f88017002c00983950e8d004e0098017044a1d2a00bc00b002601b400c8e0d000600243a3817302ba005c2e485d901fe02ac7bf81c90c960e543964019800e1d1c1c483950eaa084c3ad401780da004c0b9815d1c1a000c0048747002e3c5c5b7401780da004c0b9816502ba005c00c85690aba07c40898c20802f004c7068747000600245b740138006002439c819f001b2c2c3a3400b80da1d1c00180130e7237a410a8d710d02188c005800d0d061ce4001811b0431004e706800d001600ac3a380ab00050036005800700061d1c00680ab0da9003600b800b8016000c3258739033e00e2005c00700da002c393800d0e5a004c2e481f1003308946ba80df019e15a429984f91d2d004e0058747000635c4340862300da1ce40cf8de90f1e08543418720801b1d1c0018d7100161a0431186770baa361439c8e0d01a21c82005c747000605d4003800900033dfc284822f1ae219dc34486790d66182c20d86750b460d840f181bf122a3e6409b8f7709a601c421481030be61a1c30284f5034a00042ab40078e8e000c0048393076e1a043118019000e1ce46eb82150016004c00681db0cf61a7433a85f900da05cc0ae8469090e06540128178800f002c00c8013001a076c3a3835b000600241c983b70cea17e42e48015000e1c0a00ac48700c615cc0ac817c8017004c00681db00161d1c001800907260edc33b868900361ce42e480148037000c009800d003200e43a3835b00da0aac52a80e5042a1a0a00cc013001a076c0058747000600241c983b70cee1a240cf87390b9200540038018802b192c706872d00f21c82009c0270e8e000c004839300360d6c00a8013085213cc772401b884e120c45240158e8e000c0048393076e00340f486770d1201e401e86cb0d9d004e3a38003001200341ad8013008a3b92009c39309da147419880431149003e003874a801b000c00480350e8d002e007800b03b60032005c00b0e8e0e443a5400b8006002c3a3835b00120e4c1db86790d6601b411285c903b6222c11c400f80061d1c0048393076e19e4359835b05e614240dc80970d9a07c4295802308563efa006c003001236cc3a3400b8e8e0d6c001873903be03b2004c0491cf60aec7138745001238b439c4009800a1d2c01380c0800f0bcc04b8547011d0016013800d0016002400383691abe00841de85ab08fa159c29985351c463c5c6aa8e8b058e036465f808502e605a4673800f0316055400285c7067a07cc37f400f943614b40c080ef06a5003601385ab0786037c005847d0ace14cc29a8e231e2e35547458d5f00120b1c06c8007001e05a40c5800d0a5a02847f084b100a21522007cb29001711f4003800f012e0364013800b0e85003e06c8cbf000e0da40078015001216ac009855b009a38bc0f781c503960b1c02340138b56158c29c800f000e025c00a801d004e101c0094015801e001c00485ab197e0b1c0f981ef002a0ef41b48599009a158c6fd853903fe3b54174804b1ece0cd47d64015801e32fc0f780150286024a00ac007012e009c7f0803113f9003e0038097197e0054391801b01b2003c00385ab16a60da402e804d007d006e65f8015000e079a007c00f002b001c037400f801e16ac0638722801f001c2d5800f01ba029c2f4400f801e0754026800709ca06a400480d9197e0b1c2ac8369005d003e289800f000e0da42d989730145003e0078ff50b56031a007c5ab018e36a40078405020e006c0c980148037001c04b4015823e008c5c68a85096e2e02007cda90a1a1404003ce8b01b232fc0078007042e3fd40138b7f005a254a003c00f000e11f42d58cbf01b2002400681f31d16009c01b84f902aa004e0f9811f03de151c08380750d6a3f7c00f400f801216ac65f80d9058e004c00780b501c20d8c23e8d5f1a9e37ec0b58017002a041402f84cb067100560858033030d004e00482c701b202440398058801316ac2a380d910f63a3c06f801508fa0a7c0048363009e353c2b18dfb0f9a14cc0b5801700c238ec009833900b202340078eb102a9004e01380131c2a006a027c87b00120d8c06c847d053e005474780db0b560c7c2ad8d0d009e106445482851841013e2d580150ab6036423e829f1d1e036c43d8009063e343427b84f900ae164c01087611a32037c65f854702023fd40018027051622ec00b8e97003e013c04040098e86025c06c847d053e3a3c06f887b0b5600246fd8d4f0f9a143c17582b6801321ec02d8015197e) (ReplayFast.packedGroup 0 0xc00287430002011401d80c300ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23011 : (runProg 6 (evenMask 217) (s23011,get4 s23011 0) p23011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h26 h36 h70 h76 h82 h88 h90 h100 h102 h110 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have u86 := (R (R (R (R (R Z5330 u22 22) u26 26) u36 36) u90 90) u100 100)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have u69 := (R u102 (R u86 (R u70 Z283 70) 86) 102)
  have u72 := (R u102 (R u86 (R u70 Z289 70) 86) 102)
  have u66 := (R u102 (R u86 (R u70 Z292 70) 86) 102)
  have u78 := (R u102 (R u86 (R u70 Z293 70) 86) 102)
  have u8 := (R (R (R (R (R Z4816 u26 26) u36 36) u72 72) u90 90) u100 100)
  have u14 := (R (R (R (R (R Z5105 u26 26) u36 36) u78 78) u90 90) u100 100)
  have u16 := (R u15 (R u14 (R u12 Z759 12) 14) 15)
  have good : Claims4 f s23011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6019,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1482,(R Z7093 u88 88),Z1482,Z1482⟩,⟨(R u113 Z2572 113),Z7596,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3553⟩,⟨⟨(R u65 Z447 65),(R Z6373 u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1897 u33 33),(R Z7201 u82 82),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2808 63),Z7761,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3764⟩,⟨⟨(R Z939 u17 17),Z6618,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2143,(R Z7284 u82 82),Z2143,Z2143⟩,(R (R Z3015 u90 90) u124 124),(R (R Z5428 u26 26) u90 90)⟩,⟨⟨Z1167,(R Z6799 u88 88),Z1167,Z1167⟩,⟨(R Z2344 u110 110),(R Z7502 u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R u127 Z3250 127),(R (R Z5709 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6147,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1530,Z7121,Z1530,Z1530⟩,⟨(R u113 Z2636 113),(R Z7656 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3618⟩,⟨⟨(R u79 Z551 79),Z6422,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1977,(R Z7220 u82 82),Z1977,Z1977⟩,⟨Z2859,Z7798,Z2859,Z2859⟩,Z3829⟩,⟨⟨Z971,Z6651,Z971,Z971⟩,⟨Z2166,Z7335,Z2166,Z2166⟩,(R u60 Z3091 60),(R (R Z5509 u26 26) u90 90)⟩,⟨⟨Z1235,(R Z6844 u110 110),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7518 u88 88) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 (R u60 Z3271 60) 63),(R (R Z5767 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z6199 u82 82),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R Z1631 u16 16),Z7146,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2706 49),(R Z7674 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3663⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z6527,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,⟨(R u8 Z2040 8),(R Z7242 u82 82),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2902,Z7825,Z2902,Z2902⟩,Z3875⟩,⟨⟨Z987,Z6711,Z987,Z987⟩,⟨Z2212,Z7381,Z2212,Z2212⟩,(R u127 Z3165 127),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1366,Z6881,Z1366,Z1366⟩,⟨(R Z2502 u110 110),(R Z7537 u88 88),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3325,Z5823⟩⟩,⟨⟨⟨(R u8 Z359 8),Z6275,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z7168 u110 110),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7714 u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3703⟩,⟨⟨(R u79 Z745 79),Z6567,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2113,(R Z7265 u82 82),Z2113,Z2113⟩,(R u113 Z2953 113),(R (R Z5248 u36 36) u100 100)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z6759 u82 82),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z7452,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,Z3221,(R (R Z5578 u26 26) u90 90)⟩,⟨⟨(R u12 Z1402 12),Z7057,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u113 Z2534 113),(R Z7554 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467,Z5983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6027,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1493,Z7109,Z1493,Z1493⟩,⟨Z2594,Z7631,Z2594,Z2594⟩,Z3574⟩,⟨⟨Z455,(R (R Z6387 u88 88) u110 110),Z455,Z455⟩,⟨Z1911,(R (R Z7205 u82 82) u88 88),Z1911,Z1911⟩,⟨(R u63 Z2820 63),Z7768,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3773⟩,⟨⟨Z949,Z6627,Z949,Z949⟩,⟨Z2147,(R (R Z7289 u82 82) u110 110),Z2147,Z2147⟩,(R u63 (R u60 Z3025 60) 63),Z5439⟩,⟨⟨(R Z1179 u88 88),(R Z6803 u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u14 Z2352 14),(R Z7506 u88 88),(R u14 Z2352 14),(R u14 Z2352 14)⟩,(R u127 Z3256 127),(R (R Z5713 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6159,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1553,Z7126,Z1553,Z1553⟩,⟨(R u60 Z2658 60),Z7661,(R u60 Z2658 60),(R u60 Z2658 60)⟩,Z3633⟩,⟨⟨(R Z562 u76 76),Z6442,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2004,(R Z7228 u82 82),Z2004,Z2004⟩,⟨Z2872,Z7806,Z2872,Z2872⟩,Z3847⟩,⟨⟨Z975,Z6667,Z975,Z975⟩,⟨Z2176,Z7340,Z2176,Z2176⟩,(R u60 Z3095 60),(R (R Z5515 u26 26) u90 90)⟩,⟨⟨Z1274,Z6858,Z1274,Z1274⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7523 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3292 127),(R (R Z5773 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R Z6215 u82 82),(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨(R Z1653 u88 88),Z7151,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2727 113),Z7680,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3684⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z6539,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u102 Z2059 102),(R Z7250 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2910 u88 88),Z7832,(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R (R Z5208 u26 26) u90 90)⟩,⟨⟨Z1004,Z6738,Z1004,Z1004⟩,⟨Z2223,Z7389,Z2223,Z2223⟩,Z3182,(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1375,(R Z7041 u82 82),Z1375,Z1375⟩,⟨(R u49 Z2509 49),(R (R Z7542 u88 88) u110 110),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3394,Z5828⟩⟩,⟨⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R Z6295 u88 88),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨(R Z1791 u33 33),(R (R Z7174 u82 82) u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u102 Z2782 102),Z7743,(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3722⟩,⟨⟨(R u79 Z750 79),Z6579,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2125,(R Z7271 u82 82),Z2125,Z2125⟩,Z2961,(R (R Z5270 u36 36) u100 100)⟩,⟨⟨(R (R Z1075 u69 69) u81 81),(R Z6763 u82 82),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z7470 u110 110),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,(R Z3228 u110 110),(R (R Z5585 u26 26) u90 90)⟩,⟨⟨(R u60 (R u12 Z1414 12) 60),Z7067,(R u60 (R u12 Z1414 12) 60),(R u60 (R u12 Z1414 12) 60)⟩,⟨(R u49 Z2543 49),(R Z7558 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493,Z5995⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z6119,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1497,Z7113,Z1497,Z1497⟩,⟨(R u113 Z2621 113),Z7647,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3589⟩,⟨⟨(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R Z6395 u88 88),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z506 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R u102 Z1956 102),(R (R Z7209 u82 82) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2840 127),Z7781,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3810⟩,⟨⟨Z960,(R Z6638 u110 110),Z960,Z960⟩,⟨Z2151,(R Z7309 u88 88),Z2151,Z2151⟩,(R u127 Z3062 127),Z5458⟩,⟨⟨Z1189,Z6823,Z1189,Z1189⟩,⟨Z2360,(R Z7510 u88 88),Z2360,Z2360⟩,(R u127 Z3261 127),Z5727⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6167,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7135,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2686,Z7666,Z2686,Z2686⟩,Z3641⟩,⟨⟨(R u12 Z581 12),Z6459,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z2024,(R Z7232 u82 82),Z2024,Z2024⟩,⟨Z2882,Z7811,Z2882,Z2882⟩,Z3858⟩,⟨⟨Z979,Z6683,Z979,Z979⟩,⟨(R Z2183 u110 110),Z7360,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u63 Z3128 63),(R (R Z5527 u26 26) u90 90)⟩,⟨⟨(R (R Z1283 u81 81) u90 90),Z6864,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2475,(R (R Z7527 u88 88) u110 110),Z2475,Z2475⟩,(R u127 Z3299 127),(R (R Z5778 u36 36) u100 100)⟩⟩,⟨⟨⟨Z300,(R Z6223 u82 82),Z300,Z300⟩,⟨Z1712,Z7156,Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z7685,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3690⟩,⟨⟨(R (R u14 (R Z695 u6 6) 14) u16 16),Z6551,(R (R u14 (R Z695 u6 6) 14) u16 16),(R (R u14 (R Z695 u6 6) 14) u16 16)⟩,⟨Z2083,(R Z7254 u82 82),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z7838 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z5224 u26 26) u90 90)⟩,⟨⟨(R (R Z1017 u82 82) u88 88),Z6747,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2240,(R Z7401 u88 88),Z2240,Z2240⟩,Z3197,(R (R Z5562 u26 26) u90 90)⟩,⟨⟨Z1388,(R Z7045 u82 82),Z1388,Z1388⟩,⟨(R u49 Z2515 49),(R Z7546 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434,Z5958⟩⟩,⟨⟨⟨(R u1 Z414 1),Z6338,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7183 u82 82),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u86 Z2792 86),Z7749,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3747⟩,⟨⟨(R u79 Z794 79),Z6594,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2135 u97 97),(R Z7275 u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u60 Z2977 60),(R (R Z5274 u36 36) u100 100)⟩,⟨⟨(R u86 (R u70 Z1122 70) 86),Z6772,(R u86 (R u70 Z1122 70) 86),(R u86 (R u70 Z1122 70) 86)⟩,⟨Z2300,Z7481,Z2300,Z2300⟩,(R u63 Z3235 63),(R (R Z5611 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1444 u76 76) u90 90) u124 124),(R Z7084 u88 88),(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2547 49),(R (R Z7562 u88 88) u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3500,Z6003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6131,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1504,Z7117,Z1504,Z1504⟩,⟨(R u113 Z2632 113),Z7652,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3614⟩,⟨⟨Z512,Z6411,Z512,Z512⟩,⟨(R u102 (R u70 Z1963 70) 102),(R (R Z7213 u82 82) u88 88),(R u102 (R u70 Z1963 70) 102),(R u102 (R u70 Z1963 70) 102)⟩,⟨(R u127 Z2849 127),Z7789,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3816⟩,⟨⟨(R Z966 u81 81),Z6643,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2155,(R Z7315 u88 88),Z2155,Z2155⟩,(R u60 Z3082 60),(R (R Z5469 u36 36) u100 100)⟩,⟨⟨(R u8 Z1199 8),Z6829,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨(R Z2369 u38 38),(R Z7514 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3267 63),(R (R Z5762 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,(R Z6186 u82 82),Z139,Z139⟩,⟨(R u127 (R u79 Z1599 79) 127),Z7140,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2697 u100 100) u124 124),Z7670,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3647⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z6471,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z2029,(R Z7236 u82 82),Z2029,Z2029⟩,⟨Z2886,Z7821,Z2886,Z2886⟩,Z3864⟩,⟨⟨Z983,Z6702,Z983,Z983⟩,⟨(R Z2187 u110 110),Z7377,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u127 Z3154 127),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1341,(R Z6874 u110 110),Z1341,Z1341⟩,⟨(R Z2479 u16 16),(R Z7532 u88 88),(R Z2479 u16 16),(R Z2479 u16 16)⟩,Z3320,(R (R Z5783 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z6255,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1736 u33 33) u36 36),Z7161,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨Z2753,(R Z7693 u110 110),Z2753,Z2753⟩,Z3696⟩,⟨⟨(R (R u15 Z741 15) u16 16),Z6558,(R (R u15 Z741 15) u16 16),(R (R u15 Z741 15) u16 16)⟩,⟨(R Z2108 u33 33),(R Z7260 u82 82),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2943 113),(R Z7845 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z5232 u26 26) u90 90)⟩,⟨⟨(R Z1021 u88 88),(R Z6754 u82 82),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7445,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z3208,(R (R Z5569 u26 26) u90 90)⟩,⟨⟨Z1393,(R (R Z7049 u82 82) u110 110),Z1393,Z1393⟩,⟨(R u113 Z2526 113),(R Z7550 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3460,(R Z5974 u88 88)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z6362 u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1892 u33 33) u38 38),(R (R Z7188 u82 82) u88 88),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u102 Z2796 102),(R Z7755 u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3760⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z6603,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2139,(R (R Z7279 u82 82) u110 110),Z2139,Z2139⟩,Z3008,(R (R Z5418 u26 26) u90 90)⟩,⟨⟨Z1151,(R Z6793 u88 88),Z1151,Z1151⟩,⟨Z2339,(R Z7498 u88 88),Z2339,Z2339⟩,(R u63 Z3245 63),Z5643⟩,⟨⟨Z1469,(R Z7088 u88 88),Z1469,Z1469⟩,⟨(R u49 Z2551 49),(R Z7566 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3536,Z6011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6022,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1483,(R Z7094 u88 88),Z1483,Z1483⟩,⟨(R u113 Z2573 113),Z7604,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3555⟩,⟨⟨(R u65 Z449 65),(R Z6375 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 Z1899 102),(R (R Z7202 u82 82) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2811 63),Z7762,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3765⟩,⟨⟨(R Z940 u17 17),Z6619,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2144,(R Z7285 u82 82),Z2144,Z2144⟩,(R (R Z3017 u90 90) u124 124),(R (R Z5430 u26 26) u90 90)⟩,⟨⟨Z1174,(R Z6800 u88 88),Z1174,Z1174⟩,⟨(R Z2345 u110 110),(R Z7503 u88 88),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R u127 Z3251 127),(R (R Z5710 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6150,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1535 86),Z7123,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2645,Z7658,Z2645,Z2645⟩,Z3619⟩,⟨⟨(R u79 Z555 79),(R Z6435 u110 110),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1978,(R Z7225 u82 82),Z1978,Z1978⟩,⟨Z2860,(R Z7799 u110 110),Z2860,Z2860⟩,Z3830⟩,⟨⟨Z972,Z6655,Z972,Z972⟩,⟨Z2170,Z7336,Z2170,Z2170⟩,(R u60 Z3092 60),(R (R Z5510 u26 26) u90 90)⟩,⟨⟨(R (R Z1259 u17 17) u26 26),Z6846,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7520 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3272 63),(R (R Z5768 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),(R Z6203 u82 82),(R (R (R Z188 u66 66) u72 72) u76 76),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨Z1644,Z7147,Z1644,Z1644⟩,⟨(R u49 Z2707 49),Z7677,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3665⟩,⟨⟨(R u79 Z656 79),Z6534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u8 Z2050 8),(R Z7247 u82 82),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2907 u88 88),Z7826,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3880⟩,⟨⟨Z988,(R Z6731 u82 82),Z988,Z988⟩,⟨Z2217,Z7382,Z2217,Z2217⟩,(R u127 Z3166 127),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1369,Z6883,Z1369,Z1369⟩,⟨(R Z2503 u110 110),(R Z7538 u88 88),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3326,Z5824⟩⟩,⟨⟨⟨(R u8 Z363 8),Z6283,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7169 u110 110),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7716,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3704⟩,⟨⟨(R u79 Z747 79),Z6570,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2115,(R Z7267 u82 82),Z2115,Z2115⟩,(R u113 Z2955 113),(R (R Z5258 u36 36) u100 100)⟩,⟨⟨(R u86 Z1051 86),(R (R Z6760 u82 82) u110 110),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2269,Z7461,Z2269,Z2269⟩,(R Z3224 u110 110),(R (R Z5580 u26 26) u90 90)⟩,⟨⟨(R u60 (R u12 Z1404 12) 60),Z7061,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7555 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3488,Z5990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6102 u82 82),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1494,Z7110,Z1494,Z1494⟩,⟨(R u49 Z2597 49),Z7632,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨Z459,(R Z6390 u88 88),Z459,Z459⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7206 u82 82) u88 88),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u63 Z2826 63),Z7771,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩,⟨⟨Z950,Z6630,Z950,Z950⟩,⟨Z2148,(R Z7290 u82 82),Z2148,Z2148⟩,(R u127 Z3056 127),Z5440⟩,⟨⟨(R Z1180 u88 88),(R Z6804 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2354,(R Z7507 u88 88),Z2354,Z2354⟩,(R u127 Z3257 127),(R (R Z5714 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6162,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7131,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u60 Z2665 60),Z7662,(R u60 Z2665 60),(R u60 Z2665 60)⟩,Z3635⟩,⟨⟨(R u12 Z569 12),Z6447,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z2009,(R Z7229 u82 82),Z2009,Z2009⟩,⟨Z2875,Z7807,Z2875,Z2875⟩,Z3848⟩,⟨⟨Z976,Z6671,Z976,Z976⟩,⟨Z2177,Z7341,Z2177,Z2177⟩,(R u60 Z3096 60),(R (R Z5518 u26 26) u90 90)⟩,⟨⟨Z1277,(R Z6859 u110 110),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7524 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3293 127),(R (R Z5774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R (R Z6219 u82 82) u110 110),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z193 u66 66) u72 72) u76 76) u100 100)⟩,⟨(R Z1654 u88 88),Z7152,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2731 113),Z7681,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3686⟩,⟨⟨(R u14 Z690 14),Z6542,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z2064,(R Z7251 u82 82),Z2064,Z2064⟩,⟨(R Z2911 u88 88),(R Z7833 u110 110),(R Z2911 u88 88),(R Z2911 u88 88)⟩,(R (R Z5212 u36 36) u100 100)⟩,⟨⟨Z1005,Z6742,Z1005,Z1005⟩,⟨Z2236,Z7390,Z2236,Z2236⟩,Z3194,(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1376,(R Z7042 u82 82),Z1376,Z1376⟩,⟨(R u49 Z2510 49),(R Z7543 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3395,Z5853⟩⟩,⟨⟨⟨(R (R u8 Z378 8) u16 16),Z6298,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1808,(R Z7176 u82 82),Z1808,Z1808⟩,⟨(R u86 Z2783 86),(R Z7744 u110 110),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3742⟩,⟨⟨(R u79 Z751 79),Z6583,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2130 u97 97),(R Z7272 u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z2965,(R (R Z5271 u36 36) u100 100)⟩,⟨⟨(R u86 (R u70 Z1110 70) 86),(R Z6765 u88 88),(R u86 (R u70 Z1110 70) 86),(R u86 (R u70 Z1110 70) 86)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z7472,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,(R Z3229 u110 110),(R (R Z5598 u36 36) u100 100)⟩,⟨⟨Z1425,Z7072,Z1425,Z1425⟩,⟨(R u49 Z2544 49),(R Z7559 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6122,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1499,(R Z7114 u110 110),Z1499,Z1499⟩,⟨(R u113 Z2622 113),(R Z7648 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3591⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R Z6398 u88 88),(R (R (R Z509 u66 66) u76 76) u90 90),(R (R (R Z509 u66 66) u76 76) u90 90)⟩,⟨(R u102 (R u70 Z1957 70) 102),(R (R Z7210 u82 82) u88 88),(R u102 (R u70 Z1957 70) 102),(R u102 (R u70 Z1957 70) 102)⟩,⟨(R u127 Z2841 127),Z7782,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3811⟩,⟨⟨Z961,(R Z6639 u110 110),Z961,Z961⟩,⟨Z2152,(R Z7310 u88 88),Z2152,Z2152⟩,(R u127 Z3063 127),Z5463⟩,⟨⟨(R u8 Z1190 8),Z6824,(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨(R u14 Z2361 14),(R Z7511 u88 88),(R u14 Z2361 14),(R u14 Z2361 14)⟩,(R u127 Z3263 127),Z5740⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6171 u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7136,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2694 u100 100) u124 124),Z7667,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3642⟩,⟨⟨(R u12 Z585 12),Z6461,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z2025,(R Z7233 u82 82),Z2025,Z2025⟩,⟨Z2883,Z7817,Z2883,Z2883⟩,Z3860⟩,⟨⟨Z980,Z6687,Z980,Z980⟩,⟨(R Z2184 u110 110),Z7361,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u127 Z3151 127),(R (R Z5528 u26 26) u90 90)⟩,⟨⟨(R (R Z1285 u81 81) u90 90),(R Z6865 u110 110),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2476 u16 16),(R Z7528 u88 88),(R Z2476 u16 16),(R Z2476 u16 16)⟩,(R u127 Z3300 127),(R (R Z5779 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 (R u8 Z308 8) 15),(R Z6227 u82 82),(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z7157,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2744 113),Z7687,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3691⟩,⟨⟨(R u15 Z731 15),(R Z6554 u110 110),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2104 u33 33),(R Z7255 u82 82),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2921 49),(R Z7839 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z6748 u82 82),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2241,(R Z7403 u88 88),Z2241,Z2241⟩,Z3199,(R (R Z5563 u26 26) u90 90)⟩,⟨⟨Z1389,(R Z7046 u82 82),Z1389,Z1389⟩,⟨(R u49 Z2518 49),(R Z7547 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3437,Z5959⟩⟩,⟨⟨⟨(R u1 Z415 1),Z6343,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z7184 u82 82) u110 110),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u102 Z2793 102),(R Z7750 u110 110),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3756⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u78 78),Z6595,(R (R (R Z810 u72 72) u76 76) u78 78),(R (R (R Z810 u72 72) u76 76) u78 78)⟩,⟨Z2136,(R Z7276 u82 82),Z2136,Z2136⟩,(R u60 Z2979 60),(R (R Z5276 u36 36) u100 100)⟩,⟨⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z6774,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2302,(R Z7489 u88 88),Z2302,Z2302⟩,(R u63 Z3239 63),(R (R Z5613 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z7085 u88 88),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2548 49),(R (R Z7563 u88 88) u110 110),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3503,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z6135,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u14 Z1510 14),Z7118,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u113 Z2633 113),Z7653,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3615⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6414,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u102 (R u70 Z1966 70) 102),(R (R Z7214 u82 82) u88 88),(R u102 (R u70 Z1966 70) 102),(R u102 (R u70 Z1966 70) 102)⟩,⟨(R u127 Z2850 127),(R Z7792 u110 110),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3817⟩,⟨⟨(R Z967 u81 81),Z6646,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2156,(R Z7317 u88 88),Z2156,Z2156⟩,(R u60 Z3085 60),(R (R Z5470 u36 36) u100 100)⟩,⟨⟨Z1200,Z6840,Z1200,Z1200⟩,⟨Z2401,(R Z7515 u88 88),Z2401,Z2401⟩,(R u63 Z3268 63),(R (R Z5763 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z6187 u82 82),Z141,Z141⟩,⟨Z1606,Z7143,Z1606,Z1606⟩,⟨(R (R Z2698 u100 100) u124 124),Z7671,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3649⟩,⟨⟨Z618,(R Z6478 u110 110),Z618,Z618⟩,⟨Z2030,(R Z7237 u82 82),Z2030,Z2030⟩,⟨Z2891,Z7822,Z2891,Z2891⟩,Z3866⟩,⟨⟨Z984,Z6703,Z984,Z984⟩,⟨(R Z2188 u110 110),Z7378,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u127 Z3162 127),(R (R Z5535 u26 26) u90 90)⟩,⟨⟨Z1343,Z6875,Z1343,Z1343⟩,⟨Z2497,(R Z7534 u88 88),Z2497,Z2497⟩,Z3321,(R (R Z5785 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z6259,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1737 u33 33) u38 38),Z7162,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2774 u38 38),Z7696,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3697⟩,⟨⟨(R u79 Z742 79),Z6559,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2109 u33 33),(R (R Z7261 u82 82) u110 110),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2946 113),Z7848,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z5234 u26 26) u90 90)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z6756 u82 82),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u60 Z2254 60),Z7447,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3210,(R (R Z5571 u26 26) u90 90)⟩,⟨⟨Z1394,(R Z7051 u82 82),Z1394,Z1394⟩,⟨(R u113 Z2527 113),(R Z7551 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3463,(R Z5975 u88 88)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z6363 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7192 u82 82),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7757,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3761⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z6607,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2140,(R Z7281 u82 82),Z2140,Z2140⟩,(R Z3012 u124 124),(R (R Z5419 u26 26) u90 90)⟩,⟨⟨Z1153,(R Z6794 u88 88),Z1153,Z1153⟩,⟨Z2340,(R Z7499 u88 88),Z2340,Z2340⟩,(R u63 Z3247 63),Z5649⟩,⟨⟨Z1471,(R Z7089 u88 88),Z1471,Z1471⟩,⟨(R u113 Z2568 113),Z7573,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3539,(R Z6014 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6023,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1491,Z7107,Z1491,Z1491⟩,⟨(R u113 Z2575 113),Z7611,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3559⟩,⟨⟨(R u65 Z450 65),(R Z6379 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 Z1900 102),(R (R Z7203 u82 82) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2814 63),(R Z7765 u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3769⟩,⟨⟨(R Z941 u17 17),Z6622,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2145,(R Z7286 u82 82),Z2145,Z2145⟩,Z3018,Z5432⟩,⟨⟨(R Z1176 u88 88),(R Z6801 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,(R Z7504 u88 88),Z2347,Z2347⟩,(R u127 Z3253 127),(R (R Z5711 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6151,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1541 86),(R Z7124 u110 110),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2647,Z7659,Z2647,Z2647⟩,Z3620⟩,⟨⟨(R u79 Z556 79),Z6438,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1984,(R Z7226 u82 82),Z1984,Z1984⟩,⟨Z2870,Z7801,Z2870,Z2870⟩,Z3831⟩,⟨⟨Z973,(R Z6659 u110 110),Z973,Z973⟩,⟨Z2171,Z7338,Z2171,Z2171⟩,(R u60 Z3093 60),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z1260 u17 17) u26 26),Z6847,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7521 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3273 63),(R (R Z5769 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R Z6207 u82 82),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100),(R (R (R (R Z189 u66 66) u72 72) u76 76) u100 100)⟩,⟨Z1645,(R Z7148 u110 110),Z1645,Z1645⟩,⟨(R u49 Z2717 49),(R Z7678 u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3666⟩,⟨⟨(R u79 Z657 79),Z6535,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7248 u82 82),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2908 u88 88),(R Z7828 u110 110),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3881⟩,⟨⟨Z989,Z6736,Z989,Z989⟩,⟨Z2218,Z7386,Z2218,Z2218⟩,Z3175,(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1370,(R Z7037 u82 82),Z1370,Z1370⟩,⟨(R Z2504 u110 110),(R Z7539 u88 88),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3327,Z5825⟩⟩,⟨⟨⟨(R u8 Z372 8),Z6287,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1788 u33 33) u36 36),Z7171,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7717,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3706⟩,⟨⟨(R u79 Z748 79),Z6574,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2116,(R (R Z7268 u82 82) u110 110),Z2116,Z2116⟩,(R u113 Z2956 113),Z5261⟩,⟨⟨(R u86 Z1053 86),(R Z6761 u82 82),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7468,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3225,(R (R Z5581 u26 26) u90 90)⟩,⟨⟨(R u12 Z1411 12),Z7063,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2541,(R Z7556 u88 88),Z2541,Z2541⟩,Z3489,Z5991⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6103 u82 82),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1495,Z7111,Z1495,Z1495⟩,⟨(R u49 Z2598 49),Z7633,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3578⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z6391 u88 88),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u102 Z1951 102),(R (R Z7207 u82 82) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2834 127),Z7775,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3795⟩,⟨⟨Z951,Z6631,Z951,Z951⟩,⟨Z2149,(R Z7292 u82 82),Z2149,Z2149⟩,(R u127 Z3057 127),(R (R Z5454 u36 36) u100 100)⟩,⟨⟨Z1187,Z6817,Z1187,Z1187⟩,⟨(R u14 Z2355 14),(R (R Z7508 u88 88) u110 110),(R u14 Z2355 14),(R u14 Z2355 14)⟩,(R u127 Z3259 127),(R (R Z5716 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6163,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7132,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u36 36),(R Z7663 u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3637⟩,⟨⟨(R u12 Z579 12),Z6454,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z2015,(R Z7230 u82 82),Z2015,Z2015⟩,⟨Z2878,(R Z7808 u110 110),Z2878,Z2878⟩,Z3849⟩,⟨⟨Z977,(R Z6675 u110 110),Z977,Z977⟩,⟨Z2178,Z7354,Z2178,Z2178⟩,(R u60 Z3097 60),(R (R Z5520 u26 26) u90 90)⟩,⟨⟨Z1280,Z6861,Z1280,Z1280⟩,⟨Z2454,(R Z7525 u88 88),Z2454,Z2454⟩,(R u127 Z3294 127),(R (R Z5775 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z6220 u82 82) u110 110),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1656 u88 88),Z7153,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2738 113),(R Z7683 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3688⟩,⟨⟨(R (R u14 (R Z693 u6 6) 14) u16 16),Z6543,(R (R u14 (R Z693 u6 6) 14) u16 16),(R (R u14 (R Z693 u6 6) 14) u16 16)⟩,⟨(R u102 Z2070 102),(R Z7252 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2914 49),Z7835,(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R (R Z5222 u26 26) u90 90)⟩,⟨⟨Z1006,Z6743,Z1006,Z1006⟩,⟨Z2237,(R Z7393 u110 110),Z2237,Z2237⟩,Z3195,(R (R Z5559 u26 26) u90 90)⟩,⟨⟨Z1381,(R Z7043 u82 82),Z1381,Z1381⟩,⟨(R u49 Z2511 49),(R Z7544 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3397,Z5870⟩⟩,⟨⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z6310,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1809,(R Z7178 u82 82),Z1809,Z1809⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7746,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3745⟩,⟨⟨(R u79 Z754 79),(R Z6587 u110 110),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2133 u97 97),(R Z7273 u82 82),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u60 Z2968 60),(R (R Z5272 u36 36) u100 100)⟩,⟨⟨(R u86 Z1111 86),Z6767,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z7473,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,(R u63 Z3233 63),Z5605⟩,⟨⟨(R (R Z1441 u76 76) u90 90),Z7081,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2545 49),(R Z7560 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496,Z5999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6123,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1500,Z7115,Z1500,Z1500⟩,⟨(R u113 Z2623 113),Z7650,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3596⟩,⟨⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R Z6399 u88 88),(R (R (R Z510 u66 66) u78 78) u90 90),(R (R (R Z510 u66 66) u78 78) u90 90)⟩,⟨(R u102 (R u70 Z1960 70) 102),(R (R (R Z7211 u82 82) u88 88) u110 110),(R u102 (R u70 Z1960 70) 102),(R u102 (R u70 Z1960 70) 102)⟩,⟨(R u127 Z2846 127),Z7786,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩,⟨⟨(R Z964 u81 81),(R Z6640 u110 110),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2153,(R Z7311 u88 88),Z2153,Z2153⟩,(R Z3068 u124 124),(R (R Z5466 u36 36) u100 100)⟩,⟨⟨Z1191,(R Z6825 u110 110),Z1191,Z1191⟩,⟨(R u14 Z2364 14),(R Z7512 u88 88),(R u14 Z2364 14),(R u14 Z2364 14)⟩,Z3264,Z5751⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6179 u82 82) u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7137,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2695 u124 124),Z7668,(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3644⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6466,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z2027,(R (R Z7234 u82 82) u110 110),Z2027,Z2027⟩,⟨Z2884,Z7818,Z2884,Z2884⟩,Z3861⟩,⟨⟨Z981,(R Z6691 u110 110),Z981,Z981⟩,⟨(R Z2185 u110 110),Z7375,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u127 Z3152 127),(R (R Z5529 u26 26) u90 90)⟩,⟨⟨(R (R Z1286 u81 81) u90 90),Z6866,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2477 u16 16),(R Z7529 u88 88),(R Z2477 u16 16),(R Z2477 u16 16)⟩,Z3317,(R (R Z5780 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 (R u8 Z309 8) 15),(R Z6231 u82 82),(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z7158,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R u113 Z2745 113),Z7689,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3692⟩,⟨⟨(R u15 Z735 15),(R Z6555 u110 110),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2105 u33 33),(R Z7256 u82 82),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u49 Z2932 49),Z7842,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z5228 u26 26) u90 90)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R (R Z6750 u82 82) u88 88),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2242,(R (R Z7407 u88 88) u110 110),Z2242,Z2242⟩,Z3200,(R (R Z5567 u26 26) u90 90)⟩,⟨⟨Z1390,(R Z7047 u82 82),Z1390,Z1390⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7548 u88 88) u110 110),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3452,(R Z5963 u82 82)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z6350 u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7185 u82 82),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u86 Z2794 86),Z7752,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3758⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),Z6599,(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨Z2137,(R Z7277 u82 82),Z2137,Z2137⟩,(R Z2990 u26 26),Z5285⟩,⟨⟨Z1129,Z6776,Z1129,Z1129⟩,⟨Z2304,(R Z7494 u88 88),Z2304,Z2304⟩,(R u63 Z3241 63),(R (R Z5614 u36 36) u100 100)⟩,⟨⟨Z1447,(R Z7086 u88 88),Z1447,Z1447⟩,⟨(R u49 Z2549 49),(R Z7564 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3505,Z6007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6139,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u14 Z1516 14),Z7119,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u113 Z2634 113),Z7654,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3616⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6415,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u102 (R u70 Z1969 70) 102),(R Z7216 u82 82),(R u102 (R u70 Z1969 70) 102),(R u102 (R u70 Z1969 70) 102)⟩,⟨(R u127 Z2852 127),(R Z7793 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩,⟨⟨(R Z969 u81 81),Z6647,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2164,(R Z7318 u88 88),Z2164,Z2164⟩,(R u60 Z3086 60),Z5496⟩,⟨⟨(R u8 Z1201 8),Z6842,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7516 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 (R u60 Z3269 60) 63),(R (R Z5764 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R Z6194 u82 82),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1629 u16 16),Z7144,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2699 u100 100) u124 124),Z7672,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3651⟩,⟨⟨(R u15 (R u14 Z620 14) 15),Z6483,(R u15 (R u14 Z620 14) 15),(R u15 (R u14 Z620 14) 15)⟩,⟨Z2038,(R Z7238 u82 82),Z2038,Z2038⟩,⟨Z2896,(R Z7823 u110 110),Z2896,Z2896⟩,Z3868⟩,⟨⟨Z985,Z6706,Z985,Z985⟩,⟨Z2189,(R Z7379 u110 110),Z2189,Z2189⟩,(R u127 Z3163 127),(R (R Z5539 u26 26) u90 90)⟩,⟨⟨Z1362,Z6876,Z1362,Z1362⟩,⟨Z2498,(R (R Z7535 u88 88) u110 110),Z2498,Z2498⟩,Z3322,(R (R Z5787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z6263,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u102 Z1755 102),Z7165,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2775 u22 22),Z7705,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3699⟩,⟨⟨(R u79 Z743 79),Z6562,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2110,(R Z7263 u82 82),Z2110,Z2110⟩,(R u113 Z2947 113),(R (R Z5237 u36 36) u100 100)⟩,⟨⟨Z1023,(R Z6757 u82 82),Z1023,Z1023⟩,⟨(R u12 Z2255 12),(R Z7449 u110 110),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3214,(R (R Z5574 u26 26) u90 90)⟩,⟨⟨(R u12 Z1400 12),(R Z7052 u82 82),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u113 Z2530 113),(R Z7552 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3464,Z5979⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z6367 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7194 u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7758,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3762⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z6611,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨Z2141,(R Z7282 u82 82),Z2141,Z2141⟩,(R (R Z3013 u90 90) u124 124),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1154,(R Z6796 u88 88),Z1154,Z1154⟩,⟨(R Z2342 u110 110),(R Z7500 u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R u127 Z3248 127),(R (R Z5653 u36 36) u100 100)⟩,⟨⟨Z1479,(R Z7090 u88 88),Z1479,Z1479⟩,⟨(R u113 Z2569 113),(R Z7593 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3540,(R Z6015 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z6026,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1492,Z7108,Z1492,Z1492⟩,⟨(R Z2593 u82 82),Z7617,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3572⟩,⟨⟨(R u65 Z452 65),(R Z6382 u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u102 Z1905 102),(R (R Z7204 u82 82) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2815 63),Z7766,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3771⟩,⟨⟨Z948,Z6623,Z948,Z948⟩,⟨Z2146,(R (R Z7288 u82 82) u110 110),Z2146,Z2146⟩,(R u63 (R u60 Z3024 60) 63),(R (R Z5433 u36 36) u100 100)⟩,⟨⟨(R Z1177 u88 88),(R (R Z6802 u88 88) u110 110),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2351,(R Z7505 u88 88),Z2351,Z2351⟩,(R u127 Z3254 127),(R (R Z5712 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6155 u110 110),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1549 u78 78) u90 90),Z7125,(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u60 Z2652 60),Z7660,(R u60 Z2652 60),(R u60 Z2652 60)⟩,Z3632⟩,⟨⟨(R u79 Z557 79),Z6439,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2001,(R Z7227 u82 82),Z2001,Z2001⟩,⟨Z2871,Z7802,Z2871,Z2871⟩,Z3842⟩,⟨⟨Z974,Z6663,Z974,Z974⟩,⟨Z2172,(R Z7339 u110 110),Z2172,Z2172⟩,(R u60 Z3094 60),(R (R Z5514 u26 26) u90 90)⟩,⟨⟨Z1273,Z6857,Z1273,Z1273⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7522 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3274 63),(R (R Z5770 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),(R Z6211 u82 82),(R (R (R Z190 u66 66) u72 72) u100 100),(R (R (R Z190 u66 66) u72 72) u100 100)⟩,⟨Z1648,Z7150,Z1648,Z1648⟩,⟨(R u49 Z2719 49),Z7679,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3670⟩,⟨⟨(R u79 Z660 79),Z6538,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z2058 102),(R Z7249 u82 82),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2909 u88 88),(R Z7829 u110 110),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3885⟩,⟨⟨Z990,Z6737,Z990,Z990⟩,⟨Z2219,(R Z7388 u110 110),Z2219,Z2219⟩,Z3177,(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨Z1371,(R (R Z7039 u82 82) u88 88),Z1371,Z1371⟩,⟨Z2505,(R Z7541 u88 88),Z2505,Z2505⟩,Z3392,Z5827⟩⟩,⟨⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z6291,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R (R Z1789 u33 33) u36 36),Z7172,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2781,Z7739,Z2781,Z2781⟩,Z3721⟩,⟨⟨(R u79 Z749 79),Z6575,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2121,(R Z7270 u82 82),Z2121,Z2121⟩,(R u113 Z2958 113),(R (R Z5269 u36 36) u100 100)⟩,⟨⟨(R u86 Z1058 86),(R Z6762 u82 82),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7469,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R Z3227 u110 110),(R (R Z5583 u26 26) u90 90)⟩,⟨⟨(R u60 (R u12 Z1413 12) 60),(R Z7064 u110 110),(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,⟨(R u49 Z2542 49),(R (R Z7557 u88 88) u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6107,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1496,Z7112,Z1496,Z1496⟩,⟨(R u49 Z2610 49),Z7646,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3579⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z6394 u88 88),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u102 (R u70 Z1954 70) 102),(R (R Z7208 u82 82) u88 88),(R u102 (R u70 Z1954 70) 102),(R u102 (R u70 Z1954 70) 102)⟩,⟨(R u127 Z2837 127),Z7776,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩,⟨⟨Z952,Z6635,Z952,Z952⟩,⟨Z2150,(R Z7308 u88 88),Z2150,Z2150⟩,(R u127 Z3061 127),Z5456⟩,⟨⟨(R u8 Z1188 8),Z6819,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨(R u14 Z2358 14),(R Z7509 u88 88),(R u14 Z2358 14),(R u14 Z2358 14)⟩,(R u127 Z3260 127),Z5726⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6166,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7133 u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2680,Z7665,Z2680,Z2680⟩,Z3639⟩,⟨⟨(R u12 Z580 12),Z6455,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z2022,(R Z7231 u82 82),Z2022,Z2022⟩,⟨Z2880,Z7810,Z2880,Z2880⟩,Z3854⟩,⟨⟨Z978,Z6679,Z978,Z978⟩,⟨Z2182,(R Z7358 u110 110),Z2182,Z2182⟩,Z3124,(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z6862,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2465,(R Z7526 u88 88),Z2465,Z2465⟩,(R u127 Z3298 127),(R (R Z5776 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6222 u82 82),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1657 u88 88),(R Z7154 u110 110),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2739 113),(R Z7684 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3689⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z6547,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R (R Z2081 u72 72) u100 100),(R (R Z7253 u82 82) u110 110),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u49 Z2917 49),Z7836,(R u49 Z2917 49),(R u49 Z2917 49)⟩,(R (R Z5223 u26 26) u90 90)⟩,⟨⟨Z1016,Z6746,Z1016,Z1016⟩,⟨Z2238,(R Z7400 u88 88),Z2238,Z2238⟩,Z3196,(R (R Z5561 u26 26) u90 90)⟩,⟨⟨Z1382,(R Z7044 u82 82),Z1382,Z1382⟩,⟨(R u49 Z2514 49),(R Z7545 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3432,Z5915⟩⟩,⟨⟨⟨Z406,Z6323,Z406,Z406⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7181 u82 82),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u102 Z2791 102),Z7747,(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3746⟩,⟨⟨(R u79 Z757 79),Z6591,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2134 u97 97),(R (R Z7274 u82 82) u110 110),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z2971,(R (R Z5273 u36 36) u100 100)⟩,⟨⟨(R u86 (R u70 Z1112 70) 86),Z6769,(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨Z2295,(R Z7479 u110 110),Z2295,Z2295⟩,(R u63 Z3234 63),(R (R Z5609 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z7083 u88 88),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u49 Z2546 49),(R (R Z7561 u88 88) u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498,Z6002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6130,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u14 Z1503 14),Z7116,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R u113 Z2624 113),Z7651,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3613⟩,⟨⟨(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),Z6410,(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90),(R (R (R (R Z511 u66 66) u76 76) u78 78) u90 90)⟩,⟨(R u102 Z1962 102),(R (R Z7212 u82 82) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2847 127),(R Z7787 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3814⟩,⟨⟨(R Z965 u81 81),Z6642,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2154,(R Z7313 u88 88),Z2154,Z2154⟩,(R u60 Z3073 60),(R (R Z5467 u36 36) u100 100)⟩,⟨⟨(R u8 Z1192 8),Z6826,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R u14 Z2367 14),(R Z7513 u88 88),(R u14 Z2367 14),(R u14 Z2367 14)⟩,(R u63 (R u60 Z3265 60) 63),(R (R Z5761 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6183 u82 82),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7138,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2696 u100 100),(R Z7669 u110 110),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3645⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z6467,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z2028,(R Z7235 u82 82),Z2028,Z2028⟩,⟨Z2885,(R Z7819 u110 110),Z2885,Z2885⟩,Z3863⟩,⟨⟨Z982,(R Z6695 u110 110),Z982,Z982⟩,⟨Z2186,Z7376,Z2186,Z2186⟩,(R u127 Z3153 127),(R (R Z5531 u26 26) u90 90)⟩,⟨⟨(R Z1287 u81 81),Z6872,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2478 u16 16),(R Z7530 u88 88),(R Z2478 u16 16),(R Z2478 u16 16)⟩,Z3318,(R (R Z5782 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z6246,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z7159 u110 110),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2750,Z7690,Z2750,Z2750⟩,Z3694⟩,⟨⟨(R u15 Z737 15),(R Z6556 u110 110),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2107 u33 33),(R Z7258 u82 82),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2940 113),(R Z7844 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z5231 u26 26) u90 90)⟩,⟨⟨(R Z1020 u82 82),(R Z6752 u82 82),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u60 Z2248 60),Z7426,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3201,(R (R Z5568 u26 26) u90 90)⟩,⟨⟨Z1392,(R Z7048 u82 82),Z1392,Z1392⟩,⟨(R u113 Z2525 113),(R Z7549 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3456,Z5967⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z6354 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1871,(R Z7186 u82 82),Z1871,Z1871⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7754,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3759⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),Z6602,(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨Z2138,(R Z7278 u82 82),Z2138,Z2138⟩,Z2997,Z5295⟩,⟨⟨Z1130,Z6788,Z1130,Z1130⟩,⟨Z2338,(R Z7496 u88 88),Z2338,Z2338⟩,(R u63 Z3242 63),Z5639⟩,⟨⟨Z1466,(R Z7087 u88 88),Z1466,Z1466⟩,⟨(R u49 Z2550 49),(R Z7565 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517,Z6010⟩⟩⟩,⟨⟨⟨⟨Z88,Z6143,Z88,Z88⟩,⟨(R u86 Z1528 86),Z7120,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2635 113),Z7655,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3617⟩,⟨⟨(R u79 Z550 79),Z6418,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z7217 u82 82),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2855,Z7796,Z2855,Z2855⟩,Z3826⟩,⟨⟨Z970,Z6650,Z970,Z970⟩,⟨Z2165,Z7331,Z2165,Z2165⟩,(R u60 Z3087 60),Z5507⟩,⟨⟨(R u8 Z1202 8),Z6843,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7517 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 (R u60 Z3270 60) 63),(R (R Z5765 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z6195 u82 82),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R Z1630 u16 16),Z7145,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2700,Z7673,Z2700,Z2700⟩,Z3661⟩,⟨⟨(R u15 (R u14 Z621 14) 15),Z6491,(R u15 (R u14 Z621 14) 15),(R u15 (R u14 Z621 14) 15)⟩,⟨(R u8 Z2039 8),(R Z7241 u82 82),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2897,Z7824,Z2897,Z2897⟩,Z3874⟩,⟨⟨Z986,Z6707,Z986,Z986⟩,⟨Z2191,Z7380,Z2191,Z2191⟩,(R u127 Z3164 127),(R (R Z5541 u26 26) u90 90)⟩,⟨⟨Z1364,(R Z6879 u110 110),Z1364,Z1364⟩,⟨(R Z2501 u110 110),(R Z7536 u88 88),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3324,Z5818⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z6267,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z7166,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7713,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3701⟩,⟨⟨(R u79 Z744 79),Z6563,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2112,(R Z7264 u82 82),Z2112,Z2112⟩,(R u113 Z2952 113),Z5241⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z6758 u82 82),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u60 (R u12 Z2258 12) 60),Z7451,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3216,(R (R Z5577 u26 26) u90 90)⟩,⟨⟨(R u60 Z1401 60),Z7056,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u113 Z2531 113),(R (R Z7553 u88 88) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3465,Z5982⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z6371 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7195 u82 82),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2806,(R Z7759 u110 110),Z2806,Z2806⟩,Z3763⟩,⟨⟨Z917,(R Z6615 u110 110),Z917,Z917⟩,⟨Z2142,(R (R Z7283 u82 82) u110 110),Z2142,Z2142⟩,(R (R Z3014 u90 90) u124 124),(R (R Z5427 u26 26) u90 90)⟩,⟨⟨Z1155,(R Z6797 u88 88),Z1155,Z1155⟩,⟨(R Z2343 u110 110),(R Z7501 u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,(R u127 Z3249 127),(R (R Z5668 u36 36) u100 100)⟩,⟨⟨Z1480,(R (R Z7091 u88 88) u110 110),Z1480,Z1480⟩,⟨(R u113 Z2570 113),Z7595,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3542,Z6018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23011 ok23011)
