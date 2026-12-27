import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s32669 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 134155988795496) (lf 90117)) (node (lf 1826967) (lf 117658683621428) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 8265069188806141919290) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 91268860657676) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3424565) (lf 1098987168514752580) (lf 2885787659)) (node (lf 1400875) (lf 981897979403911246) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 1004396185324437524) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 7748461254658811691028) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1204243) (lf 3162467) (lf 1204243) (lf 1204243)) (node (lf 33538930286643) (lf 8264961079325340647440) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398212635) (lf 14966734898) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926621122649) (lf 945846087204765732) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 6107144219) (lf 864780748316999696) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550600218) (lf 8265069182209072152622) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942183) (lf 134153237332036) (lf 942183) (lf 942183)) (node (lf 141304224653501) (lf 9002902914162754109482) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3375377) (lf 97862441009202) (lf 1597579)) (node (lf 1581217) (lf 837769597188259894) (lf 1581217) (lf 1581217)) (node (lf 13893165191) (lf 9150593972437638709312) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 7748461250260765179916) (lf 16846250155) (lf 16846250155))) (node (node (lf 15944059559947) (lf 3408193) (lf 9003074085033454960744) (lf 15944059559947)) (node (lf 11476967565) (lf 1008926174237950042) (lf 11476967565) (lf 11476967565)) (node (lf 50033618214931) (lf 1062972117538930708) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1044916484390453268) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161240211) (lf 3506545) (lf 14161240211) (lf 14161240211)) (node (lf 33538661720085) (lf 8043744265628499492880) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 1564760) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238713) (lf 8707628905994274553894) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025421) (lf 783715955829489692) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 1008906378532012084) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 115455096979538) (lf 1990819) (lf 1990819)) (node (lf 1007735) (lf 111063023042616) (lf 1007735) (lf 1007735)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 990893079266000952) (lf 10000343173)) (node (lf 6778429477) (lf 1135007172595253302) (lf 6778429477) (lf 6778429477)) (node (lf 12175328519691862294538) (lf 9298240000213807661152) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177957) (lf 738671708118220820) (lf 16175177957) (lf 16175177957))) (node (node (lf 1286285) (lf 3195211) (lf 1286285) (lf 1286285)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443482261) (lf 1004418176631062564) (lf 16443482261) (lf 16443482261)) (node (lf 68727329300533) (lf 11006410788) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286293) (lf 3391869) (lf 1286293) (lf 1286293)) (node (lf 101717107957911) (lf 8264961085922410414108) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980386013) (lf 16375513183) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 6936804525309719674918) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682637) (lf 1008913529384468508) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123837) (lf 963883575726948404) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 76974940848136) (lf 16443613413) (lf 16443613413)) (node (lf 2056383) (lf 13556596804) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208302727) (lf 3424553) (lf 945859281344397372) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 927848738507571264) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906611341) (lf 1004418174752014344) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 108861583835156) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892968591) (lf 3277145) (lf 13892968591) (lf 13892968591)) (node (lf 63225878454323) (lf 8043564121643404345360) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804116164807) (lf 1004418176765280294) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 8117369123332002562084) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376981) (lf 105564055560256) (lf 12416376981) (lf 12416376981)) (node (lf 8120639543) (lf 8855446047466539712540) (lf 8120639543) (lf 8120639543)) (node (lf 1827031) (lf 122608163520572) (lf 1827031) (lf 1827031)) (node (lf 68727329366077) (lf 101166478721066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778267) (lf 981880387217866798) (lf 778267) (lf 778267)) (node (lf 11806492703664705601568) (lf 1135039055815114804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257831) (lf 127552476479496) (lf 15638257831) (lf 15638257831)) (node (lf 8657969249) (lf 14764703824) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 7305739413381651562546) (lf 155659)) (node (lf 1318945) (lf 123156241842228) (lf 1318945) (lf 1318945)) (node (lf 1459221259480481796) (lf 9298276008120105762874) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 103363488743436) (lf 7315742763) (lf 7315742763))) (node (node (lf 80396297311661228071944203) (lf 3473719) (lf 1098993765584617540) (lf 80396297311661228071944203)) (node (lf 10994736874783047434250) (lf 1080977171206242382) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 999912930287337614) (lf 860285395295158292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153054011731837160) (lf 846758099175309332) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3422740499) (lf 3506535) (lf 3422740499) (lf 3422740499)) (node (lf 33538661834789) (lf 9150422809263519252496) (lf 33538661834789) (lf 33538661834789)) (node (lf 104575551798932480008470554) (lf 14966816828) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66527500640313) (lf 7453376408669798318116) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537361555) (lf 963859940119330832) (lf 10537361555) (lf 10537361555)) (node (lf 103916399583387) (lf 9298122879135705120814) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892581) (lf 1004423676470984774) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 103366038880306) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3490065) (lf 1044932977064869938) (lf 1089541)) (node (lf 15101075617) (lf 927841589735833654) (lf 15101075617) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 9298276011418640646208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 8707709956493916209164) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206980094371930122) (lf 3522881) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 15906201741) (lf 1117012567442522202) (lf 15906201741) (lf 15906201741)) (node (lf 12470512451469747699730) (lf 1004396186398179364) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662515) (lf 6567788577942053109796) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 3277173) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 9150666003643397701648) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 68725718605853) (lf 14764728412) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315284664) (lf 11140628518) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537050976269) (lf 819744752848519196) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 927843783054671924) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 1062972121699680338) (lf 7852597349) (lf 7852597349)) (node (lf 974959) (lf 127555697705016) (lf 974959) (lf 974959)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 945859281344299068) (lf 11074183301)) (node (lf 3691372583) (lf 927843788759089210) (lf 3691372583) (lf 3691372583)) (node (lf 13893197963) (lf 14965833791) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 9002749779680795328532) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723147) (lf 3408207) (lf 5301723147) (lf 5301723147)) (node (lf 96218744414351) (lf 6420169578360718196752) (lf 96218744414351) (lf 96218744414351)) (node (lf 134155184259220) (lf 1062939679261450276) (lf 134155184259220) (lf 134155184259220)) (node (lf 13724936101522781798452) (lf 115459727441956) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838921751) (lf 3506557) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 9150422815860589019164) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 105015306387506) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 8117396146029278461990) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730837) (lf 1134996726765027356) (lf 121508719730837) (lf 121508719730837)) (node (lf 532543) (lf 1135020364117164084) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 91268592222216) (lf 1892455) (lf 1892455)) (node (lf 1958111) (lf 14764703812) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 945859281747066940) (lf 11208417415)) (node (lf 3825524745) (lf 981891934036115520) (lf 3825524745) (lf 3825524745)) (node (lf 129757137682572) (lf 1004384090159480844) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943791) (lf 127553281785876) (lf 16040943791) (lf 16040943791))) (node (node (lf 44531361898505) (lf 3490139) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 9297942718657935556624) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553853078) (lf 1099000915765919782) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130803) (lf 7748461263454904713252) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416360585) (lf 131952334995523) (lf 12416360585) (lf 12416360585)) (node (lf 8120705081) (lf 837765192095268910) (lf 8120705081) (lf 8120705081)) (node (lf 106390194929471084095537232) (lf 122608163684412) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 114852675792889672658419772) (lf 11409162282) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614215221262) (lf 1080971124630487086) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 869299194305118368) (lf 8855301946572114755638) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577781927) (lf 8560136001704948105224) (lf 16577781927) (lf 16577781927)) (node (lf 17249050865) (lf 14093582418) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1204357) (lf 3211529) (lf 846774591044419634) (lf 1204357)) (node (lf 4362346513) (lf 131948912074804) (lf 4362346513) (lf 4362346513)) (node (lf 47834057990151) (lf 9298086860234290741312) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 9395961868) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3391803) (lf 1062977062656868420) (lf 13624254603)) (node (lf 11745452171) (lf 1135020366734786638) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192783) (lf 122605479165972) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541480) (lf 891794094777991188) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82814444134824463330082835) (lf 3260781) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 8043645186436697161744) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139091) (lf 14966898758) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643491687329514818043960) (lf 945846087204864036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550627475) (lf 1008895936393117712) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 9150593962542034059310) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 122609103142986) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345000124) (lf 11946098738) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 9002857885863061717048) (lf 4630585349)) (node (lf 352291) (lf 981884785264377910) (lf 352291) (lf 352291)) (node (lf 15570878600) (lf 9150593980134220103758) (lf 15570878600) (lf 15570878600)) (node (lf 1639378441600868458) (lf 9002956940865608237068) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537246859) (lf 3227973) (lf 10537246859) (lf 10537246859)) (node (lf 15906349197) (lf 1080987068958376032) (lf 15906349197) (lf 15906349197)) (node (lf 14430134419) (lf 14966620196) (lf 14430134419) (lf 14430134419)) (node (lf 16846315699) (lf 9002758795676143108132) (lf 16846315699) (lf 16846315699))) (node (node (lf 1243022086335799314) (lf 3408249) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1499191) (lf 9150368772665060474908) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 15570108511) (lf 15101305051) (lf 15101305051)) (node (lf 2056315) (lf 120957419880486) (lf 2056315) (lf 2056315))) (node (node (lf 85835946946058649289785356) (lf 864780749122306076) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11658900734477227950108) (lf 1116994970222805044) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7315693637) (lf 122610311200856) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 108864268189756) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 1098981670956597308) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 1008908582051905594) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314800843) (lf 1004392885984198664) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 93468420816916) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956875) (lf 3539279) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664260774) (lf 7600761199080276983824) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254355) (lf 14966636582) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549875) (lf 129753378816036) (lf 16980549875) (lf 16980549875))) (node (node (lf 1499287) (lf 3408255) (lf 1499287) (lf 1499287)) (node (lf 9076653869361651826838) (lf 8265006121918684200988) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 122607492530226) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 8560136018197622521894) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939724) (lf 819750800632234030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1581247) (lf 1135024762163740724) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 97865662087176) (lf 7449927751) (lf 7449927751)) (node (lf 2105473) (lf 13288210502) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3457327) (lf 1062952873400926268) (lf 1122313)) (node (lf 7046897701) (lf 1008913531800387648) (lf 7046897701) (lf 7046897701)) (node (lf 44535523139655) (lf 122604942295052) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 6936777493816350752788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 82209907356971112272592904) (lf 3318163) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213631667) (lf 927820693310439440) (lf 133603213631667) (lf 133603213631667)) (node (lf 189122443157590) (lf 122606955659306) (lf 189122443157590) (lf 189122443157590)) (node (lf 16577880279) (lf 7305757420083579682852) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165808402580) (lf 783715955024183312) (lf 101165808402580) (lf 101165808402580)) (node (lf 16711688377) (lf 8264961095818015064110) (lf 16711688377) (lf 16711688377)) (node (lf 140752589668572) (lf 122608834625604) (lf 140752589668572) (lf 140752589668572)) (node (lf 114852675792886373586534460) (lf 129753781469226) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564833) (lf 100066497314868) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 9150593966940080570422) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098345) (lf 81373255860236) (lf 8121098345) (lf 8121098345)) (node (lf 17249018081) (lf 14764703832) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 8707709977384637136946) (lf 1335431)) (node (lf 10805813393) (lf 136347495456820) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 8265123235300205346880) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 134149814779916) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3522875) (lf 9002956972751445442630) (lf 13624369291)) (node (lf 15771984011) (lf 1008923977362178134) (lf 15771984011) (lf 15771984011)) (node (lf 1513271053890756686) (lf 1004418175557320724) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7852679251) (lf 7748542319452104507412) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 3375473) (lf 14161191059) (lf 14161191059)) (node (lf 64325524332597) (lf 9298023783451228373008) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675210) (lf 778320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554745) (lf 8707908128071660404772) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698373275) (lf 1116982327450206224) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 9298276001523035996206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 122609640030288) (lf 1892515) (lf 1892515)) (node (lf 1056891) (lf 134152364916786) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483200005) (lf 3326229) (lf 7453376419664914595896) (lf 2483200005)) (node (lf 1400995) (lf 1080963977066709046) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 8265123247394833252438) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177963) (lf 6567779561946705330196) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187981) (lf 3162439) (lf 1187981) (lf 1187981)) (node (lf 129754989936780) (lf 1135030264486920288) (lf 129754989936780) (lf 129754989936780)) (node (lf 8929206034056095482002) (lf 1004411579561197604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159669) (lf 7748398213060121411620) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10537312403) (lf 3539321) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407855654) (lf 1008892084880834588) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853149) (lf 15838576735) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 6789203551122010554406) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 963877533110681628) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107357) (lf 1008911876090232884) (lf 12685107357) (lf 12685107357)) (node (lf 6778560549) (lf 1062972122370768988) (lf 6778560549) (lf 6778560549)) (node (lf 2105535) (lf 120958896275516) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3309861) (lf 9002902924058358759484) (lf 4765048839)) (node (lf 819750800901554310) (lf 1116999922454822970) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 1004400582565707784) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 97866467393556) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222795) (lf 3277139) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 9297861653864642740240) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 122606687125542) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 7305712384087305895972) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 3539327) (lf 12282159239) (lf 12282159239)) (node (lf 3825655861) (lf 8265069172313467502620) (lf 3825655861) (lf 3825655861)) (node (lf 778327) (lf 1098983324385181746) (lf 778327) (lf 778327)) (node (lf 68727732019293) (lf 1098969576328855590) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 516129) (lf 927837191689322542) (lf 516129) (lf 516129)) (node (lf 1581121) (lf 1080987063388209204) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118569510) (lf 9127460872) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 8658067521) (lf 127556905664586) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122437) (lf 3309875) (lf 9003074060844199149628) (lf 1122437)) (node (lf 1333122668064718884) (lf 1116999922857476160) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 43435743043599) (lf 1062972117002059788) (lf 43435743043599) (lf 43435743043599)) (node (lf 70926084186217) (lf 801722103438393364) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 720655664502898824) (lf 3473761) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376620322978) (lf 1080943082922737680) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 1062972119015325738) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 8117414159328276348964) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 819744752043212816) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 8855274920576303972398) (lf 32439015923739) (lf 32439015923739)) (node (lf 140752589668512) (lf 122609640030276) (lf 140752589668512) (lf 140752589668512)) (node (lf 139105067049149) (lf 828755795830571050) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564827) (lf 105564055535668) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 8265006138411358617658) (lf 614467) (lf 614467)) (node (lf 16175145189) (lf 90169349013516) (lf 16175145189) (lf 16175145189)) (node (lf 17248821441) (lf 127558113624156) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 134156257230956) (lf 155653)) (node (lf 1564815) (lf 117660831105076) (lf 1564815) (lf 1564815)) (node (lf 178127595151426) (lf 9150566947541339553850) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449976939) (lf 6936723446222775697420) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 3359031) (lf 945866977925742660) (lf 5033271307)) (node (lf 32438747488267) (lf 1008919577168183374) (lf 32438747488267) (lf 32438747488267)) (node (lf 113813078204559) (lf 12819005460) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209296) (lf 828743701202665492) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1543675923) (lf 3309923) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 9150404794865009737744) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626072694859) (lf 12819300408) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528306077785) (lf 1044925280483311652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3959644179) (lf 878307490117713936) (lf 3959644179) (lf 3959644179)) (node (lf 103916399648939) (lf 8855364992568851546158) (lf 103916399648939) (lf 103916399648939)) (node (lf 942187) (lf 134155384815684) (lf 942187) (lf 942187)) (node (lf 141304224522429) (lf 9002956957358282653738) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3408145) (lf 9002902918560800620594) (lf 1335443)) (node (lf 1843361) (lf 878304194132918326) (lf 1843361) (lf 1843361)) (node (lf 15503909063) (lf 9298167925027583557696) (lf 15503909063) (lf 15503909063)) (node (lf 15772246187) (lf 7305757406889440149516) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559941) (lf 3440961) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906201765) (lf 1008926176385433690) (lf 15906201765) (lf 15906201765)) (node (lf 63227757748243) (lf 1098983322371915796) (lf 63227757748243) (lf 63227757748243)) (node (lf 16577896691) (lf 8707854076080038838292) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 3539313) (lf 14161436819) (lf 14161436819)) (node (lf 64325524299813) (lf 8265123208911926280208) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810525) (lf 778328) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 97867675353126) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237069837) (lf 878297595318222876) (lf 51129237069837) (lf 51129237069837)) (node (lf 33539064504349) (lf 1080963973643681844) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 122609640079442) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007727) (lf 12348686392) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 1062950674377670712) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 1135014320695902262) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 9298276037806919712880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 7748371182666264117268) (lf 16980517101) (lf 16980517101))) (node (node (lf 1171471) (lf 3244363) (lf 1171471) (lf 1171471)) (node (lf 11142112669538808283150) (lf 1135043456478969976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16376365266) (lf 122606553071652) (lf 16376365266) (lf 16376365266)) (node (lf 13724936103172250681444) (lf 108862657576996) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1220741) (lf 3416479) (lf 1220741) (lf 1220741)) (node (lf 135802102669491) (lf 7084387479601361141788) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101304989) (lf 16376389748) (lf 15101304989) (lf 15101304989)) (node (lf 16980599003) (lf 828753595465138214) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719763613) (lf 1080953531236483100) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472861) (lf 1008919572671742004) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 81372987424776) (lf 15906676901) (lf 15906676901)) (node (lf 2023663) (lf 655428) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 103359999246396) (lf 13355786375)) (node (lf 3825524773) (lf 963875884313002048) (lf 3825524773) (lf 3825524773)) (node (lf 15839494346) (lf 122604674023432) (lf 15839494346) (lf 15839494346)) (node (lf 16175194319) (lf 9932767252) (lf 16175194319) (lf 16175194319))) (node (node (lf 7600842263877932630150) (lf 3359067) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32439284424723) (lf 8264925050528321617936) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553951430) (lf 122606687289382) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896951) (lf 8560090981101837107236) (lf 7986896951) (lf 7986896951))) (node (node (lf 12416376969) (lf 113260637044803) (lf 12416376969) (lf 12416376969)) (node (lf 4362543157) (lf 9298167905236374257692) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 891816085010505788) (lf 1827023) (lf 1827023)) (node (lf 68727329235005) (lf 103365502009386) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 188431) (lf 1008901984982138926) (lf 188431) (lf 188431)) (node (lf 11806492703664705568800) (lf 1135043453861691444) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 129751499767816) (lf 16040911047) (lf 16040911047)) (node (lf 8657969217) (lf 15570108496) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7748461271151486107698) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 123158389325876) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 8265069192104676802624) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960523) (lf 9395798028) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 3506487) (lf 120952453791812) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 1080977173353726030) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998050958) (lf 1004400583371014164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153054011731837160) (lf 846758099712180244) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570224147) (lf 3211625) (lf 5570224147) (lf 5570224147)) (node (lf 33538661834773) (lf 9297996761853464100880) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357961242) (lf 1564740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943320) (lf 7748524313849688014884) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361547) (lf 963877532305375248) (lf 10537361547) (lf 10537361547)) (node (lf 138001394393259) (lf 8265123225404600696878) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925349) (lf 1062958370959122502) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 11945934898) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 872488965) (lf 3522833) (lf 1098976173398622258) (lf 872488965)) (node (lf 1335331) (lf 927848737836482614) (lf 1335331) (lf 1335331)) (node (lf 15637995657) (lf 8265105228598277226574) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930661) (lf 891789696731480076) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206980094170578948) (lf 3547567) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12684927117) (lf 1135026963804553306) (lf 12684927117) (lf 12684927117)) (node (lf 12470512453668770955282) (lf 11006369828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880275) (lf 6789149506826970382372) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 3309941) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337380) (lf 9298239956233342550032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 68725987057693) (lf 14967079004) (lf 68725987057693) (lf 68725987057693)) (node (lf 1121531563521933496) (lf 11140726822) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237020685) (lf 878301993364799516) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311925) (lf 963872580610506804) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 1098993765584617535) (lf 7047258181) (lf 7047258181)) (node (lf 974943) (lf 129754720993336) (lf 974943) (lf 974943)))) (node (node (node (lf 738671712145571973) (lf 3408159) (lf 103359999148092) (lf 738671712145571973)) (node (lf 3154436103) (lf 927848738104918074) (lf 3154436103) (lf 3154436103)) (node (lf 15772377291) (lf 129755190755423) (lf 15772377291) (lf 15772377291)) (node (lf 1941733) (lf 91269397528596) (lf 1941733) (lf 1941733))) (node (node (lf 3154239495) (lf 3440975) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971431) (lf 702640710196887568) (lf 131403384971431) (lf 131403384971431)) (node (lf 16376365204) (lf 1062972118612672548) (lf 16376365204) (lf 16376365204)) (node (lf 13724936103172250566708) (lf 11006574628) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10256777044238822162438) (lf 3539325) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7010591510958326464662) (lf 9297996768450533867548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2072797) (lf 122607492431922) (lf 2072797) (lf 2072797)) (node (lf 16846250203) (lf 846767993974652966) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730829) (lf 1135014318951071772) (lf 121508719730829) (lf 121508719730829)) (node (lf 516155) (lf 1008923970718318644) (lf 516155) (lf 516155)) (node (lf 7986815079) (lf 6936723444023752441864) (lf 7986815079) (lf 7986815079)) (node (lf 1958079) (lf 15570108484) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3326251) (lf 9002956967253887303740) (lf 13355901063)) (node (lf 7046897703) (lf 1008911876090232867) (lf 7046897703) (lf 7046897703)) (node (lf 129757137682572) (lf 738667311078342668) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911055) (lf 129752305074196) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143082815497) (lf 3539291) (lf 18143082815497) (lf 18143082815497)) (node (lf 92487031319405306755432466) (lf 819734300642934800) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798001593970114710) (lf 12819185706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 8117396144929766834212) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458889) (lf 138549404860483) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 1008901980485484590) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471084095537184) (lf 1004423675799896124) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658288700) (lf 11409227818) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 1116988376039227438) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151800) (lf 9150449851752004452406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15503777959) (lf 9002857859474782650376) (lf 15503777959) (lf 15503777959)) (node (lf 17249050849) (lf 127557442535506) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 846774591849726002) (lf 1597573)) (node (lf 6509830161) (lf 131954482479156) (lf 6509830161) (lf 6509830161)) (node (lf 56630151012359) (lf 8265105220901695832128) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040960235) (lf 120955675049996) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3440955) (lf 1099005860212703300) (lf 11476787339)) (node (lf 15772016811) (lf 1135020368882270286) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412305) (lf 1004411578487455764) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663525096) (lf 945837291111743508) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412501) (lf 8265006115321614434320) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439131) (lf 14966931530) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445145505848) (lf 1098968476817162276) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698111123) (lf 1008913528579162128) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 9298167915131978907694) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 1004418179181199434) (lf 1925351) (lf 1925351)) (node (lf 9445872513899808129212) (lf 120958225186866) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409392645) (lf 3227925) (lf 891813885987291192) (lf 1409392645)) (node (lf 417827) (lf 981891933365026870) (lf 417827) (lf 417827)) (node (lf 1900680) (lf 9298167932724164952142) (lf 1900680) (lf 1900680)) (node (lf 1639378441399517284) (lf 8707854071681992327180) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155211) (lf 3260741) (lf 1155211) (lf 1155211)) (node (lf 103365502861452) (lf 1117015863829921888) (lf 103365502861452) (lf 103365502861452)) (node (lf 16309248211) (lf 1004400584444756004) (lf 16309248211) (lf 16309248211)) (node (lf 16309182643) (lf 93469494558756) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243022085866012676) (lf 3424633) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 31339772796967) (lf 837755296490618908) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218715) (lf 15571083368) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615731) (lf 127554489745446) (lf 8389615731) (lf 8389615731))) (node (node (lf 85837127663781805736280084) (lf 878307490923020316) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559227) (lf 1135009369000722484) (lf 12953559227) (lf 12953559227)) (node (lf 7315693605) (lf 127550328922200) (lf 7315693605) (lf 7315693605)) (node (lf 2105591) (lf 111063291478076) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 7453376421863937851452) (lf 4764803079)) (node (lf 100617059360903) (lf 1008913531397734458) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 1004393985495842824) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 7305676346494193844244) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731956871) (lf 3211601) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260750) (lf 8264843985735028801552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587159) (lf 1004400584578973734) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104933028069) (lf 134151425392676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1761431) (lf 3441023) (lf 1761431) (lf 1761431)) (node (lf 9076653868811560468630) (lf 8855301932278463594524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 1004418177570586674) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 9002857875967457067046) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 837765199141748782) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564859) (lf 1008926169741606964) (lf 1564859) (lf 1564859)) (node (lf 7986798663) (lf 101164197019656) (lf 7986798663) (lf 7986798663)) (node (lf 8658067577) (lf 129755660517446) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1140924423) (lf 3506479) (lf 1098981670956761148) (lf 1140924423)) (node (lf 7046733833) (lf 1080969474624847936) (lf 7046733833) (lf 7046733833)) (node (lf 61028331806795) (lf 122604942393356) (lf 61028331806795) (lf 61028331806795)) (node (lf 1974385) (lf 7305712375291212873748) (lf 1974385) (lf 1974385))) (node (node (lf 10035389081661512728588) (lf 3375457) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 133602945163411) (lf 963849490866274320) (lf 133602945163411) (lf 133602945163411)) (node (lf 189124053770326) (lf 1004418177033715754) (lf 189124053770326) (lf 189124053770326)) (node (lf 16577880247) (lf 7453331372673524531236) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165137297544) (lf 878297594512916496) (lf 101165137297544) (lf 101165137297544)) (node (lf 136352328261814) (lf 8855256906177794457646) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709958095008) (lf 122609103093828) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067245805) (lf 134151828045866) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1826977) (lf 107214597963828) (lf 1826977) (lf 1826977)) (node (lf 1597507) (lf 9150666024534118629430) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 666609715228344332) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 17249018049) (lf 15570108504) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 9002857882564526833714) (lf 1597575)) (node (lf 12953329821) (lf 136352529055796) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504384708614) (lf 8855419045659984740416) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 6789203536828359393292) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3326269) (lf 9002956974950468698186) (lf 13624500363)) (node (lf 102816082649227) (lf 1080981571400237142) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513262256791076880) (lf 122605479329812) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7852679219) (lf 909808494495481876) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3441009) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 8043708236831480463376) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191345281055680184474) (lf 1826896) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775456441) (lf 9003056033251550101540) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 8043618171440365453450) (lf 1116999919636250640) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 837769590141796404) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 14965997648) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 103366441533496) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630683653) (lf 3326231) (lf 9002902921859335503928) (lf 4630683653)) (node (lf 1466531) (lf 1080971125167358006) (lf 1466531) (lf 1466531)) (node (lf 12175328519692063694914) (lf 8855446081551400173658) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 6789140490831622602772) (lf 16980484331) (lf 16980484331))) (node (node (lf 10537246853) (lf 3211591) (lf 10537246853) (lf 10537246853)) (node (lf 1062952877562298508) (lf 1117024659922944112) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16443482323) (lf 909817291058266148) (lf 16443482323) (lf 16443482323)) (node (lf 68727329415221) (lf 97867541135396) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220755) (lf 3187075) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 1080949679992504348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 15839518828) (lf 16980353243) (lf 16980353243)) (node (lf 8255332443) (lf 6936777503711955402790) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506572230797) (lf 981874339434151964) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091067) (lf 1080969471201902644) (lf 16980091067) (lf 16980091067)) (node (lf 15906709733) (lf 1099000919389798492) (lf 15906709733) (lf 15906709733)) (node (lf 2056439) (lf 127555966140476) (lf 2056439) (lf 2056439)))) (node (node (node (lf 79187223900077411688054791) (lf 3326245) (lf 7748542341442337062972) (lf 79187223900077411688054791)) (node (lf 1035927981531652258) (lf 1135009371618508858) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15906611403) (lf 122604673859592) (lf 15906611403) (lf 15906611403)) (node (lf 7449927727) (lf 101165002326036) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706443) (lf 3408215) (lf 13892706443) (lf 13892706443)) (node (lf 32439284441139) (lf 783705503489703952) (lf 32439284441139) (lf 32439284441139)) (node (lf 47834326425623) (lf 1004411579695415334) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863588) (lf 801730898994544676) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 13086654499) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136309) (lf 8855364982673246896156) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1099000916571226162) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 8707854085975643488294) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 778273) (lf 927848737299611694) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 1117015860944044084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040927463) (lf 115457848393736) (lf 16040927463) (lf 16040927463)) (node (lf 8658034801) (lf 134153975529546) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1187977) (lf 3326259) (lf 909835981346619460) (lf 1187977)) (node (lf 1333122666856742920) (lf 1135012670153392192) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 100949364644900102929465358) (lf 1099000914021089292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 8560090972305744085012) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724123619464) (lf 3490145) (lf 79724123619464) (lf 79724123619464)) (node (lf 1089971177395601554) (lf 1116971880478572560) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278219) (lf 1099000916034355242) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 8560136017098110894116) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378259) (lf 878301992559493136) (lf 1946378259) (lf 1946378259)) (node (lf 94902964506261946789871642) (lf 9150422825756193669166) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876645) (lf 14965997636) (lf 876645) (lf 876645)) (node (lf 141304224719085) (lf 7453331375972059414570) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826971) (lf 107215269134388) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 8855301948771138011194) (lf 680003) (lf 680003)) (node (lf 16712016101) (lf 6936714439023520940044) (lf 16712016101) (lf 16712016101)) (node (lf 9482761497348356702400) (lf 129757136912476) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 90119) (lf 3252619) (lf 6936804531906789441586) (lf 90119)) (node (lf 1826959) (lf 119857706909748) (lf 1826959) (lf 1826959)) (node (lf 178125514752004) (lf 9298167921729048674362) (lf 178125514752004) (lf 178125514752004)) (node (lf 8255283307) (lf 97865930522636) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885902347) (lf 3408183) (lf 111056580591684) (lf 2885902347)) (node (lf 58827831894059) (lf 1008919579315667022) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532684431) (lf 9932890132) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132188991568) (lf 846758098370002964) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3422724115) (lf 3342691) (lf 3422724115) (lf 3422724115)) (node (lf 31339638579221) (lf 7084387473004291375120) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033349713947) (lf 14966784056) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528306077753) (lf 1062939679261229092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127827) (lf 927831143100301328) (lf 6107127827) (lf 6107127827)) (node (lf 103916399648923) (lf 8265105211006091182126) (lf 103916399648923) (lf 103916399648923)) (node (lf 876579) (lf 122608834707526) (lf 876579) (lf 876579)) (node (lf 139104664527069) (lf 1098971775352111146) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3440913) (lf 1098976173398556722) (lf 1597587)) (node (lf 12953329809) (lf 864791194952532022) (lf 12953329809) (lf 12953329809)) (node (lf 14430036103) (lf 9150666030031676768320) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 7748479264659274694668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3473729) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12684976269) (lf 1080983768276009050) (lf 12684976269) (lf 12684976269)) (node (lf 12470512453668972421186) (lf 1099000914557960212) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846332147) (lf 9003056024455457079316) (lf 16846332147) (lf 16846332147))) (node (node (lf 7748434236364146507923) (lf 3178869) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299797) (lf 9150593946049359642640) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057755) (lf 1826904) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 101166210285606) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18143888187405) (lf 89620667072540) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570860085) (lf 1116992771199516724) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 1004423677276291154) (lf 1876069) (lf 1876069)) (node (lf 1007711) (lf 12348751928) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 1098979471933505592) (lf 10000375941)) (node (lf 125355399856260) (lf 864793393975787578) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698537163) (lf 122606552866852) (lf 14698537163) (lf 14698537163)) (node (lf 16980517101) (lf 738671708655091732) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154255887) (lf 3293515) (lf 3154255887) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 1135043453861691459) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14765670548) (lf 1004423674189283364) (lf 14765670548) (lf 14765670548)) (node (lf 13724936103172250681396) (lf 111061680865316) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537312389) (lf 3441021) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 8264979100320919928860) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 860288695843356722) (lf 16980386013) (lf 16980386013)) (node (lf 16980598971) (lf 7453313359374526644262) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386137229) (lf 1080971123422527516) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091037) (lf 1080977167783411764) (lf 16980091037) (lf 16980091037)) (node (lf 16443547813) (lf 90169080578056) (lf 16443547813) (lf 16443547813)) (node (lf 2023647) (lf 14093533252) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3162411) (lf 1044938474622943292) (lf 11208351879)) (node (lf 2617548809) (lf 963877535526600768) (lf 2617548809) (lf 2617548809)) (node (lf 14765605004) (lf 1062924286098661384) (lf 14765605004) (lf 14765605004)) (node (lf 16175194287) (lf 115458653700116) (lf 16175194287) (lf 16175194287))) (node (node (lf 9346855575561) (lf 3391835) (lf 9346855575561) (lf 9346855575561)) (node (lf 63225878470707) (lf 8855220860888101011472) (lf 63225878470707) (lf 63225878470707)) (node (lf 999917328870719638) (lf 1004423674323501094) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 9002812838871671652388) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747849) (lf 123158389325859) (lf 10805747849) (lf 10805747849)) (node (lf 66524816023605) (lf 9298239962830412316700) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555800657) (lf 1004411581171810364) (lf 53332555800657) (lf 53332555800657)) (node (lf 68726792364093) (lf 11409063978) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 778263) (lf 1008913530592428078) (lf 778263) (lf 778263)) (node (lf 106115557171361) (lf 7600923349557583544374) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015)) (node (lf 8657838145) (lf 15838576720) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 828760193877082162) (lf 1106053)) (node (lf 4362346525) (lf 131948911951907) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 8855365002464456196160) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 9395896332) (lf 8255266891) (lf 8255266891))) (node (node (lf 10403029131) (lf 3522871) (lf 129749620555844) (lf 10403029131)) (node (lf 90068884532267569981440010) (lf 1117005968225271886) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1071978770998018190) (lf 860288693830090772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507124990184) (lf 8707709960891962720276) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5570256915) (lf 3178861) (lf 5570256915) (lf 5570256915)) (node (lf 64325524299827) (lf 7600923328666862616592) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357895706) (lf 778308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943288) (lf 9002902910864219226148) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 981874338628845584) (lf 12550643867) (lf 12550643867)) (node (lf 102816351084699) (lf 8855419035764380090414) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1062972120894373958) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 11946033202) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3391763) (lf 9003056040948131495986) (lf 1409359877)) (node (lf 303139) (lf 963870386754863158) (lf 303139) (lf 303139)) (node (lf 1900742) (lf 8265123242996786741326) (lf 1900742) (lf 1900742)) (node (lf 13429788193594314408036) (lf 945832893065232396) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094371930116) (lf 3178821) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 15906349221) (lf 1135026965952036954) (lf 15906349221) (lf 15906349221)) (node (lf 14698602707) (lf 12819136548) (lf 14698602707) (lf 14698602707)) (node (lf 16577880243) (lf 6936723459416915230756) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93091568025198314593337364) (lf 8264925057125391384604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1567320846489067610) (lf 15570108479) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 1153058410315186360) (lf 115459861659686) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569877) (lf 837759151358033948) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723839311901) (lf 1008908577555300404) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 1099000918718709842) (lf 7047258149) (lf 7047258149)) (node (lf 909407) (lf 134152767569976) (lf 909407) (lf 909407)))) (node (node (node (lf 1105927) (lf 3473695) (lf 1044938474622844988) (lf 1105927)) (node (lf 6912598055) (lf 963877535123947578) (lf 6912598055) (lf 6912598055)) (node (lf 14698504331) (lf 666607518017028104) (lf 14698504331) (lf 14698504331)) (node (lf 2072813) (lf 6936723450620822208532) (lf 2072813) (lf 2072813))) (node (node (lf 5301723143) (lf 3457359) (lf 5301723143) (lf 5301723143)) (node (lf 131403384971407) (lf 6862891436130552741904) (lf 131403384971407) (lf 131403384971407)) (node (lf 1761367) (lf 1099000915631702052) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 120957285662756) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237139) (lf 3359103) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925158) (lf 7600923335263932383260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810589) (lf 1004411580500721714) (lf 1810589) (lf 1810589)) (node (lf 16846250171) (lf 846767994779959334) (lf 16846250171) (lf 16846250171))) (node (node (lf 6936696433977169445004) (lf 95668450787374) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 516151) (lf 1080981565829988404) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 9002758780282980319240) (lf 7047274567) (lf 7047274567)) (node (lf 1827007) (lf 15838576708) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 990895278289256508) (lf 13356032135)) (node (lf 7046750217) (lf 1008911880586788928) (lf 7046750217) (lf 7046750217)) (node (lf 15839494284) (lf 1004392886252634124) (lf 15839494284) (lf 15839494284)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 3178845) (lf 44531361882121) (lf 44531361882121)) (node (lf 92487031319406406267060242) (lf 837748699420852240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 66526963769431) (lf 14966669354) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 9002839860469435924516) (lf 16712130775) (lf 16712130775))) (node (node (lf 828750302433935496) (lf 734172510832263184) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136902151184567) (lf 1080959575597154350) (lf 136902151184567) (lf 136902151184567)) (node (lf 106390194929471084095471648) (lf 1062972120223285308) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 114852675792889672121417788) (lf 120957688315946) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319063) (lf 1116999921649516590) (lf 1319063) (lf 1319063)) (node (lf 9445602264933595545760) (lf 8265069186607118663734) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 1062924286098440200) (lf 1908841) (lf 1908841)) (node (lf 17249050817) (lf 129756465823826) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138823) (lf 3440907) (lf 846774592386596914) (lf 1138823)) (node (lf 6510092321) (lf 136347495333923) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 8855401031261475225664) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 127552744914956) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3473723) (lf 1099008059235991620) (lf 13624270987)) (node (lf 12550758539) (lf 981902379597906006) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434513) (lf 1004413777510744084) (lf 62127843434513) (lf 62127843434513)) (node (lf 1990771) (lf 81369766592532) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286629) (lf 8855301925681393827856) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003542139035) (lf 655423) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955257345633878072) (lf 9002956954059747770404) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627467) (lf 1080953530431176720) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 9150666020136072118318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 122609103208522) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 127555295051826) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3277077) (lf 945857082321043512) (lf 2483134469)) (node (lf 1351843) (lf 1008906383028650038) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 9150666037728258162766) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868452) (lf 9003074034455920082956) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10537279629) (lf 3293509) (lf 10537279629) (lf 10537279629)) (node (lf 129754989936804) (lf 1117015865977405536) (lf 129754989936804) (lf 129754989936804)) (node (lf 14698569875) (lf 1004406082002976804) (lf 14698569875) (lf 14698569875)) (node (lf 9224480056519836713138) (lf 6936741473815424745508) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931262867980292) (lf 3449251) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 864776894657495068) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810651) (lf 15838576703) (lf 1810651) (lf 1810651)) (node (lf 8389615723) (lf 129753513033766) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736280076) (lf 927831143905607708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115557187741) (lf 927847081589604404) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 129757338239064) (lf 7852564549) (lf 7852564549)) (node (lf 2105583) (lf 12617121852) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 7748524327043827548220) (lf 2617434119)) (node (lf 127005875364007) (lf 1080966176089964602) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509461643) (lf 12818907144) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211023) (lf 7748398204264028389396) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3244369) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664227982) (lf 8855139796094808195088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 1004403883113906214) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980582645) (lf 6789203550022498926628) (lf 16980582645) (lf 16980582645))) (node (node (lf 12282159251) (lf 3473791) (lf 12282159251) (lf 12282159251)) (node (lf 1515577) (lf 9150449837458353291292) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 122607492595762) (lf 794719) (lf 794719)) (node (lf 68727732084845) (lf 1062940778772856870) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414157133615890572) (lf 864786796906020910) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564855) (lf 1080983764853276724) (lf 1564855) (lf 1564855)) (node (lf 7986798631) (lf 103363220307976) (lf 7986798631) (lf 7986798631)) (node (lf 8658067569) (lf 134153707094086) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1188959098322862084) (lf 3522863) (lf 8707854098070271393852) (lf 1188959098322862084)) (node (lf 7046897673) (lf 1080971125838446656) (lf 7046897673) (lf 7046897673)) (node (lf 44535523139599) (lf 122604942458892) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129856946281) (lf 801722102901522452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389081661512728584) (lf 3408225) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 133603213598867) (lf 981863889644191760) (lf 133603213598867) (lf 133603213598867)) (node (lf 1549304248956297302) (lf 122606955724842) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781975) (lf 846766895268331556) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165808402568) (lf 89619861766160) (lf 101165808402568) (lf 101165808402568)) (node (lf 1531963) (lf 9297978763947629002798) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 14965932100) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245789) (lf 7305739408983605051434) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269911) (lf 102265520603188) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 9298276005921082507318) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 7305577262904345001996) (lf 16175145191) (lf 16175145191)) (node (lf 17248952545) (lf 15838576728) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 891810587452407858) (lf 1204363)) (node (lf 15100813469) (lf 138549404860468) (lf 15100813469) (lf 15100813469)) (node (lf 14430101703) (lf 9150566950839874437184) (lf 14430101703) (lf 14430101703)) (node (lf 16040943787) (lf 8707664920497642422284) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3350935) (lf 1098989367538155594) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 1117010368419266646) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271052884099088) (lf 1044940126843371540) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986896979) (lf 1098959680724140052) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 9150512881256066826256) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675162) (lf 14094426194) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283625) (lf 9003074047650059616292) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 1134996725959720976) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 864791188308672564) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925283) (lf 129757338239056) (lf 1925283) (lf 1925283)) (node (lf 1056879) (lf 12348588088) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 7748542339243313807416) (lf 4630814725)) (node (lf 1351717) (lf 1116992774085738550) (lf 1351717) (lf 1351717)) (node (lf 12175256455500754599946) (lf 9298239996915272777818) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941739) (lf 6936714443421567451156) (lf 1941739) (lf 1941739))) (node (node (lf 10537246853) (lf 3260743) (lf 10537246853) (lf 10537246853)) (node (lf 129754989887628) (lf 1117024662070427760) (lf 129754989887628) (lf 129754989887628)) (node (lf 14832787605) (lf 1004413778584485924) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867109) (lf 101166076067876) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537312403) (lf 3219847) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 1116978477548339228) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 16375513151) (lf 14832853149) (lf 14832853149)) (node (lf 8255135803) (lf 801731999043043366) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730843) (lf 981891931620196380) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100906021021) (lf 1116998268757737524) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443580645) (lf 1062977062656868447) (lf 16443580645) (lf 16443580645)) (node (lf 2056431) (lf 129754989428796) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 909830484728037436) (lf 9597689991)) (node (lf 1035923583015338118) (lf 1135014320964337722) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832722061) (lf 1004411577682149384) (lf 14832722061) (lf 14832722061)) (node (lf 7449731119) (lf 103364025614356) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3424599) (lf 11745222791) (lf 11745222791)) (node (lf 63225610018867) (lf 7084333429808762830864) (lf 63225610018867) (lf 63225610018867)) (node (lf 103367511432038939215151174) (lf 1004413778718703654) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 7748434241857140441124) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 10939293748) (lf 14429905047) (lf 14429905047)) (node (lf 4362543159) (lf 8855401011470265925660) (lf 4362543159) (lf 4362543159)) (node (lf 1843423) (lf 122607895085112) (lf 1843423) (lf 1843423)) (node (lf 70926889492573) (lf 9003056034351061729318) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 221207) (lf 963865988708352046) (lf 221207) (lf 221207)) (node (lf 11806492703664705601592) (lf 1135030259721961524) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577798375) (lf 9127526408) (lf 16577798375) (lf 16577798375)) (node (lf 8658034785) (lf 14093533264) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1138699) (lf 3375413) (lf 945864778902454340) (lf 1138699)) (node (lf 1333122668064718856) (lf 1135014321366990912) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 100949364644900102929432590) (lf 1004392886789505044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161132323242088) (lf 9002812830075578630164) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 87970662170764) (lf 3514795) (lf 87970662170764) (lf 87970662170764)) (node (lf 1089973376418857106) (lf 1134986279256490000) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978131) (lf 11945893938) (lf 67626206978131) (lf 67626206978131)) (node (lf 2039929) (lf 9002857874867945439268) (lf 2039929) (lf 2039929))) (node (node (lf 1946378251) (lf 837759150552727568) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550665770) (lf 9297996778346138517550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942181) (lf 122610311200836) (lf 942181) (lf 942181)) (node (lf 141304224719069) (lf 891806189405896746) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237135) (lf 113260637044788) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 9150449853951027707962) (lf 1630403) (lf 1630403)) (node (lf 16712081641) (lf 7305649320498383061004) (lf 16712081641) (lf 16712081641)) (node (lf 3162371) (lf 134155183489116) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 828760192534904882) (lf 155655)) (node (lf 8191210140627507527822) (lf 119859854393396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221259480481796) (lf 9298239979323086733370) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 101164465455116) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3424567) (lf 115454627168324) (lf 5033517067)) (node (lf 10994736881380318601250) (lf 1080977167783411747) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998051014) (lf 14966489108) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507192107241) (lf 7305757411287486660628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570207763) (lf 3424615) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864371) (lf 8264979093723850162192) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961290) (lf 12819333180) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528305946681) (lf 1098968476817063972) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107389979) (lf 927848735286345744) (lf 6107389979) (lf 6107389979)) (node (lf 138001394393267) (lf 8855401021365870575662) (lf 138001394393267) (lf 138001394393267)) (node (lf 106994141370981130044981282) (lf 122608834773062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 101167015591986) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 9002956961756329164850) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 878307492667850806) (lf 15100813457) (lf 15100813457)) (node (lf 15503777927) (lf 9298239982621621616704) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 8560136003903971360780) (lf 1941613) (lf 1941613))) (node (node (lf 1206973497100812292) (lf 3506497) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15906349227) (lf 1080983770423492698) (lf 15906349227) (lf 15906349227)) (node (lf 12470404365078690807826) (lf 1004393987374891044) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16443662547) (lf 91270471270436) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220629) (lf 3195253) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 9298167898639304491024) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555816989) (lf 14765514844) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 103365233573926) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 33537319477261) (lf 107212853116956) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 864793387331960884) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 1062964968028889170) (lf 7315726437) (lf 7315726437)) (node (lf 1007679) (lf 120958627840056) (lf 1007679) (lf 1007679)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 891816085010546748) (lf 11074117765)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 15772278987) (lf 122607492390962) (lf 15772278987) (lf 15772278987)) (node (lf 1974509) (lf 8560027921910960783380) (lf 1974509) (lf 1974509))) (node (node (lf 5301739535) (lf 3359055) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 1135043458626453624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376283284) (lf 1044925280483532836) (lf 16376283284) (lf 16376283284)) (node (lf 13724918087124272316468) (lf 11006509092) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1237015) (lf 3473789) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 8855274910680699322396) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 1004406082942500914) (lf 15101304989) (lf 15101304989)) (node (lf 16846315739) (lf 7748461264554416341030) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 1116999920441557020) (lf 121506572181645) (lf 121506572181645)) (node (lf 1135012671898730652) (lf 1117005965339246644) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1099008067021611172) (lf 6936714436824497684488) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 2023615) (lf 720964) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 1098981670956695612) (lf 13355835527)) (node (lf 7046750245) (lf 981890282822516800) (lf 7046750245) (lf 7046750245)) (node (lf 15839346828) (lf 1099000913752653832) (lf 15839346828) (lf 15839346828)) (node (lf 16040943823) (lf 9932832788) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898509) (lf 3440987) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031319406406334308386) (lf 9150368766067990708240) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108007568553951382) (lf 1062972118746890278) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 6936804524210208047140) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458901) (lf 123156241842243) (lf 12416458901) (lf 12416458901)) (node (lf 8120639541) (lf 9298275991627431346204) (lf 8120639541) (lf 8120639541)) (node (lf 70925010280529) (lf 1004418178241675324) (lf 70925010280529) (lf 70925010280529)) (node (lf 114852675792889672658419804) (lf 111062083518506) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778255) (lf 1080959579020197934) (lf 778255) (lf 778255)) (node (lf 141300197728441) (lf 8265006136212335362102) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781959) (lf 828737102790721544) (lf 16577781959) (lf 16577781959)) (node (lf 17249050873) (lf 16375513168) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1138821) (lf 3490055) (lf 9002839868166017318962) (lf 1138821)) (node (lf 6509830173) (lf 131952334995508) (lf 6509830173) (lf 6509830173)) (node (lf 56630687948871) (lf 9150512907644345892928) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266859) (lf 115458116829196) (lf 8255266859) (lf 8255266859))) (node (node (lf 11476770955) (lf 3359035) (lf 134148203937860) (lf 11476770955)) (node (lf 12550791339) (lf 1117005970372755534) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 1004406080929234964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140753663541484) (lf 9002857866071852417044) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570453523) (lf 3244397) (lf 5570453523) (lf 5570453523)) (node (lf 29140480991253) (lf 7896071233846752313360) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439179) (lf 1826884) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950812216) (lf 7748542328248197529636) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698127515) (lf 981891930814890000) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109995) (lf 8855446057362144362542) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876163) (lf 1099000917913403462) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 115460666966066) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483101701) (lf 3490067) (lf 846777890921480248) (lf 2483101701)) (node (lf 319523) (lf 963877534855512118) (lf 319523) (lf 319523)) (node (lf 1622152) (lf 8855446074954330406990) (lf 1622152) (lf 1622152)) (node (lf 1639371844329750628) (lf 9002902897670079692812) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10537246859) (lf 3195205) (lf 10537246859) (lf 10537246859)) (node (lf 15906152589) (lf 1080987066810892384) (lf 15906152589) (lf 15906152589)) (node (lf 16309215443) (lf 11006631972) (lf 16309215443) (lf 16309215443)) (node (lf 16846315731) (lf 8707610890496253411364) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243008891726479364) (lf 3375481) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 93091568025198314593222676) (lf 8855220867485170778140) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1567320846287716380) (lf 15570821224) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153058410180968632) (lf 11140792358) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51131384569869) (lf 878304192388087836) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810909) (lf 1080966172666970164) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852630117) (lf 120952655151192) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 12617023548) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 1062952873400762428) (lf 1543577607)) (node (lf 6912663591) (lf 981891933633462330) (lf 6912663591) (lf 6912663591)) (node (lf 15772246155) (lf 738665112055087112) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 747678907909849108) (lf 1957999) (lf 1957999))) (node (node (lf 5301985295) (lf 3490127) (lf 5301985295) (lf 5301985295)) (node (lf 855780147877691534) (lf 7084252365015470014480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587207) (lf 12819152934) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114419) (lf 127554355527716) (lf 16712114419) (lf 16712114419))) (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651925142) (lf 7896071240443822080028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 1004413779524010034) (lf 16980353181) (lf 16980353181)) (node (lf 16846119099) (lf 846767995316830246) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117288054694580748428) (lf 107214061076526) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516143) (lf 1117010363385823284) (lf 516143) (lf 516143)) (node (lf 7047274535) (lf 93467615510536) (lf 7047274535) (lf 7047274535)) (node (lf 9445859000902036996286) (lf 16375513156) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7305658333200028598407) (lf 3440943) (lf 1044938474623008828) (lf 7305658333200028598407)) (node (lf 3825508361) (lf 1008911876090257472) (lf 3825508361) (lf 3825508361)) (node (lf 1695823) (lf 14966423564) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 6789203541226405904404) (lf 16040714415) (lf 16040714415))) (node (node (lf 10035172900632860393480) (lf 3277149) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 102816619585683) (lf 864770297587728400) (lf 102816619585683) (lf 102816619585683)) (node (lf 1549304248956297302) (lf 122606955561002) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130743) (lf 846766894463025188) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970997764232) (lf 878287698908119056) (lf 87970997764232) (lf 87970997764232)) (node (lf 16711622839) (lf 1116988373152989230) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471083827036192) (lf 1099000917242314812) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 114852565098911132447113276) (lf 127554758180906) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319055) (lf 1135002774548742190) (lf 1319055) (lf 1319055)) (node (lf 1153027620231151776) (lf 9150512902146787754038) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642343) (lf 9003056017858387312648) (lf 66528037642343) (lf 66528037642343)) (node (lf 17249018097) (lf 134154512400466) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 8560136024794692288562) (lf 1204359)) (node (lf 1319069) (lf 136350381572148) (lf 1319069) (lf 1319069)) (node (lf 12027664488512300269574) (lf 9150548936441364922432) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 129751768203276) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3506491) (lf 9002920943954426413126) (lf 11476885643)) (node (lf 15772115115) (lf 1008923975214694486) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192721) (lf 122605479264276) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 7453376399873705295892) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 3285391) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286613) (lf 9150449830861283524624) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410684874907) (lf 1564752) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554793) (lf 9003001990056021557284) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 1080971122617221136) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 9298239972726016966702) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 1062960569982378058) (lf 1892547) (lf 1892547)) (node (lf 9445872510601273245884) (lf 129754318340146) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630618117) (lf 3293461) (lf 101160975892536) (lf 4630618117)) (node (lf 1368227) (lf 1008913531129298998) (lf 1368227) (lf 1368227)) (node (lf 58829979639883) (lf 9298239990318203011150) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091627) (lf 90169885884436) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537279629) (lf 3342661) (lf 10537279629) (lf 10537279629)) (node (lf 129753781928076) (lf 1135030262339436640) (lf 129753781928076) (lf 129753781928076)) (node (lf 16309182611) (lf 122606552907812) (lf 16309182611) (lf 16309182611)) (node (lf 2007157) (lf 7305676355290286866468) (lf 2007157) (lf 2007157))) (node (node (lf 1243022086335799300) (lf 3506553) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 65424633159703) (lf 963856087936040988) (lf 65424633159703) (lf 65424633159703)) (node (lf 16980353243) (lf 15839256684) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 134151559610406) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736230924) (lf 927848736091652124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472891) (lf 963875879145439284) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564517) (lf 134155384815704) (lf 7852564517) (lf 7852564517)) (node (lf 2105567) (lf 12617187388) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764917767) (lf 3260709) (lf 8117459208518689669180) (lf 4764917767)) (node (lf 127005338427527) (lf 1080971125435793466) (lf 127005338427527) (lf 127005338427527)) (node (lf 129207314768011) (lf 14966390792) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584210991) (lf 765693306419363860) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3162451) (lf 13892722831) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 9150287701274697891856) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 1004406082137194534) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 6936777502612443775012) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 3506559) (lf 14429642899) (lf 14429642899)) (node (lf 35737953558581) (lf 9298023790048298139676) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 1044940128856637490) (lf 778331) (lf 778331)) (node (lf 68727732084797) (lf 8707773021182350671910) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270363) (lf 878307492130979886) (lf 270363) (lf 270363)) (node (lf 1564847) (lf 1117012562409111604) (lf 1564847) (lf 1564847)) (node (lf 6912794663) (lf 9127362568) (lf 6912794663) (lf 6912794663)) (node (lf 8658067553) (lf 13556645962) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1122439) (lf 3162419) (lf 9003056046445689634876) (lf 1122439)) (node (lf 1333096278577676296) (lf 1116998271643877440) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 61028197556295) (lf 1004423672578670604) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946257) (lf 7748434233061047418900) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035389081661512712200) (lf 3440993) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 837769598262853778) (lf 1008885487811067920) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 189124053827673) (lf 1004423674591936554) (lf 189124053827673) (lf 189124053827673)) (node (lf 16577781943) (lf 846766895805202468) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808386184) (lf 107212047810576) (lf 101165808386184) (lf 101165808386184)) (node (lf 33539064487979) (lf 8264979110216524578862) (lf 33539064487979) (lf 33539064487979)) (node (lf 1153045214564941984) (lf 115454224400447) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245757) (lf 7748461266753439596586) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269903) (lf 107214866432052) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 7600923351756606799930) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 7748299120674179547148) (lf 16712016103) (lf 16712016103)) (node (lf 17248952513) (lf 16375513176) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335435) (lf 3326221) (lf 945853783786160178) (lf 1335435)) (node (lf 1319057) (lf 138551552344116) (lf 1319057) (lf 1319057)) (node (lf 15503843527) (lf 8855446067257749012544) (lf 15503843527) (lf 15503843527)) (node (lf 16846250187) (lf 7305739392490930634764) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3375425) (lf 1062970465587003480) (lf 1155085)) (node (lf 12684976293) (lf 1135024766928781398) (lf 12684976293) (lf 12684976293)) (node (lf 1728595) (lf 1062930883168428052) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 990873288056700948) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 9298086833846011674640) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029609626) (lf 14966997074) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 93469628776486) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944730714125) (lf 1135014318145765392) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738222026781) (lf 963870381587218484) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 134155384815696) (lf 1990851) (lf 1990851)) (node (lf 1056863) (lf 108863999754296) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 909828285704781880) (lf 9463472261)) (node (lf 3557072901) (lf 1116999922186387510) (lf 3557072901) (lf 3557072901)) (node (lf 12175328513094792527882) (lf 9150666047623862812768) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 7305649324896429572116) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155205) (lf 3162443) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 1135039058432458864) (lf 1433647) (lf 1433647)) (node (lf 16443400341) (lf 122606553006116) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867061) (lf 103365099356196) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312389) (lf 3375485) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 1134992876326256668) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843421) (lf 16376127604) (lf 1843421) (lf 1843421)) (node (lf 16980599027) (lf 9002812839971183280166) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638229) (lf 1008895937198424092) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559197) (lf 1135012667535654964) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 1099008066416705644) (lf 15638241445) (lf 15638241445)) (node (lf 2056415) (lf 134153036005436) (lf 2056415) (lf 2056415)))) (node (node (node (lf 10134560903) (lf 3375401) (lf 8117477222917199183932) (lf 10134560903)) (node (lf 1035927981061849222) (lf 927847087293972544) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906463885) (lf 945830694914506760) (lf 15906463885) (lf 15906463885)) (node (lf 16175194347) (lf 9932668948) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892706439) (lf 3211609) (lf 13892706439) (lf 13892706439)) (node (lf 32439150206995) (lf 7600842263873569800208) (lf 32439150206995) (lf 32439150206995)) (node (lf 103367511432038389123694614) (lf 122606687223846) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147479) (lf 801730899531415588) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659209) (lf 102265520676922) (lf 10134659209) (lf 10134659209)) (node (lf 66524816023607) (lf 9298122869240100470812) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 103358656929852) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 97867943788586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 963877534318641198) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 1117024657037197364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257863) (lf 120955406614536) (lf 15638257863) (lf 15638257863)) (node (lf 8658034753) (lf 720976) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1006739467) (lf 3391797) (lf 108857557303364) (lf 1006739467)) (node (lf 1333122668064702472) (lf 963883583041880142) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 100949364644899552838074382) (lf 1004393986301149204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510992464) (lf 7305739396888977145876) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 87970662154376) (lf 3539297) (lf 87970662154376) (lf 87970662154376)) (node (lf 8929061901273685835922) (lf 7084369458605781860368) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 12819251250) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528440393817) (lf 891802890871013412) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3959660571) (lf 878304191582781456) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 8265006131814288850990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876647) (lf 129757338239044) (lf 876647) (lf 876647)) (node (lf 141304224719037) (lf 945849385739649066) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564823) (lf 113262784528436) (lf 1564823) (lf 1564823)) (node (lf 1663171) (lf 9298023806540972556346) (lf 1663171) (lf 1663171)) (node (lf 1117024664621465828) (lf 7748371178268217606156) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3187075) (lf 129757942218856) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p32669 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6340e682af242148667a98f4b1c9a00ec90bc6c70816485645a892aa427041420452119e6a1d8479b520f875a48360a08b3ca417453c42f520984360fba903c22107dd481636381312407462c495520180ca47f489f472f80c21cba8ffc06d0bd610a28fec0dd01b2009a8fdc597003644fa8fcc3d50dde05441a745758aaa1f942b545418a8215d28efc15323bd47de106839f23eb05fc0d951f3841e23fc0d988479156211a8ebc21523ad47c63a2839281f301ec10f80f900ca035412c456f8aaa15ba8f7c6610cbe168a8f6c3d502a20d2a8f5c8f7126724d449951e98bc217fa8f3c7b30f761e32204c3f5007604cc8c28408a3cb062c10351e38802131a8f0c18b015e07328efc5610dea108c27451dd8ac242d48e686f509d1476e1118170a3b31fa488f91cb0b45475e2aa87e50ad644ac1f0439587a60e528eac1eb03ea05b28e9c2230ae9474630480810b0e0a24482886b913a21aa8e7d1cb239b018412f51cb8bd217943e751c9851e0e4a174c23305d1471e10b816ca38b1d141ca511f8fd2447a8e1c7ed07d9470611b85e104b546fe7ea90b51e6d432e341886da19621b28dec0c5058d0e5e1e98396a3770f4c3a28396a37306340e851b78fa61afc3b551b5843246ce05a80fc85ab0f5c16a51b187a2086c1f451af85a246b633686690b4546ae26784f2a35308c4040828aa34f1eec3d8872ca34b46848d2826d1ffe1ffc7b751a59e6a1ffc78f51a38faa1daa8d0cf2904da3f2a8cfc15309cd46761e986a50d520e62861c3f90c22430c8cc4407806e101a8cdc1eb03ea05ba8ccc231010e0a2a8cbd191232b1a9c26247ff8b6218241fa8231010200dc3ff48b591e222d28c9c1eb03ea05d28c8c5c50db5463e0838039064e43bc8c6d0e70265462e4788836a31308ec0a7811b04be165417d51878b821e1c36d5185916e20e644e8838a307164c2ca8750a303162c2c68750a16b17ac85a517f8fda1e4a8bec7f904520fba8bdc657079e0314162517981aa03f28bbc3c322eb1fb41f751738fb20f7a8b8c5550fc2125c2b6516f844a0fba8b6c3f5080f16c4203516b8102243a485c5af121545a634d810502660ba48b3c0ff1061459639f87e70f9d458e1fe85630ac210a28b0c7f90af11c8e38d87230f9d21de043828881ff24ec43b40fb81fe07bc07d515f846a012412245798aba08a42bc515da2ba16dc2d99094a2bb3c142d78f0682ef3b041328f2882e705cc0f68176a2b7048c25c433b879a0cea408c031080e01d440888aea24f0f2489351598062101a8abc3fd00ce03842145155867e42d28a9c02721760bcc1a75151913e453e4a7886ca29b38dc1328e4aa29723d48a4c943107d451e3419145a196231a39fc7410e7e168a8a1cec71e5609946ec51418c3619c289fc23704b942d611b90b4a27b0f443f9836d07e144ee1e883f0a27316f436a85fea26f16f439085fea26b060428651338cae1a0a898c65704920b1a245c56301c2122a897c74709661472896c555042a449c2b6912b914e23ee47e88faa2530f043c75127842a0f8a892c0450226009a891c15104420dac0ba51218e7a061c1bf511f8cbe1f3a88ec55d0a8615d20eac6b302460bea0e9c1d303d60752884c587221218ca88dc313020a04d288cc5d700b2106a408c93d1021445e332868ea22b0c8c121472f80da10c2395c72f0f661caa889c7e90f19444687e8854a21f1d7c319490f805603b40534805900a243c317510d917222b2201c3f50805442e2c39109921a24ec4805107845a00d4121440b87ea102a882c6090c5d440e10b8170a203101c31990ff916243f6496890ea1f31d843644865a1f22192403c80712521b223ffc28b10ca1ffc456840aa1f71be40ae834e917f22fc87cc93b115943de0b2815f040d43d62da803b081543ce358874f05f943c60838134a1df16dc1938242a1db1be40ae84e6a1d7083c0f4856b1092253c47950e981ea25044a18822a1cf215c41ac917106943960f488e51286212a871c0ab117e24ec40b50e18e2e1c743e750df8cc61a3a86ec1ef03da0b543e18350a1b7199416a50d98e86147286bc55d0af118d62f0834500d2097a318c6350af618c286ac1670d270584103468d8d1a1ed434950d38c0e18ca089c1150226081a868c87712762492245c66f09151e5e1eb82d28f2b1e543d88796a15b08ec85650cf8ac6122a866c7af0d062534865c94f1231432649d88be91731ffc45c48c19276219245dc8bb1181431630490c492171d8431948d9900e2362400c801121522ee40088baa18f1c0c70c50c5921a18ca861c43f101621a2860c7d50d05231670482ad1c2d0b3e1eb82ce9017202c462485d92762172433c92d10cd42fe36184f10e2503de07b90bd91f2209e48f882682b7055c0ad8026a17705640aa8026a173053c0a6802687df0f441f750b7818a03d285ac06d04bd42ce2af8445091542c61da821b07dd0f861e483e0a15f045c17d4beb86c60d9c1ac8beaa15b045c35482faa15307b40fa81d0a14b085c0a88174a00b429480290a91dfa0c0c80d50a5a14a0c6418083151dc940c68188319062a3b4a855c7b90f6206341ca50a9860e0c7476b50a79d7e0c447c45005a00a4296852830d06463b52852ceed0612403a818cebd06463eb2802cee7200a0c44818440587ea1012851c21507bd) (ReplayFast.packedGroup 6 0x23cc4a7888f06260dfa88ac22d0b5e44521bdc3cb06f50dfe1e5837e87030f2c1c0450b8aae142a26ec55909b9137e2ac84de88ff156c23f447d8ab611f221ec3f9087911061fc844088770fe421d44ab87f612aa2b5c5550ad515a62aa85688aeb08542ba51f187a647c286cc55f21b1470e1e891c2a39b08dc8e6519f8ac2467a8e2c3d3238945562f59154a2e3084c8b851278fca449a8ccc6112331488e1129178a2b71acc8ad50f587ea43d2883c5b3220d447610e911ca1e708ec87951218796448288cc3f7223144be2af912ea1b70f5c86d42d187ae0b4216bc3d705ad091611a8244891f158c24745198abe146222cc3ff08b142be11d90ae8913158c24444878ac6121a246c56309190d361ea834c86a30f541a8435387aa0d4a1ccc3d307310e4e1e9839287230f4c1c8425f846e097a12dc23704b5098611b826085ef08ec17b42fb84760bea25cc4010971096611b825889d7158427544e98ac213a2273c56109cd0d2e1ea834a869f0f541a750b187a642c217fc23b05fd0be611d82f885fb08ec17e429d84720a72214c3fd0851138e2b084e289cb158427243eb87a20faa1f6c3d107d90fa61e883e8a167198c85945218abe148228ec55f0a39146e2af851a8a3f157c28f45738aba15ca2b8c55d0ae115de2ae8576a3ff0ff48ff51f986de47e2906c5c522bd45de10d9176a1db158487641d58476075287dc3d521f518d611b8634a40b0dac59e83e502d20f441d99223176147760a7921c9daf0dac76b51d397b646262ae88629daf2e9434a8a1707662ec417c82e51d75218e29f91d28a2316f436d43f197be0b4e332869084bb019489f40f984ba0f4411083f104ba03e476b8a1706d62e941e6920d05a601c40b18ea704ee4774916886285a708841e88ea7216a3b0c71b8cb1142e2f8c0b78ecb246607f40a79189179e0b4c12f8ebb099e16242c985952396041476486db07161d442888ed3237e4812906c169234a4832911c17f073601dc03d8afb04163a9c443cba5079a285c9198bcf0ab21b9c0a4833d1116221c47e8935109e224c0f4838101860a04169c25904be1794169521f899e2f3a90ed0b504be1784218521b8a5214ac5eb8bdb0abe474a8d2cbe31b8a46948dfccb123a6488c76651a589822856769921b1d8121860a88693828205ba12ec0f91d7a3b5c07c837302a20f541988bbd17c61f641cd83c907ba228c49a886104f217b413b8071115222ac4a58a151d4e0cfc75d8693054a0974060919b02de38dc59e83c70732088c01691690e622f6c295876a8d270dcc0a8807117c62ef43ec83c91bf209740b78e37043e085c1118afb167a2f6c07681ab225909761b98cb100e2286c50b814302ce0d1c1ea872f086217ac12e920f02821a4c1e351979da61d7c766484b909607a242fc5890b7e1cbc12e42e38a46130a07cca171dae0e6c5f182e323221714354824522be465c02191bf0a4603e40b942e39dae0e6c5f191a5237e0f4411083f10736285c8df836b098e132c0ea852301f303e41b58ba507662ec47258f291e460b8c20440f986d62e941e68221142e48cc5e783bf0ab21b9c0a48b3d067a220c445894f11fa20f442f884f06d62e941e6839b142e0aac1d980f917622bec0bf820b036a07a40728276a37f2ef41e487d907ba228c49a886104ee01c40b9837302a248740b782171679469650b8ed7009209142e185bf053e0aac8d283d104420fc40b4836b0862103485a8dc9243e46fa8d2c58907362f8c5de83c90fb20f74451893510c209dc8d28fad24363e728d2ca1b142e0dcc1ea91a4a43f486c794520f8232044c8cf9156a34b01c42188167028204ec1e383750d2646947004693a4021cbc0139163032a1a4a8f2c03b08153be68c2840a9daf483c8f28be31df2481c76b4ee7820e102276bca1b142e2ef476b8ee702e60eb403c8b3d042e478485c81709daf2ef43ec837302a2487c19883c91d5a38f41ee833f11463b5c49a810510c20ba413b8879005a20de478883702653be65f184c102822cf477c83ad240e2ef2915c5bd0bfe48862ca86daa41f47945f185c522be285c122804302e6481c5de837302a248828f2cbe3241e4794915522f926a2182915cebd2456481c917523382a647740b75231926a221a917cbbd06e61f64198833f068a48bc90fc3ad243d48be1e48a151dfa38f41ee8ed7114624d44308277005a45a2915cebd02ce0fbc915522d979e247c373814911120cf2915c127177a0dcc19f920d07920eb41069173114e23f44228ef90a4647dc0d98bb102f206041ca92298e9e2f5a77cccb523a63be4911c52b17b5434686882e8a3cb2f8c9079223240e2ef48f2920d075a3e6a8f2cbe3241e488c9038bbd142e012412285bf0b12286c1b9816102d2059c1ea84310e5e458c9148b3d027248048f28026a4530f241d6820d22e6228c49a886104ee3ebc90d8fbea44f19943455225851e0e42911d207177a285c9108151029e0dcc12f8589048a010c0b95221a43a487e59e80c1042e1f641e481cd031a2ec41d083dd114624d4430827700e205ba90ec3c9041a0eb48b988a3126a218413c82770bda48660388432a423096412d800d0b120912907cbe31d4e3c949089219177a05a49078f531e96372c90dc031242d48660b383eea423481c5de9219075a0e8459e8bb1042e)) (q (ReplayFast.packedGroup 6 0x912431cbe3167a46f43ec820d07360f8445388fb21ae2f6c2b68ebd06ba2e940a8817500f62bec8b8849310c548de7d58f611f3a1ffc7035235909a23ca919c18f17ad48b640788f2a44b05040c7817302e2073c03c80b12171017e02e805f040d04f609e8026a43f2024417521d8b7617fa90dc0f9241f088489d40f7892e03dc8b8520583d22142900c0f30d0247764158922a2d3077c0da4a158b6a485a430c5bb23d103e65f1839b06aa03e45de83730fb205441ee88a3245e218450a8217231e01c403d807902d209fc57d82450bda435c2e28bdb22d2476629184caa31f085c3494a15977a0e6c1aa8be30fb20f74451922f06e6054459e82ad237a28548ec8071231d47660b791cfa2be45662df843290c303e45de839b06aa2f8c3ec83dd114648bc1b98a1b142e456410b886100e201dc03d807902d209fc57d85ed21ae2f6c8e785230a4a2f5c0c784c5039e12d48e8c0b1004d473e3ec83dd1142241c88e8bdb239e189c3b8854d0d6e132a430c21710c145665de835502a2456459e518f80f609fc57d85ed231e473e4a88493092e2f1c5ef91c98cc61a228dfc41d09d146f6291921aa35f2f5c21a91a58e6e247a8acc39b17c61f641ee88a3245e46fc2918a1522b201c403d827f15f617b48b4918fa1ae2f6a8b9c0c701e945a64a88493092e2f1c5ef86630d2145665f191bf02de45648d24a158446087c5ed8afb12a2124c24b8863978e2f7c1f8c64721bd03e61df80f8849f04fc09c91fc81f303e41f2824f07e20a7c2d282450086091c50d8a1706d6218c5d2824916dd0fc659e83e506aa2f8c1cd836b174a09245b78a1500e201ec57d91bf0a46435c1d98bdb17621f5c39c912d128a252491788fb04fe45c42f683f0942b2cf41b58ba504922dbc2d2824707ca2f8c8df8dc504da3b3c8ac816f03fa28528acc4c1226b3b042da8ed294331f5c295856a942b0b5486d866d0bfd093e59e80f9048e2f8c1b58ba5079a09245b7824f142a01c403d807915f6091410585c30b7e0ecc14f922717620b3c1688bdf02fe1ce406180e10c9e1f545e3855b092a03d4410880f066e213250ac3e51436285c14f8863859e0b4410281fd0f8619b40b7804922be47f42df911f0861093e07c836b174a09241278b3d17c6285403d8afb196246fc2918a1910c62f6a50cc7d704162dbc1cd8a1907662ec489a917117be454e3239116a26b1ce40bf88f311ea223c8a48907070206d4887876c942b03e41b58ba504922dbc59e824707ca37148d2826d02de3b3c0fe82d521b619b489b8a14a1471994168488782461acc17e40f987ca0d545f1839b01f21694851824522be0ab41df83b3001a010c59e8bb10e7205fc1e88355226a2bec105836b110e3cd42d88f28a1470efc1f28be306d6454c1b583d106aa4814398873717ae157c8518ea6a2a7454c7535135a1ae44d41078bdaa2a72cf45f18a17216a47740b78ecb237e3b0c25e8ec909ca487a89ac73902fe435c5ed87d70a5644b44a48845036a027c07d512d8ed616bc3b6511f87ae483a88dc23723b1443e11891d0a2030f548a950eb8aaa43aa877c3f52201437611b921c90bf08dc42f50c3846e48ca85bc3d7235d428e11b91ce92b308cc8b4481187ea20424abc23724012556016813292a716bc8874951879244b24a7c3d3244915062ae8540929b1d0488f4943810e430a4a0c3cf237924f61eb91c892770f248b94935845a463a496c3f522b121de308887692531fdc347491f8aae44d248ec1f121b9245e01c90ee91fb00ec88d43e387920f8a162c3cf05890a1e1188286851708c4145428d84620a32144c2310511110e1fc844291e3084485b456d8aaa15b220ac3f70829106e1fb841a867b0f3419e4251845e0942163c3cf058d0b0e1e782c2887f0fe421f4339879a0ce21bec3cb06f9090e116824285db08cc17642eb84660baa173c23305cd23a61e490a287bf0f241ef43dd87920f721edc3c907b522ae01d840489530fec254441787ee105a20cc3f7083112961fd84a4894f0fec25345098aae1422286c5570a1911ee2ad847a8a0f155c283481591562052454c8ab115122664558898911b22ac4464875915621d2415c8ab105507a647e81e8822323f4088405b91fa016a422c8fd1089233e47e88ce913b23f4474482991fa20a20a5c89d0295002e44e800a9137227444d485b913a216a40fc89d103d204e44e881290f7227443d480991e2202240ec8f11039242648f891c919b247c4664871923e21c22ecc9350bb1220649a888091bb24d446e480d92862032483c943128123964a188e49123250c448487f928621fa426c94f1099203e4a7880e91c7253c47148c7929e231a447c94f111d220e4a78882920b245c49448ef922e23ba470c91711c1235649688d4918724b44614819925a206246fc93d11bd234e49e88d28b0f24ec2c347fd92761ff246bc93b11ad1ebe4aa87ae920725643d7490192a21eba428c9570f5d213e4a987ae909b25343d745d9920e1762424c9090bb1161e4808586907724142c3482f9206161a0f4c84f03d120b642681e8902b21440f4480f909207a20a5c83b029504464178110901b20b40884089902a022202dc80f00b5002e406800a9013202400548039006002a3fec7fd001520fe10785550ada23d44a1883f02fe06cc4a087390ed6) (ReplayFast.packedGroup 6 0x9ec11e82b705020a3c5b7827f043e03f213fc0c301ae0b1432e8bc684f709ec13f824706aa0d745d292c982a20d428eec6850c8e03e4347911721be08f43278b6f178e0adc0678281058945a61df92c917c62cf48ee916915f54b3620f85a2a597018489f52c98d0a4af45ed916915f6124c5e392c78fee0fc2962c07b01f545a634287f701f208f41129168a58701ec6ef523da47a15b28eed2bd17b6084c34287f701f208f43eb852b23ba15b2960c5e1227d4afe33191fe8a9308742a48576a57b1a1494dc7f5231115e63fa8578a2d30ecc323879d017224a488b80d1056e197c14e5139a2d203ba3c0c40d0bda01c42184685a2724ad43428781078a1fea89cc3bf0f034ad45ed868517be44e43fd87810f061dfc1cd8b3d177a4a544538845119e083c94d927b0a4e2f5c265812708da118c04f8435088a06c45e381df253b195423d529b892e49a457d5139967a4ad45ed86850fda2f8c295820f0fa22f7c94e856d11e644e44718627076647745d882ab0e72119c2368435123e4a6a94ed2b517b64a745ef52bb8a8e4ae610e8572a56b14fc959c2230ae54aa61138572a54b060429492938e6e143289cc39b25251a1634283c517be1a1407c839b167a4a945de820d0fc64a5445388a5105224249548bdb256649ec291852717ae44e457d92b5178e111495bc64d08c54ad6063865501ea09cc341513997be1a149528bbd07362cf49548bdb041a4acc89c927aa567125c57d854b24d14ab6222851ea553498c34252a587821a12942c20f250944e6291852717ae1d0c89c511d845215da342cbdf07362f8c342911d17b64aa45de8215255a49ec291852517ae4acc9528afaa55f085c95752a58faa030423684650c4e11149528bc6a567063c958c0b704324abe0a081cea55b2f7c24b849115f62f1c955c0b704324a3a954c3bf0d094a9e222848aa54b084c06386550d02248441488cf01ea11f403892a3881a10ba342c0f9047a2f7c5f187d507362cf4342918917b614ac107856d24f647745de52a192421a0a94ec49709222bec94e8bc6a53f11140cc874f0a3d4a7606b82250f394a6e29a8bd6a3a71074244468597be1a1457d849723a51a163428bdb09224a5e5e3821f252d4a663e184e8a52f035c3cec0b901f91a1611390d68cff1a143ce867ea52b0834948529391ea23e448389090eda1e8c34052918fc60f82947c0d701f94996313846a81f303e41e29264a51b08742bb528b9052229a944c7e507c149ae8f784630d12112c2fa85a2a4cf010c1225265a4ca2f6c59e92670a46149c9358bd6a50f10d423546498c921b643c6513980f610bc21985df227217fc324878ca50b45c48a581b4a50749ec1e08bbca503124c24b8bdf178e49fe32190dea4fb15b447d8872a4f71f9493a83e0a4f305cc93bc15106e549d6895856ca4e7031c23d526b81f21934935527192121a0a937d215080549b690a86caa4d703e43a18a1b142e11b43c6846305561b6436884451d8e2f1c2488bdf23de1a3a934c64d017211b2933d26701f23b34155864d08d9499e2a580f8a4cb03e4931c5450ae149863a1851ea487490c079525f9152248a92ec2270aed496e0219238a4b3089c2a05257a4a615ba92ac56d24a723ec4905251918e2082927c0d5051e49363328796a49719bc3cb52498cba0b1a923c8c708f949162f091cca3bb23d4483914911e6223c1cd83b3176205fc39c8381036a1db4140809f0c4e0ada8e7c0f523ba1a0a852c82710853b5e46c88b2998b0ecc17e48638e6e142a07cc0f90d2a218c9228ed7177a33148c8821721ae2f6c85285230282132a662ced7177a49144318be31436285c10b90d717b6473c662524590c603e45f1839b1436285c1aa8ed7177a0dcc1ea8151042e435c5ed92450a4614945eb81410abe063c0b784c5040e073c03b8079096a022c01352458aaa1f641ee88a1120e228c917889f042e0f24399876d12a21dac3138697109a0504327867702de2f7c03886890bda09fa76bc3bf10c72f8c07c873307362cf48c48bdb0fae14ac1078ed7248a2ef443181ef043e0f8457d88a711f622742b6917109262f7c5e386632166433c5eb8435123d491676b920ea48307f40ba523f8ad648f63b69225920e23d27c9d171217a03d276bcb3d17c646245ed852b0fae155407c873307360d5476b8bbd079223a44a8889f1142241c3b6876b0c4e1a5c426864f0cee1a3c5ef4ed7967a2f8c8c48bdb0a5603e434a836b1dae46445d287330d2a0e6c1d98bb105f205fc1728f931f320dfc34c8897113a14d42858bd69daf3b5c07c521b84da3b3a07ccbe31436285c07c921b177a48fc10b90d717b642948e7c5230a4a48945eb50a587362f8c3ec821507c2229c47d8cc5239e01ec03c8afb048a45c42e1923c998b2f8c3ec821507360f8445388fb0ada085c50d8a1724820d745d283d5214a054403b807b00f205c457d8139039206e42498027198a2f1c06d8206a487031c5e352418a9a3baa91fcbe324362ef43ec80f907362cf4106886303de088c5ed852b043e0f8457d88a711f622748b8856d17be124c5e391af8cc642cc8d790cea37b22d4417486b90d620ea431cb3d041a2f8c3ec839b237a0f8486b88a717b623ec43182ad239e01ec03c8afb048a45c491ec5bf0d1a2f7a8e7d1cf02e548ee02492398b7e))) (q (q (ReplayFast.packedGroup 6 0x49f647288f4a4670f848dcc1b521b3211445350a9818e03ca4a7d2b1081508769198afb043a43622a3c397176108760608bbd129e2f6c2a4821d01623ed45f183a11762151c8dc494f81623ed45de8a1b142e42a45b7894f17620e845f1864d0aa211b2854cbbd0fca383498180b1018a42a45ef92e30fd2191434782b90c9e1ef41408793058a148c93e52e39c1a4c0c8548bdf01623ed45f186471fca1d9499352018fd2191488b50d9967a48cc5de8afb260602c47da83ad073e2f8c5d89243013e43645b7828f1ed246ec0fb8199032a1e5c5eb864f0cca19a43378bdf08b22f1c3f18fd7018e10dc8cc80f324022304414890d124218cc2d38682a1b32bec59e9233177a02c47da83ad17c60e7c5d89243013e1d1498192f3104e23e486c8bdb0fd64bdc5ef864525c543660588fb5073e2ec41d68be30fca15b42918527035a2f5c731864d0332436425f8794a48702c47da8b3d1c1a06bc97e5233a48602c410d917722fa2f6c0608be324664c9e2a68fe0a487490c5ef80b125ff1fdc9035243a4862bea97ec54b1fc14b863de8684a4872cf497e8b6f016245f45ed92ff25fa2dbc058917d17b6490c2958be30c9a4b82921c09f260645c47f088f908ba209c2459242a5ff02c47da87e1167a38340d7917111e623e446388e312124bfc5e38655018e11ec3408435264b189c23352ff891619bc0708435088a1a145eb8bb10e7a247a97ec0b122fa2f6c3f09303018a4bfc04f80f325fa209c31388f922e24bc45f192e18fda4b8297fcfb50fc2383497f81af22e14c8e1778026a6431fdc8b752dd82fe4b7298fc1890316009a96ec3a725b94b460bc818125a14c761129174a63714ac1d68fb8a633209c416531791ca232298ac9190d014c4e10b814123360732988c7b30f761e4a96fc81f1229253e96f81ef031a253c14792df039a045c159804923f94c3e37887cea61b197423d46ad8d5a1f3a985c7f707dd4c2632e82c4a60f03049835265813e4992983c5510c9a074c15e920d0f294b7e0c692dea60b202c4175303816208441098bbd260345f45ed50a9813e4c045de87e1018a02c497f91710a4642a49818be3260a45ec140864d05714c16439914f1052227c07a912700e20d5410b8174a607085c9195301818245dc5f1821b0fc202c491992ff22e148ce05885230a4a48cc0e852ff8cae23cc47c914f121245ec34082810c4e0ae297ec0c50cae480297dc17f073e06d297cc3ad0fb20f8297bc0b122fa2ef43f1820b018a195c7099201073e0eb43138bb117c61d143f592e2a5eb082c97886e5874e1b92979c0c501e54bc629587d70ad94bbe3f69206a5db481c975c28f0f621ed41cb81f70d094ba647c8909104e23cc8a780c50cae4b9e899894104da03d2972d17d17794b8e2a28792a3bb0eb48ee52e18162148c29387930e862f5a96fc28f0d0a1ef41cb52dd8e720e0296dc7d925b30f8496bc76d25ab241c45052d3827e04f2968c51f17ad15263f58548a587151c10e92578ff215da0a2d2570d0102f605e8145039d4af621a847aa4b31fac92c511d8a8a1fac88e52b190b622da941d14f10414a061498624a4ef42ec1a85273819e11f2935c7eb24c54776106852b22d146963a7852082f705ec0d946e58e7205fc1e5852b0fae083c2aa88f311ea223c8a4890707020dfc0d981b50eda1dac89680810c121a6c082862f121a230407f858705120ba4372865b109945a624b927aa27305441a750b38caa49ca709c0c51a2f0f8494580f2974b1d240c882f507311a16147879684f7497c34040f9908e252a058c0b1174a02c434286430fd24af45ed8a1b142e03e4291852717ae1d0c13d864924d503e695e8bdb041e02c407c839b250503e605880f9174b0f1459e40f98d0a02c43f48643222e2dbc86f8bc7019e286c50b868f257a2f6c34685f923de4a0457d87bd0c9e03e41cd820f04f62e945de9289113e453c16382650a964b0a5d2c3c1016109ee29186d10f1902c65d2827b257a2f6c8b48bbd042a2f8c1cd8a1b142e4a2493d88a70a4614944148bd70abe063c9588afb1a2e085c0a081cf013e02f405880f32172030c1034ba584f64af45ed9169177a08545f1839b167a14ac93d42c38a9a130a0c3c1870a1909ee1cd92bd17b645a45de821505864a2444f914f114648bc3428be30772030432391dd0d1a1ecc3da85ed174a2bec2498bc704f6384c291852508d211145eb427b8bda01c4215827b090e123411e84470892038414e82b69c2745a45de82c307364af45ed82152512228c917889f229e1a14060864723ba1ecc34685ed174a2bec709854d1bbd384e0768e13042e07240b9927702dd2e968da80fb01aa01c45b7827b04fe08f414082b685874af45ed916917c62cf41e3852b05850b9e21a8445234a2f5a161c39b257a2f6c5de82152512227c8a788a7108a227441488a3245e1a145d28afb09262f1c323866321be1a343d985ed0bf217d4859827b047a44e404f80e7056e0b0c140828f08562dbc24382c5086a11143d1891f17ad0b0e6f1823d06ea286c50b8dc1056e039c8838281052e0a3c1c188530b462dbc6e880ff0d2a0b0c12482e6a16701c407681b5036e06040938bd721664b3e0f781fd02dd2e961cd92bd17b62ef410a9289113e453c451922f0d0a191c05c868d01f617b403891dd0f66) (ReplayFast.packedGroup 6 0x21ac8cc53c590ca102a9e1c8c105154f0611b83d507ae48429dfd37510da25029c0c8b30d364e029dec70501614eee2ca825aa6ff166c36d4d8187aa0f449bf4d4987a60f546c093991a914ee6047829ca76f020405353b58c46026c14e53b38c12161a9d8c611087d4eae2d4831327554ebe46c88bca75b156c06781e8a7571a6c9cf53a98bfa1c929d3c5b9129f00f44a753a58cf618ba9d1c0870c2211029d0d18d04854e7e38186c6929f253c12142ff87a60f5409186b305fd20b6438882ca73b1a6c082939d106f0ba441b8878a73b0d849cdc13324061b1a9ccc6a905f12ece1cf8bb2a72f1a6c3644b35810202aa599cb3516660e8459f53958e0602c29c9c5cd00a6106a9c8c70701614e3e350810f09514e0e9c18242a71b241442b538b833a0f1a9c4c3d307aa0be417b858d270f0044122537fa6fe0dca9c2c69b0d8d4e0e42b9381920a1b1a9bfc7b90f8e1c929bec04326f71714122537987aa0f5c9bbc06104b14dd632b8680a6e70eac49d537187961ce4426531b83de07dc98d4d178fc6084468b536f847208dc16846ad8d621ab29b6c7390ed944be01391fd225d4dae36886d923594c36067930ca6d3054c0b753678f861a2a972c5250e6e1f5c10792f1075e4b929b2c0950116119a9b1c22107d14d860cc874f0a394d7e3f386d50e514bb63eb92eca6bb1fc4394528d8a861fc4946528ba5160f8a9adc17f0e720dfa9acc3bb23754d5e3eb85250ad94d561df83eea153084c24990a8a6a71b9c0a4833ca6a348c4449534f912224029a6c26f1d9d4d2e2dc840aa44b48943b853499da209c47ff53479ba63ea41398ebca68b24244215125811e08e4892534382ba13aa9a0c73724794cfe36f870e986b06240e6411d824204741034b29895a138a592c3d3031a081a349c217029e1a4a58ecb1d187e2ca42498c34963b2c7424b849518612c76592849116394cf633780e1091948562da840b242a1b0a95cc14925714a2610a9288830f1cf40c352cd831a4712581c3571605286e108917b0fc6453c44f83e28c77152c3a184451436192428c846303ee12cc31d92cd09114c564269314a677195c062883d1086453c413890925cd4ce6063820b09264bc499bd0bd01e54cd60a486e703d2222c19d533381ba094c16a53318276050c0135319a63203ca997c5c10db54cb625a84c4a3a319bc8e8532b859e07f41a953298e6e1db2925d24b03654c9e1888de4919b233447c532386961bcc17e531b81820732982c2db22414c0e16d837ea603045c17b52fd82ba13a297bc15309d14bb62b592e5a44a1daa971c33b111a240a91ec7d724794b468fe82d4889b113425687bb0a39146e20083ff0a35474607082d4829f15340fa814f029a4abc05e91d0a5731b9c19d444d895a146c273844d02b54ac6479856ca55b11340cb851ea55314fc2b9528f888a4a3a94fc81511a14a5e0a486e72409494692880f4a51f1ec43da851f24f707dc8674c038e721cdc60150a581ea42940d9526981f206d2925c845112d490e2d5840aa45314d428f51b5886a027c23351af8a6a4a7a41fc52b107d44be148879697c7054c8df4bdf83ee147a5edc47d08f61734982844097af0be417b811f225d2f3e8c58868978f09241ac8f24977b0ecc9764bb181c2492a5b7c0a7167b207c45b417b916e102a068c12902f502c60588b3d01a22bee32380c108d903465ef8b6f15f64a5c0588219167a0344248857317b52dbe59e80b101a2125c95c8bda967b1534058427f8082017c013421da44a15aa058c0b117b62dbc954827e816302c45f18b6f24d209fa058c21d177a2dbc59e80b126352dbe2a58b3d043a2ef41068be325f2228448388a7108a22743ec83ad0a4614d45eb81810e6e06cc3b5850b0feb049c173c6b7093e131a13fc2e70fea2bec5b78bdf0fd209fc2b88bda96df034424b8bdb0fd615c250dc74325591fd617387f515f5285e322868e8feb03442a28bdb092e2f7c3f4827e85cf2f8c57d8a1b142e2f6c1738bdf0fea15c2173ca1b142e2f6c59e821d177a083497c88a7108a22740688495178e2dbc04f82e70a522f5c22285730ae207ac3d8851e85cf0eb410682e7036a4bec0c092d124522ec25b7c0d1092a2f1c50d8b3d16de14a45eb844508c92dbe0688495178e286c59e821d177a083497c889f229e229c44e87d9075a02c4173848b20be11a45b7862722f64b6439c894294374b8c50bcb3d043a2ef410692f9114e227447d83c901a202c42aa8497092614ac2ba8bdf178e46bc33182e70186121c20e8bcf0f3a2f5c29a931a8f3b22740c0873703d2134c285421d843a02e4058930101a20874058932117be0894248928f178d087610e8afa84ff03440588a1b142e124c5e386630c861a242fa85f90e7e152c3c9421d844208745ef87f701620fba10ec0d1092e45845ed413d82a205c2069c21524f50346058827f043a02d410c91b503ee073450d8a1701a6034407d8041027909fe13f821d0172490a13fc27f17c5151e14a932284ff09fc59e854717b614ac7f0427f84fe07dc0f5879d043909fe59e92e5256209fa972c20f25c714fc5ed52b18172087213fcb3d04fe4bc45ed8547967a02c42a383ad25c9151e0588fb484ff087447988ff229e22a497c8bbd24462dbc10e822501621e748b78fb504fe1ec41d382810a8d)) (q (ReplayFast.packedGroup 6 0x442c6ba4cf3a86a33d41fa85a70462182420388ad0b0e173c2e68d86958b34cca1a8d8d158a33bc01b8cf70b4e102c459890519e633e49068cfa99f31d7c3614cf38d2a3624679920d0d32350a562cd33158a1a546c48da519f133961ba87fe958b363469985a70f7e1edc3e2920d0f1a1c945628da922b63392562c6090462169ca328d7d1b061d7c56291089b530fd430482311b61369630482310b4e36a41fa8d2519ca369434c8db1a37a101a6d4c6090462169c6bc94651afa0fec3af869922113636a1a8d3319f21c0c67a8d7b1b6234961fa943726f133e69068d428bdf182411885a707ea102c45688b10b0e43f42f7862e800f34cc00385ab1afd001e00380371afd001e6998c8d19aa34946508ccb000e339e9068dbe800f22b4a398da907f650d467c823119ce157c2b186990b0e180422c8015115a235c45c8049048a16248b18d8d000e133c6da547380923624a38c58d0489339e2b085630b9e17346735459867e096290bc8b7103e4eda61ecc3d0a4e310266acd3304e609c41338cd5190e05a462b4cd58ac2158c66a91ff085934962058d7e991b51646438c8d1a66130401a8d0f1a4a350c90b827318ad485e25e8d1f0b5a1c0c34c9217063a05a46824c8d991a51be01b8d0ea14b1a64a374c8da14a34eca2c8c8728e232349e68cb6991b12f469985a9191933b62389446991b344c68f8cb101061a64156840b1a1222b445b88b31182207c48280ab054633b48cc83a3191951c6643945b28b151be2608d82a14b321ca2c90a528b713046a150a5a14a181c6895247a8b622ba852cd1328b2321c69985a7097a148c0418d0f0816502485288ad116e22c433d867500e2432440f90fd1a3e43e422093f30156242c28280c701d610c40d9840d248e20f2852c0830b4e102ca0488ad116e22c433d90c9103e43f468f90f908824fcc055890b0a0a031c10590a4a8db22cc47091aa99cf36348ff8ce6a8d7329c8ff8cb8a8d308543f283e3225615d2a33c5610ac6173c2e68c7f253f47fc649447ba53e11ea003c5830afe001aa32c5610ac6173c2e6946399b247fc6b85461a4ce32daa08d1ff0861361e2b0856319c647fc6c3515b8b5616042e785cd2822130c01b85610abe158c200915b081622cc48286c30d8e1d7c3b1946123fe35946c68d4d055a0c4465c546199ce335c66982ad0622329aa08c5610ac633a48ff8d8e9b1315842af941099cb15842b185cf0b9a33948ff8d8882f700dc055881f02f5517e9068cc0a8bb13ec64e545b900217caa2cc09f08c9515e1bb9198a8ab045c17e5453813e11aaa28c33f215935162dc8d44a7df1aa49f7544f966a2cf48b6544d8e16512e499884e88ef236423b54498b061102a23c0590bae10628f5d1eb0e2551160319162a88722b420150e3a1c61102403c80711655106083943fa85e04caa1ec59b09710b861708586a8770dd41e354398b6243baa1bc913116a101aa1ac55f0ac6188e04d862308b150ce08b94318d520bf2a17c83508ef22cc20240cd88f211dc90240c9819203343fe542d8ac2157ca07542b8c9a1e32a14d20d0f19509e09992030d91509610081f300f605d2984c0cf2611508e1079419a83215b2a10d185025d507e46f88aea83b1f8c32a8211092a49c693883e2a8371f8424b91712833494c341534f8e7a4d3c982541780a22042a0ac7e307b949c693888a4a82708543f287370a4a0eac9b992d50ed5504608c84b899471a6c082840b115a22dc45980ff1072328aa07c40122b550362e19266a8171f5c3b852d98fb21cdc96c54098c0e501e2d893e0a80b0e741899120a80708841b8913aa2cf1fbc39642eb820a1a6c189813322ce0baa92ec7f124b950062d4939ea7ff17849f5481b906a206a9fec383067e0bda9b3c7ef26ce1c92003c4a9000e106a885d10b27494fee1918242a7f31d0c28c53f78b2a097a9fac46f21f14fce04180a6a7e3063c29053ef87060bf287cc0830c0e10fa878c32521f206a4495918b21e14fb630491a8a7d70cfc12f53e9867e0bea9f3c83902654d0e8c69106a4671be49a14d598852018c2194d45807a090a685ced70815328e48282eb11fa32361d386c8991332b468582ff191a4e9c6518c89064e3562646d3a70b7200f420588b710b635146468c889a8b0c3c6a24d57841a48ca651c311061e328a64ec10f27cd32362dc803d199e0f541e882430606099c64683730e4232726a2c5b9007a333c1ea83d1081622dc42d82430636099c6a283730e42355a9f3c6a109554f969d68850a7c7002417553df8b7200f420553db8c1218ca49cc3e310f722a449c483b90f620ea9e4c5b1007643ba9c4c7df07c5352631382b4906f041401d883685ff0bfc9c48cac9a3b4f6c489863285ff0b6417f85b90b6e352217fcd0b27a2320c9e486fd05fe4f7c19390f51166241436386991a394f7e9ec8d3ea7934f7c9e48ccea7c3102c87f862ea7bf0f541e88372a7bb072c1e353db916a43d29ecc3d307aa4e629ebc01d05ed4f563048633074e466287cc69921f14f4e206848ca7a30f4c1ea9300a793098c68153c18e0a1b1a9bcc60912a5333e9e093c904e6333c9bc8c54a7934f2469753cf916a100a9e6c5c322bd4b7e05592df21a54f2e45d843ea42308dc90853c1995a4f0466753c9999e0f541eb91c0a78f041c099486b8c22) (q (ReplayFast.packedGroup 6 0x8e411b94928f37056c2744715895e467a388c7150f361c4297dc54b25f5535e25784e2a9ab12bc87654d386c64dcaa68c18f039d533e07182068e1f1afc3ee870ea99b083c567470f8ad223dc47a8933120e1c3c3d091b6a9971cdc0c0876b299303e40d954c78a9a11b210ec21d26d90cee918833a8c7f17e431f534f8dc24dc2752c5571d4918fe31f868ca44b05741a951f38a564bc41d792249e2717c47234ee382d210ca76dc7b50f861c92752c3cd269d39ee8f9856c9c8f39ec7238ee31e3539067528f131c820c4c76d540b920e502a771c313064e3b8a2bac52b075a15d2a62c1f506a549d63f2927511d1530e3f0856e9c8f39ec72354c1883a19c2a5fc15d06a142f6460947c81e342f407854a7823e529aa5ec20d29770eb449d54b991ca2282113c54d255d03f611380fca96f12f427354b5864e4e9a0dbc52b25e2452c0db483f8fae20fa8abd1ff22ae0b3a5e2cbc515f2124c5ec54b395fe0d6c57754b180d2097aa57c53b0f1952b60cc8398a95701b489f4c0d981a124c60f54a990f61c4aa53c38505f9529629a84ad0985528e16d9474a94318d41034ea986263aa28dec6bb2379527e87f916ca93b00c4a1c549b915a22e420d54998c1250e2a4bc54d099552561db82fc8aeb15d489588e8844b089489d52358e7a48d2056c54b0f1902a68f5856e800302b400080a8a9270354167549182360beaa47c009015552360828db898f70cfc63d93eaa9171ef43da8648a91306240925343806a4d0a435c3f910d54e7618f939ca25f4dbc89753358ab24cd2880c59f22014f062d493c0a05b084481650f18b5e43c29a0c52526814efe32b93be829f07b40a74e138422384a41fc3a5107d25661898958a8cb176ca3253cf841e4f3a9bcc21326f1429629390a499f30c4c67c5487806e102a869c5b121a54eb61e793ac817b153405e46498a961922979c21125e545a61099168a2630f3c89854858fee44eaa41c66309194d6e1d3935aa5f3083497c52f1841e4bc22a0c7eb0a81101e1fa840690ef08c443b4917845a245a474c7e511d15206a40948314b60e7c4e4548387420eb44d65481948a29ec1d389b0a8ff16ac496547d81021824144547b8b6a102aa3cc44901b6122297ec6f925f951de2ed85dd0f9d4d5610d9354a8e714e4a3954758dc20cea466c08f01161e5a23ec56d119a11f2a39c4ad031e1472a37c7c30f7a1ad48f7546b83ea07b40e754678c361162a32c6130b76168aa31c067040d4d369a38edf84ea4d3223fc0cf0cba11fa722cedf1cf20c247224edf86420c2c76f502d87b645444a04ea59d4a0c3c19390249d4b3a741888e749cf73a9481683271cf53a96188830f1d4950de906915f0b7e3602a14cccf04ca3152a01c6ad05f94f3e293856a9b7713b46dd53bd873a0e7c59c4b37873a0e7c59b53b385b60cb298ec3c126394e9633385a2a6f3031424b933722e125463f28950a67f031c24a865508f9495e1149256a5f71ed43de878ca53f1f9c392515b8fe6500a885c655283542960c090a4a1df083c0d950d18426124c9ab50a5841e06d26dfc20d25f536ee3ee933e9b731a6c1744db1864e0c4c6594da999e210342164da5899e4e3a6c6c58f0db5361e2f6842c8f4f142c3d3880e9afb0dac0b84d6d8d4e12e26b5c6a927d1351e35486da9a770a7c3cb4d1b8b8a33ee0238244996b32d465983211a8d32d6187830b196933e6082869b21a24eaa67bc5610ac651aa679c5610ac6518a678cd110ac615848ff8cd099af0c8466b4cd5863e4ef264ac34f04bd323625c84c698f7005c17d4c778ac2158c63b4c79807204ca63bcd4d23fe334a562c5610ac631748ff8c52950f157c2b1809108b106be562804726f6300c6528c0318ee34cc2d49467158a06bc3e487b708ba118464a8c9119421a2464b83f90c0e19ec63c85610ac608bc5438c7f08e24a7a63cd3cf105d31de2b0855f0d321a6c64c940f191530f66ac842c980710b42b085631ab216248af4ac5800e31ba423c8b9223103de10980f68b9708c42d393b2835f1efc3db81af190e50a464381af000e172c60182ab108e48345624c0398ee31e43af920d18f52b166df8dbb0eca35ba423c8470ebe1d8c63c82ab1ad9211e63b8db90ec20aac6b545cb835e001c69987c90f6e1a2c2ae855f18de34ec69580c10b96346a2f7d42d1a3d172e33d8c3d16c906be00382af18dd001e6468cd5000e51bc2af85630c2e116403e845b1a66343c92188b7103e32c415680ab1a1206bc6954007990e001c66a8c8d1a66172ca1a8ca90c12169c65b8037081622c487e93a5197d172e69980070b4e3234a1a8ac5097a33e467b8d33191a001c5628cf919e6172c2d38037081622bc40088b3120a50d42608cfb0e061b0c2f7857f0be718a42f945ef8b4e00dc20588b121fa50d49d28cf08b9734cc00385a7006e3234562840b116243f445b881f115a23041fa8cf90a461edc2a987c50abe08c40408609098217bc9f680a721de2cd431785870e4a0f2c1ba8c0302fe0e9c10586750cf2172c0d98847120533e625e85a7286a160c34a8cf9006e102c45688c11afa1a6435084c11ab633ec08b93ed06ea0bf26bec5a7006e102c45890fd274a3662679c4bd19e6368c34c84c11b6d33e625e90a51af133ce25e85a7286a33cc67bccef28ca35e4118860907f6) (ReplayFast.packedGroup 6 0x13a2ae5c6ad05f14e0e2db9382a943528486d46af8de21f3c35784eaab9304149d0c30f2741571e2f0825e91ab235445855c58d4a1a8c3e754f38e8e53ca924c0cf2491570e32e824912811bae37586e90b45570632a84950d014a2e108928aa39f084406387e30caa12548e755bf86de4b22adcc41d237e07f424651678bfa459a945d28b01e91cfe2fb873e9b771f84adc49398fba0d9449c8dba8e7f17ec39f55bd8fce1e32addc41d267944ce2f887db018a44cc4369130ab73084c24b856eab6f1bb42745595875a355a2b8c7f10ae15636ac6959504e209ac75346178c2e1162adad19b039d56ce3f88576831704fc09c83d723fa081c0c592d2ab634dbc01391fd00c20b52ad7c23705ad56b6108925eab570ffc2354d6d899635b426250e784220f820b6c15102d904b6873812cab53084438854a9a9520f8aad3c3c50c9a1e52ad2c7bd0f621a2aad1c5f50bf21cfaad0c54b0f29567e3d887bb0e4956763de87b10d1d564e0a8835284f7088c3f890d6826f1f8c13d83dc826304dc0018130aa9316ec2c986150e4617faa11c7e1284530461fe959297ef2d345fb83a718212d961d08b64aa4f5524a93559b859641daaccc7e10fae309aacbc02d081543c601990f09e3316e478c55578c4e555aa72c6f129c9548e3ed9522a9af1bc4a6b52738cba49caa5fc03128f51c563788714a9571be4a5f52cd8bd652aa1dec3bd25991e762ab879c88f7156c23d444d8a361132acacf3304c63b3aac9c5e30b4556463ee856aab1f43fc2015217806e485c205558d9f523af41338f248e131c1438387092001562e289819aab1348bc451415d82ba43b2ac3c70324d956160b182068bb7176c33855839d8e4e9c7e15065a29e44c27a7c41d25f93bde8378f4f04ce3bda7f9cecb1fe6099c7974f4d9e9a419477a538da71a1b2a832c26720c941de030921a908f211c456504da0ee3d4c1338efc9ddf3d2c7778267209949b62da803b24d9560670a82671c0155feab78fbaaafb3b1c7f182671e5555be75f82671e4d2fc6ab7835d06d22fc22f2c5e504b549563f092550d0155ee6e98fa904da3c92abcc5bf29d955dea3e8f72aaeb3ffcab9cde304e63b42ab8c1052685497e92f9290aadf30841b08be6a4bf497caa853b1810e4ec2ab6c037142949b6936840aa43f016490f4f1b8b6a3c6aab5c26f1b9155a69d38dd6aacf108421755658b6e400a78cc5b10b563c62ab1c5ad0b6616e4848521b8bca44fa89ad1350b6e16e47e74dcba43637846e58dc4a437558c90d8ea6aac709cc1328f329bd337841388dc49b9709cc1338dc89b8f558c6f48dc704ce372aab1d5631df609b4756556384ca09cc7a85561917e10fa6eecddd1e5e0994765555f9bba3fcc1368f2ea8331f84a0c555da17205d2aadc03b142955662d88408aaaf16c48ae47118fbe1c441f155558302149c87755538fc60f8aaa8c7e30d01494e929867e8e0b3e947f987051fed05163f08144a25708543f2856f22564a22aa7c9090cf955363f1867c89bb1b7c26e554b87fa10baaa4d54907420eb45a25549980a0e7c5b155478172119aa64c123098d302639b81810a52142a5b3d4c90ed903f605c80fc96932d9c1d083ad16912d9e5b3839f181154b62e08d46a983178ca6054e38e2a538aa3acacd163122663e587c90c3a0a74a968093040d22361e586e106b60b6c481888d11320776a3a81dd06fd55160c792ae8e2321ec38855438c8e546aaa0c239046a0acaa9fcb19075e2bba448c2db120222449ad4acd959a2b3c1d38b04aa7b14c492b4b5787460e945ab553b830246e2566c3a1075a2b32a9cc9070ecd52ce1e0864d0a9645fa078c0f10ad902a63ee86df09da02a2581cb0329662c5a581cb0306ca0d7c5754b03960602c223ec7d708f954de1e0917eaa6b54d41d583ad159554d656c83a915f944a63de87b52251323629a8c8ca9d71f0ca7593a4aa6704642615531910e50cc262406f884201ba10ec52b043954be14a809caa5b025ca8f552b8b32167433855298fbe0f7aa93cb5117f20e9c6115235879648d2a92c5e30851546635482fa81af035c2444bfbaa322eec5fd83a316a5548e3ee87df183d548625884e6aa3f187414e551d984e2d4c1d38bfa8f3753843cd4b4b873a0ea41d58b4aaa0b1aa4a82551b847208d415b535398264d4c5f34b9f8dbe2e7a86cc20d075253e486c81b0a37308341d491b929f15466a8c8b3b073e2ebaa8cc3a9073a2d1aa8bc3a907562d92a8ac399078d544e3e587c9011b02340458206aa23047c1c282f6aa1f0b6c95c550d89da0524875550b85fa0d4aa84c4c509961a9c36d55078802130aa82d4dd098d05760ae94dd06a5540e11c823b14ce52b452255018a6a1462a7fd4ef144948d62aa9235279d03e639b8529030203e2875c527030243aaa7ec5350a394cae11c823704764caaa7dc24926a553e610683a907bd53d62ca859b0ce103e60d980f9236d446e3e587bd0f921f0c8f7911b047208eca7a4159869e0d340ac913ea9eb53d41a954f783d60fbaa7ac1f5073153ce25984450a3153c62a681d2a9df08dc11d834ca9db176c2ff524ba6b60e9c0bf924aa9d71074a6b53a58cd64e92a74c7b52311539e2f68432a9cb12bc27354e38b46538620083fd09c5537e36785a2a9bb08ec20086b30b45536e18793a6a9b3))))) (q (q (q (ReplayFast.packedGroup 6 0x449a691c249018a195c4a0928301e9343624b91329993098c1328dd2998f55ac7924cbb8f7a1f243da9477226d32be1b686ef0e5909f62f8827c993f043caed4c858f8641dc1a8461788ca185c2364c6b8b6216ac2da90a098cb16ac78d4c5f8b26162c2ff433988e20ce2627c5970b1e17fa626c5990b2217fa625c2392b5d30e687690b4985f0d941d586bf06592dbe98f81cc91b700cc0d480aa911b0d741248f2490fb00dc2024833846202043fe481b903604ca402c22f243d1e965b7892c8ceb133c9c9437d9b52099c6994339aac24f7a0f0c03d007638e20eec35b05b61b8439c87d30d7e077443e892f127e4ecc195870d0ed200e42d3833911264d6c1bf837d03c2060c304888d0cea04bc402883286731afc39c87d305b60d6c0ee86e1125e1c3443e832b2462099c19c41dd9106223c0ee479f8a56083c97645178ed21e8c33e445791ca236a101c6d729bd076e1eb866d0f9d02f6353919e8017002c29f80bc8327054c8ed40bda566002e101800b0ab615642aa8c2b0a2e02f45ac8457084a108c0c9842b03b51d1e04f959483b7156c2ab8555185a2a1454184990ab230ac3d281db0f3e12b45428a830d6e054c8cf86ed186230bc28e8523098214dc0b78173186608841aa8747181530be0cb933123352f7e0cb8c4c832715642aa855b040630ac2ab8c2d095a115c2128a85150610cc61781970326009c0208bde985f15642aa855b040630ac2ab8c2d095a145c5428a8308ae108c24c94fc88af1554101855b0a2e2a1454185591856155c616842f00f2115a5efc53509892a5e1df930a817b080c2ad85570aaa30b429e80bc889b054c0e8c21702dd02f606082030ab6155c2aa8c2d0ab230ac23680bd152e300205ec5590aaa156c1018c2b1506155c6168627031e2f7c05e81d10436302c226864d1865113600586b70f4a076c3cf83a1096a1da205ec18f037e02f42264bdf842e073a54bc74f28e5145e00585c11a72002c2de85170406002c2e085bd0ab615543468c2e88a349a43b542038406114429a928e8e8f0eb42754203a56a11442ab85550ab2080c61c44eb8ed64b54a9444b5a5aa0f82228c4eb08a212d400544eb88a2107422894d7231211443a385570aaa2a5c2758aa115464e9424681fd088e57342d14a97801616f421644eba31215542ab874715422a8c228800b152e2f7c27584870d4e4e925efc41d08a12a5e54b800a8e8f1144222841d0e8d2a5e2e0846288a32f7c8c485550ab22a5c54c85571872002c62594f3088a118c2e093a524f61142625c5570aaa156461c84450aae15542ac8c39083e1d1a228c4990b46114428f4bdfa31215642aa85570a6a30e225ac4bb0969234e22284628f570dc41f545178cf634c2287c6ed237d12d620e8bde88a70ffc3d542038f6a1eccadc40898bfa1a42005c00b011214c4959400b8016234c044400b9896022400585530ab215542008c4f085e12b454b84b509664e94243848d08a6145c28781ef040609fc2654c4f8802312c044800b0ab2155420e841f152e126425993a50b46114486781f7245131360c980269897156c2aa85591856529404448d38a6a130a22bc4ad29ae2ca427287bb0dea07d40ad85a308ae14823d6c44b2a0102262ad85570ab215543d688d3187230b40448bdf89ca138c0fe87c30919234e3d6853f0985212696b83de8f5b4ad42aa85571542156c616855918721004005808929d612340fe95cd237e1f0c37884870f57111c2d144eb890e12243e181fd09d51d1e24384890f7a2f7a296c0b708c913be0cc91a4893714dc9fc44998e8e1d2c2d1443b8bba1bc42d141e78fd21a3a0f2c323274d044646f89268113156c2ab85590aaa30e420e8c2c80fb0c7c9e0400b9a1a350400585a51a4615642aa87030806507c277400b9a8201f469885bb0b7e312c45b852d10b6002c6328c4f007a577c62f84bd122e3132005c8af11a622b4864855b0aaa34e421d849b093203b40058c6b08ba32ea005c073116e216c48b88ad006222cc4708905116e327c137826510b6002c1888d44801721bc0f387ad058e224c2ac88b90ab6105c42d9115045a432421d85a51dae23041fa87a503c207941bf87ab0222002c0448609050d1eae3d687ab126e21246424c9f9266156445c855b082e00c442d87ad0f5609bc13285d9190b08b42d283f51a8a32142c386290f561e7c2ac8555217d32162c186bb2871312e2d2892d18ca313c477c03d22d914b645988ef1a7214b4694407d9a8234c42d2944311ae578403e85a51896100c45988ef11c215642aa84f10a5a36bc25e8da0989716fc65793df116e216c48b8c8480fb1694663803d1dae4f7c45688b72192216c45c8cc90b76369c6c5807d122e327a03ecc4b0b22163c2ad85570aa6010408c802700fa10f46cb8099012a43da6c5c55b0ab2013403184171b1533266638db327be22cc47085590aaa13c2663ccc91b7a170c6634ed788163b5caf0c5570ab21a642524cc98b7616fc664452d8aae155429655df8aae156434c95df22d914b63af852cabbf3b5c252443b8ab6155c303843aabbb046401340859182021414581830ff9576e35082e8ab4f1544ad355d98fda0faaaebc607088157563f0856c8c5b1d842d7862caba7499c2c492caaba3125c24a8bc2a4eb085493a55cf87aa1bbc3e755cd8dea) (ReplayFast.packedGroup 6 0x27ca515c59f004a26ac5de82fd05c919663f6917713560884a6841ddabe2582c8588bbd12fe57bc0ee80c71526292c8ad865913fe350454741ddabde2ef44bf852303ba1966291859f004a456c17e82e5145628fc52189f314461f4c35f8739074e1dac4a488fb0a6a14fc51990d1146d0b96110836b02a2301c1a741ddabde0b945de801b0b2e0ffc2008331079a07740bc818102fe293c52e8a4b0a42456c39887b10f7a27dc52c9207075e1f4c37091b706b61afc12f8945127e0b44499884d054e1c3432a85ed244e295a172c3fd080215642ad95fd14fd07765de820b2bde482447f915b05ca051c0a4865923d6456c89e83a7221e07744ff8da71415443e55a8da7151d19661fe840109ca2932172c59f0b1e1b6c1e6880f03d220f4445889705ca29744fb83af0366049c8f142e585ca287c563835b29450b964a583cd2bde0afc1f98739074e494c96e935b05b60b944ff80b10fa61b849b6912d120619648875209879a2ef41058815029247ac8ad95ff140629346a08a9ca3d757fc54f513da2b605240a3917d073644f45018a4d03ba2a7289ec3fd08021392858c54b2c1525fe4bf853f132525fe4bf89970fee454a4bfc97f22b6266a4bfc52312fe25bcaf78987092219542f8942292ff57bc4c3855b0a460ffc200913d12f60f348f5899b0fba1b844bf89970caa124485888f3109a1cc49f8898f0e6e15444cf50b18fba15a4276961292ff1fdc8bb90b1241225fc4cf51eb8fe64d5289ec21b23d644f44cd51eb92ee0ff4200923313161b7c27687dd2bde261c1b395e7132e12442f891eb0ad125fe1cd897b12fe07744bb5613abfe262ab08d611156a1f8455e56118fb61f74558560f880258360a084c4ac1757c48ad960b2a0d3bae7758ab8ac17167c2c795610db53c5e249849715153bae2938aac9dc33c5c77083071dd54fe61ff840127f153de3f683b729ee4712b04d6090a5214ac5515609938214944de56058a9a26caa70c54b14f94c5e94e9317123d1bb637694e0ac030ff420086e10dbe289c9198a64abe357c41ff96012c09581eaf58a68ac0357c4323854d0a4657bc53089832be2581c5388493042626cc88b92010fa229f42b688f522925802b03c53f07fe58163238462ac0314ac1ff84012c02119ab01c54b08c5580604f9253148e13bc53489fb075e4292affc3fd080257f60a984e4abe357c4aa5536d874e4db2afdc49b14d157e695d89b2abe329d44c195ef14c2195424a80c700e257c453e95f924d629c2afcc2130fc203d4413882911f224848b886830a4617c453c95f78daa541a24dc3ff0802126aaf8ca752be257ce1fe8c4f085957c603895ef14c257c4af955ef8cde57baaf9c0712be6462453855f5948e1cdc2778a68abe7031c24a821301ea209c47c917121a24bc42918a692bd626caaf8c3ff08021ec43da87f10fce57bc5388a7d14c2084c24980c701ea209c47c917121a2148c28c8a68abdf0ff41ff80e1091d57b63318486abd7063c28d446587fe1192941d0a925064c22855d0ab241104f61b7813cabd342d48e8453d8a7a073a592c21716492ece1d68b3296972ccc5a58bb2abcf08843fb94d186d644ea724c21729a1235646a83231cf9235646a8e49061a38e246ac30b064a3b9224ec8d5093957969da846aabc70dac8f6552f832a54baaf0c20f0a4e39eaaefc3a126d95776295820f2479537e04c8458a97718841c5829ca81714aca5d83ad28162282a67c08d299d108ea6f83ee82bb108c37c815caa3b1534232535f8c9618f42d14c078f6644ea5b2c6ef26bd2d1ea8e8b65168e0eb46034b65873e2d929bfc58b26fd576e22e84c4abb3048c87655b981660adaad7c48b259956561e382bc9e0b1f0c3da872c88ab036c22a46d39e323c142d38f028d9b1b3436985a2a3630efc8d84caf8fe632baa90c1572a41062e10b818b02e12ffe1d78bfeaad712c426344838906119aab0c3c125dd543698b847eaa03563c31854fd8a96132aa79c6ef06a542de2cd90b6a9d70ff421194d50b45537e0f782d4a9af13342544c8d991a132aa4cc2bd011e0ad2a39c03b020a50faa21c7b30f861a429f1c64505690dde1bb93e30515115622a90ce902f00dc04080a7102e207c46088b7051215ec20553fba59a42d45d890fb23fd4f063319524a7371d84a4c535182a64c3e37684e6a5db083c293856c85a71fbc2fe82d2973b0d845ce52d782a252c277ccef90261489637c9224a57b3e641878e6c82db08840b650b7852642da959c3a505b64c149a892b88947014c1fd88b90ffa128c9c94c39987247fa94ac2bf28f9406e12f91c100ca1e5a406c80d10953a3e34c93829ce30c4419183271ce139f673e830f0642406a73ece8f061239f293dc6ef2b7d432e865917aa4d30e7c94a525382fe0e9c0da47ab8fe61eaa928c20f0a4e575493e850a9687465436d4b3396662d2c5ab8b42a453229c46784950caa031c95e80c7092a229c4528829121203cc93295c0a43f158498751bf87824c2a8d2c49524bd03f606a80fc952f086c54b51338d32041c9cd50bf8b6e4fea850c09f1b7d41de2dc94869e370104aee4ed783e207fc0b74dbd8fb206042948d569b67031c928933e8a1b15b493e850c9b5f1f74a864da789264bc26d0c3c12bb1365e1898ed29b17125c92991709a830e940ee4d2986d2)) (q (ReplayFast.packedGroup 6 0x4f7c1ba8383115a230426d45058a7e14d4291839b0b3e00941ff84011306421484385050d6e130474a879f061e0c6c8108569206d1e7e4d38a1f140e282c281879e8a0b100484383ff210a1bf4aa5908f098e1a640b490370e560c744d38a0714164e0c03d85fd0a0a00d44bb92851425260eaa5859f004a0ffc20093df274e22b44608983098e05a44eb82fd05f60dd41c1927b09b647ec1b180d493af006c2cb91f904be26cc131831d1eb126ce80683112089260eaa585970982260c4d98303061e3a0c390836f1d4247341338e4e9367552c2cb8e7906364034390836f205247341338f3c9307167c01283ff05fa0bec1ba838306de136c18d8e9b2332395a26dd03f23323de226ccecb0b3e006c2c7859709b2412c9ef88ad116e22c446b885b21fa351426d876713061b6c13d89b309823a2c187831b202a40bc9f587211ded26ce200906907fe4174012906d28ba301c80a90f30a31260e1ff905d20961d4c869864d20e11d9e200854d2c19136e839904b1a8a552c18e8917205e05a474544d99d96074c26c84db0a960c8c18a954b0ece13040b490448ecf0c8418a801b0b1e165c72291e31d06351c9f587211c9e099c75044db8a96269c1fe83ff0802287c1d383ad13ee035401084ef139e281c1e7857922c2282c3b393a720fe136c84347678fae43aa2bcc0c5019e15464bb846513fd136e1fe8401028e136c2728a0289b3074c76583ff080213644d3852d143e0e9c1d689f7004213bc92b8c07274e422a296c3ff256d13660e98ecb06420c2418a954b0802090426c852d0aa213122b4c36f05f51546aa5859f004a0ffc200816902ca40dc80692a908060bf445884ef21fa301cb0490d30c9a410a296d54b07fe40fc0b48e9a83a71534060814103a5136682081691d3d0fae3f983ea893723048cc421b898e1e2426241dda21a102a0ebc5b10c5e43fc49640b78f761e3a010c21b14e207740eb8a7d07fe119453084d9004226cc107852c8043126c0108551016e185a26cc1d714fa00840ee8465093629a410d8a710a46149c26c86168a5b292cb01448f80f6552a232c3fd07fe035a10dc1dd03ae496453e41dd83ae29f41ff92b70436027c0ee8a75130603544eb8523091e4de4538421b83ae29f410d8a710a8a1192247c1d70a8a29f210dc21b130615e410980d513ae077453a865703ae29f420095ab0c4e051424784c30daa29e210dc1d729c107760eb8a7d0c86086a0ebc1d70ad227ec53881dd1366148c292960683af075c31389fb14e20ffc2bc89830a5a119a2bcc497092629d407e8a608ad307744d9854d03ae189c4fd8a710fae03544eb95ab013e14b44c180c504264cdc2b6452d83ba136605b89b283af27ec53887d703ba26cc2bc80d513ae0f3c26c852d144e57ac53485251b4e580453c86ed14ca3bac3b3894911f622742b6856903ae415e268850a9dd7289c0ee89b308021adc0a084c89b4f1f5c2aa8401109a24fc3b386b7098514b62968a7513f629c40ee89b307fe03f45308493130602dca8e4a478bfa10b2296c52d144f0774b02452d93f629c40ee89b32bd629a42928a2703ba26cc1ff852c944f03544eb86571306084c24b925493f757e40eec1dd256a29c22bcc3ff08021ce4afa41dd89b2077453c87d32c0203544eb83cf07fe10042aa820f0a56123c2b588f311f621449b895f489b303544eb83fd07fe193c32e848714c1123e27695ff14c9077624780d513ae0f3c13d8a710aaa1f5c107852b0dda29940ee8a6903021cdc2bc879d124227ec530865d10a2134426c90e50a1527ee1fe83ff01ae10b424389830bda17f43278a75092e1a0a2bcc6ed14ca03544eb83cf21d6052451386ef23f656fa247c0d513ae0ff41ff80c5019e260c06b8a6083bb09ec53883fd07fe100427785350a32146c3de81f7091e298452383a70a5606743a983fd07fe27ec1e3883f20ae11c482f40fd87fa0ffcaf640d583ba035407e89fa843302e415940fd83ba0354af78a611b4e03f453882190922493c53a421983ba08642bc80d5136610041ff8da709de29a40c08a7d01fa29c43eb83af041e14a473d92e5024e1adc8f14da79b4e03f607e81dc9b4f077410c857901aa291c53e89b32bde29841ff8a71107e124453a86472a8d03562cf8025177a0bf406a801b0b2e0b9412f949305aa1ed48b782a52445301eb048eeb1395295e2c7859f149f1b6c8f1457983ba4c74afd8219136615e45388527041e086caf78a611497189c3218a750caa124492a4579a4b20772299c53327f1086e1ff96028433077410c80d523650776af8960b03ba086c2a68578936f0ed4855497f9ce239f2387c607100915e64bf8579138a57bc4db8495134e167c198802505f6006c2cb825f06b23e8c4e2858f002609144d3915b138e313c38785f11b964bbc3c48a2b82d2391a387c9cb138a269c2cf858f138e313c36d85f10d7e400232cc53f138115e61988a970036165c12f90db0af225fcaf789b7134e27042498579138207bc985839b290a0d540fe852322b6271c32c870f2ac2272a32cc3fd080213b427289b884370774af8960b12fe148c32c8a2b23620efc10d49f3868e097a10dc21b0b3e00945de83ef05fa27cc3f992c3152e293c525836b1475293e1b58a36949745c447a890706d6290c5118a3f0e720e948db49f385ca) (ReplayFast.packedGroup 6 0x2a6a239c3ad0fca083c0c08e7b0ada049c47a91e3120e1adc4ad41e38fca0f2410781810aae0ff420085690196078c2cb905509a6140c40784732561165e0c284712561078e06583fd0802078c23c850320a915a61d683a9143d078e0f187e50792083c0c0855708e6034a064c18107e60ff455a8a9912ca2ae439b8261079208341d680cb0a86211444e879d036606d428584790066041c7789047019222b483b4543914e4be223ac55703d2212c42888e520ad11ce06583fd080211c4239847520aa07a4268885084c31eac01040cb87fa0ffc2009053099e416a02dc54b158d006eaff859f0b1e032c37e801b23c61e2436d401b8196072400d89b909da196200dc05b004a1304065859f0036165c2a183d901aa15a413082fb0bae05a43768ee5110a3cfa376c59f00b6009417d801b0b2e0f6406a826101961afc44186ed14673c8c442c2651ba1220e2a58a9e8baf167c01282fb07fa100444187071e72401c70d900920163b5402c85d720ee133ca4d48838b3e009417d900f04120d6c5174569804a167c66282e48a870724093839b0a4600841b287df041a0f7c45188a71102211461789cf110613b452587a71559032e02d839b0a460ffc20080cb06aa15a409381c9110a00842a1836f138e288c453884523ee273c52c84ef1551288e47494bd29f22ad456387d124c5150e0e488850042049c1aa839b0a46150c4dc820d1106452445083da91070ffc20091f7139e29342778a948a8700841cd852307fe10042a192b9135608341ed88a7108a47dc4e78a2309de28ca2a1c0210736148c4458883108a227c4748a4b0a86273c4e587d907b9292e1cd85230f06498c29b89c11546273e1068181036522162cf801b0b2e0f641b5837101aa097c8578a3f13da0924791456981960d542cf858f23c61e2436d856923f222141b88543873600843d38a95155a28cc95c8883113e23a4a5e8aa30a8626f2442c05b0196478c35b87890b3e163c36d856923f20d541cd83710042273c5258a9f110a4ae2525c5232826256c4a2894b246222a495c94bd1532289e2a189b8939f148c521941312b628dc4a58543115252f44d548858a4622144418907113e23a44ad853f1571256e39b87d90ed51e9e1ff840109de14e41e34569a3c6167c2c787890db600942b440cb80b60e6c2cf802507fe10042a680cb05f60bf427787a7153a26e45b286ef153e256c09e821f044608844c58a990042477454d89778c8e119a4adca95153e1cdc4dc81810a460ffc09384c10e524d743e88a99041e4c945b347a78b3e009417e838306ea0ff44e784c112b6289c4bb8a4b14c21e9c70f831b1be929861fe83ff1d2e0c6c81c4a4b9eea0c6c729497787fa40cc18d8e9092b70ffc20084cf12b6292c7808e431e1e3ae44bb88aa94970ffc200831b1bee3a4c74c87a71ca9273e2cf802505fa0e0c1ba83ff0802273c52584cf213638c478a8f830f4e4222525c3fd07fe425c71790811e1a1e9c7c049cf87fa0ffc4e78a270b6e0c7481c8e1f1eea40cc04194870c224f0c4564a2787fa3b0a4e7c3ff0802133c4ad831d1e023c3c6ff8eb90b6a521c4bbc8ad21924ec42388f1092b70ffc200903d1dd238847bb90350f4f020c308828b10ca4f7a065c05b07fa1004065895b0dda1304104831d0f4d08261fe8401204e133c81140cb8a96016c2a68a9d019613048fc8a2f07fa100454f915b00420d5c80790071c36402480586c128da521a065c20923c61e2454f86b723f228bc4dc820f0196189c8ad802106ae502a4adc3fd080215e4376831b0f4f4024267900a8ddb0ff42008edd099e3b622bcc3fd080239dc2678e72851b15344dc40cb87fe119a02dc52300b6072406581e0841314fc54c41e1abfe280a065c39b0b3e00941ff84010196269c17e84ef140e08240c08559024e0ff4200954b00f625dc1058579036620f40c2880f09a6078483e420987920f3c06a89ce83c30ff420093a71e1506164718559099e135c3d340cb8802032c0c284cf274e3b720c2c3fd274e3b62065c3fd0802407c267901c80b7478c2cf80250b1e1adc3c484c10db6078417d82fd07060dbc50f840107fe13bc503873706ea1bb4501895b0736148c1f983fd030a133c26984a104124e9c6fe8e3f1e123adc01b80830ffe18449e3876f106205cc93d894911821ff4038824700b6032c146420987fa0ffc7158eff1efa41ec748803502662f3c8cc4185943e10041ff84ef140e1cdc1ba839b0a4606148418f7f1c5a3c048cc83b3118204f401088530412441c96d4185943e1cdc37785230802459c50991a3274e25246ff8e43113a00dc202850b116e06149f341e19f16289c0f094411cb1289e2008f8e93ff07ec3e749fb807a16e4685945c93ef3b2c1318f2e93af1bbc1a649b38e5602c245fc471290e22fc87c4983831a0e4224dc49b0f3f163c00982448ecf0c546a24579818e15e4296c9ff2bde273a282cbb31695136e8ad802089b34a3436d449b8ece1364765849b0a9614b224dc59f0b1e100424d84c30db609ec1ff840109b6301c7f844db89de456c1e3449b8736552c2cf858f080214d429f85050db6131c09381690936269c50f8a0714161f5caaa914b279d126e2cf802507fe136c18e83032056427484782fd27be0dd41c188ad09363e1226dc59f004a0ffc4d9903705fa))) (q (q (ReplayFast.packedGroup 6 0xfcc17d8a2f014a0e741d48a4d077a26e21f9c36f16c9035e54c8a03013e148c54f83ab014a28bc0e080d7137107060e381c102790a36501827b0036027c2918a9d0fbe0d9414685490a6626e4a9d8a94851b2a7400d809f0a462a7c513826187561afc1b287df07fe100410691b909d605e40c087310a422a5206bc3ad01ae552c53f807b2672262a10fc98b092629fa104c1810a6e2a5200dc79f0035078e27b80c9a83e101200dc01b07fe25da00dc3fd0036032421640cd87360eb4130405b87920f3c06a89e4803714fc02d801b05b2148c1fe83ff156213b455e854b0a9a14d48fc8ac1138a2a9c51d87d7041e060439b83cd0292119c217862700f6265c0f180cd1e2d078e39b820f08e648f4010839b0f55078615e82b707660a72065c7e30d05032629f80c903c2279400d82d907fe119c247862701f217b41fe83ff132603142178071019612545428489090e07f43e181e3123219f4aa687d52c22008455c878b0f55078e06280f9229e0b1c1238353226228da065c67f124220a407a820b0195078629f80c90bda57bc06a8a85043e264c8e780712a9503e632a8657150a57bc4f240c98bda016c00d82d90a460ffc24780c9264a362a064c7e109da156429183fd07fe266c8fc854b0a9a14d44bd899f12de263c1e681490dce083c39b81810192261c066c489090e030c327847481931f8424886550191016eaff805a819715344e040c990a223ec97640a581ae29fcaa5807b1316124c1ae927480b7167c2c7805b0736152c0648a9d0a7e02944dc81c9149d0326064827b1531032600d805b0a96456c0108215153e0e6c16c840114061e9c54a80c90d6e0c1c18984c726e6072445389b9108a5552064ca95153e504c8fc8357145d016e441875300b62a742a689b90a7e14d407c8a98814b14d454c80cd1529016e2a689b90036148c3d5802111060b64501805b23f228ba02dc7d9075a0ffc20082db06ae2934a5e84ef114e228454a8845120e1cdc4e783130ed5006eaff805b051a016c00d854d0a96272a00dc05b003614fc052854d1382061427689c6814b03242eb80370196020c291854d138213b429a89c7080a26f43d588ad116e1cdc01090c9103e085405280d325b6124c87c41858f5600841d589a680b714fc02d8185003613b437e83fd0802152c55c81e114ae130450586bf20d6133c82c41e189da0ebc505418580b657fc29f8a990a9614d454f80f9952a03341d78a02819b2a7c10786fd08020334263812701f20782066c59f1b19016e29f95ff0a460ffc200805b019a2a6454a820f09de14dc5268a9f0e724d6c3eb83a72496223c093893f23c61adc3b540cd80b6006c1fe8401030a03342eb81e30412133c6fe8323064238bc2608df4841337fc19183211c6213046fb41e38802078c2678dff274e38b20f1c3fd1c564e9c6fe40cd87fa0ffc20081e30352033410483f3274e420c267907a87e70ff41ff84011e12133c787420987fe100410484cf1e1e3a6419184c1213508261fe83ff1e123a5c19184c1212d03360d4859f004a0ff41ff8401019a133c10484c10af238fc74885b9129e0ea418a82fb05fa00842558e7e8413133c1fe82091dfe420419180351d1d0826041859f004a0ff401b8405115a22dc45990c910b62414220857b0b060fcc1048f0d129e1d9c1d4903b05f60dac01043f3942a0ebc36140cd87fa100426984c1019a426478581e520f9033604181a90342083c2ac840109aa135c1f987d7075e033401b93a7080a3c544568a1521925122066c08308023c046bb9089006a1d5c85f938310a6160c86480cd08850fce20083f31e02422419180350b6e4e3485f43f3810615641f98401006e101445688b321922414220843d0af6160c2c2841108f21b0c3fe8dab1019134e0d4859f004a0ffc20085791d26390c9d383a9062a0bec17e80211d0212ae277836d1551078e1fe84010196020c0648037080a22b445990c911ae2414220843d0af6160c305860d03c64154238906083c7083c2ac8523099e13442558d63020e04340d98e87107a130442690590fae1b0a064c3fd080203220c2c5351545032682484cf208d016eaff801b0a460ff41ff81810192016c55a8a99150a57bc4f283cf0f56008410681e301fa2ac43f183e1030a030c24441e3875a152c55c405b81920604aff801b0a46078c02d8a7f01ae0eb444140d787fa0ffc26980d71315134e8b480fd1535016e00d95ff030203240f1852300b6134c296855113b6165c4c3821f843e45e22cbd16905a62a2a2a8d5ef08ca25cc8b480fd13d114b61d4852c89a7165c26983a90aa1134e29183fd07fe134c06184890cb2261a2ebc3fd0802388c2678e2489a71f941e4820f03020f840c2c55707fa1004453889f03d2061426990548b2f083c29180c50a86152c549856922d203f4560405b841e148c54784652bde266c4f680c500b6150e1e4879d0a85078e10783fd07fe035401081e30f5627b4547846504420f3c2cb80c50bae0fb43da84868baf0d541b59335147d078e3768020819357fc00d85230a9603240f180d50042175c376c7ab1539175e97f85d7091e165c06387ab041e06044f68abd2c222b1c1e7865d0e6e11d426992508cb301ec21745d78922124c2cb93210f562af22cbc7ab1335078e1fe81e3153a2a7c2398491148e) (ReplayFast.packedGroup 6 0x27ca8d452d878a13ba28dc3c1046a08e49f144ef846a08e432682b484c308ec11b82612bc62742130d15b04c113ae626958c84c327ac110826113a627346a089ef09d646fc4f344eb84c2274c4f58d4113de0b6c275823b0ce617c462683c1202d13ae13089d3139a0e8c1d284eb13dd086611a8239043113ae8bb89a089b705a46e344ab863a3b82130c23b047203544d085a10b2227341d991f107220e4c4f781eb0f620ebc1f682610956134c1b886da89a708ec11a8e7d1df912ae4f78261134227341d785a1046a164411b81690f561b6c7a98efd04ca37aa130c9cd0d7e0dc44f541998332098224dc5f10885123e3b887990edd11d6177839888e700ec2da939c88cb004c36a87bb0e7e4a7a221c215092219540e544418b7216ac767443d9e523f2c1338ec0882308bc2e785f30b0d0ff601d83fc88033ffc1ffcf3504ce3b42096c327122e00e409643fda842102a1f9d0a71f7d0ef61889382876b1824a4e433b874e2efa146c20f041a082c5894261847608e43a78398844b08341058980843f198c044c7ef01110826295876c83971f8c93841c78fde4ea20e0c647056906ee6648cc6836f43249d841858dde0d4207ec7d70ad500862ad802081f3125c34040f7844246fa06bc7dd279d03561da89828027004c24d405b874e47d2012c4390ff9008632e93e4803754e447a4013abfe006c20080d7002603542b889c1098613140e086b7024e282c55c83af00b62ac40128c0715460084422894912b6136a010c1810fde273c0d9802104160dc41128992804b004c00d80d50ae2070455c80d71382282c1d78401098a049c26186b70b3e00941ff84ef14a60bf48fc8a3705b64d6c449888106b24eca02dc013003603542b881c11572282c02d80d7138203f42ac859f004a0ffc20080f90faa03dc277851914a60bf439891f9146e1b9c44840f78026006c06a857103822ae43ea80f901ae270450583af0802130c35b805b01fa15646038aa303021cdc8d18949127e227482b884c81ab004c06a80f71415035607e80d50dbe004c06b801b0802130c26280f70d6e27040c280210b3e163c36d87ed04420ff42178169227506161b383fd0fbe08341d49529114624cc6c3870c81ab004c07b8ab4802703f406b801b0b3e163c20084ed0026271c26184c5024e02c436d93f9155206ecaaa9149114203541b18a2281ab21049188021044203544f6859f004a47ec0668a3f02a20dac1a59495238503361ac94fa8027035c00d859f004a163c00983ff0802033426184c50382091435b8127134e272c0c281b701aa00844d191fb06e249ec4d582fb06b209247a48f391e8a3d1c7a189fb1d5506de1ff8401042a534c1b188a3282622044de832d09de0b644d791f905b626aa0c2c39b030903360db839b019a1eac01083a90382287a0dbc1b70036100426186b7098a049c0e38527030243bc8a488f50382083c1fe81cb148e2b020e5d5d522e212444cf84651525071e293820f0fae532a0e0c01b2bed06de0e081b70fca136a0e0c01b2a0d06de36a86b701fa006c1ff8401098a049c0db84ef0a3614640e0943302f21cc429591f9143e297452182db02921b9c1bf83590676224a0dbc20f00360ffc5568a07038e06dc93291f2838f0ff4216842f0bfa01ec5538497131d070609386b707fe1004277851b0a3250cc0bc873123f243bc41e8845111e25243b58a1f14ba4c0c52140fd81ae006c1ff84011372130c26286b7024e280c07b8a99041e03f436a8a9f0a561f5c1d794cb152a13bc5269433249647e416d8a2e81fb035c4dc80f71532083c200801b098a280c09384c30b3e163c54e86db0fba4fe454a81810a4e03f473d81bb8752558401040fd87fa10bcaf9807b01fa087a07bc4010036130c2cf858f044656cc2a086da81df19548d240d78036583a052c3632825006e29f95ff014a006c06b80f7156257cc04f83fd07fe123c4c981bb1382082c8ad842d085e00842f68071239e2a14af7848913ca47ec061927b01de28dc8328820837703e402d855907fe10040e581bb03821eac51b80210dce1f8c108835d07c6228c44f9231109a4ae439882d927e20e54551873d14a503de06b95ff014a006c27680f7157a284c04f85230a96153429a8ac1138a2a9c3eb915b030200841b191b881ef035c00d809f0a460ff4216842f00e201ec62781c701ee15344b741c78036456c010809f0a46152c29a856922d2267c6de898e81af0ff4523848f2bfe029400d809f01ae071c06a820909da152c2a68ac7138e03f499c8a8e841314fcaff80a50ab2148c02d8ab513ca1b7c06280fd150a152c2a685350cba2ae44e08aa30fa61cdc105879d10a1071e29f95ff014a148c10881c701fa2a142a5854d0a6a031c55c89c10a862a8a0e3d5ff014a148c276854b0a9a14d456389c701fa2aa4547849308e5035e29f95ff014a264c276899a814b152c00d80b9014a00840e38a9901ae03544ef801b013e148c4c5937925fe2a6a06bca9f038e2a6406b89b9014a03544ef80210036027c291848f13164de41d98a9b01fa280c5268a7f092620fa0e3c0a522c2008206bc01b0396029401087ab01ad029600d809f0a46280c1468a990fca029454e836501ae26e413091b904122a7a06bc59f0b1e071c2a78a4e814b0a3454c8a030036148c2cf802501ae)) (q (ReplayFast.packedGroup 6 0x18362ca95048c170d5438445f3846221aa2ebc6f32201167e1ce8b5680df037c03745979762455a0ddc1bb1d4e3af41348dc48b1f16842c887210db515ee9449151058d15a61ed87df06aa275c5594551948a05fc4d844ef8a4e247a06ac4ef01a903e632b87e122f621b407c453194da26042498a5e89b714c429584da8a6326ec29289be89b714a455044d98e621cdc39c950288bf4a24873899086731f6487392f912d9086652082191352252c45492f8843326a45108551033228c20c6c6290b0d035610c818d01aa550419c80c129010ce611a8239046e3c9c75f8f632afe099430880871baa10ac7da8faf06723ec215dc18f0a724aba05ac0b51bf508660c680d5043208d411c9541056a117c7d942198a6252020c6c21909b2290411d8239072206344e480a50492035453d82371e4e0ea450e4219847608e41c8818d01aa086415d89b10756269215dc0a501aa08ec11c8391031a086426c82bb0492066411a83ad075e299c29484db056608dc2b484611e6115a61ba8235046e08e47578f211eb611747ab91991182214c6a28f5489b708e411a8d48857728941d689a88433035405282bb0492086215dc23b04720e440c683930e6213640cc8235144a28c44d4820d0a520aea10cc237046a3ab411d8f3b09b2035410c835906220c3c7a08f531c9a0dcc39084da857736f415d92da843308dc11a8ead274e3d2a06ac21901a9136611d823704720e4c1c887bb2989035606a84d90ad216442cc857a8af316144d442bb8c4e027c15d40d58ad245f406a87ab0b0a31342c885a10db608ec11a858f200a15e40b48ac31e262afa2c7c58f12e915e6052823b046a08dc802816911aa413435f8e710af228f22c7c0a5141e02c468689f08b0b08ec11b95e28af3092475640d5956e15e4504823b04720e941d78a5101aa26fa2bcc2370ad22abc2bc87ab156631342f88f508af71eac2ff4579814a08ec11b82492bc628d22bbc2651ba915a611a8239038106ce04f81b28a9f08ec11b91ec8a6f054cadb44d9846a08dc6e54443933a20fc4ba41378182546a052c0a5046e08e485180a504c2536409b844309b226542498a88888708dc11a957d189a456c09b80a526de1f0c9958239046e0b3c06194d9046a110c4ca8a7314721f941ae914300e24a2a221c1370fc208d411b957d0bda08ec052936f0f7a08e416781f707321f0c99580c30c9e53648a18ec71e561a0c038842b04c6246c97b8443251648c45318a45144a543c4fc4137814a536409b8261046a08dc5418aaf132213648a18ec71e5655f40388267189a456c8e78a6c888704dc052826113222614221898089b304dc052826109b20dfe1bf899089b304dc052826109a7125c24a8a8287bf45a4069837f892226121bdc52b01a50a262d0859109b103be10880ee84c303843378c4a826f02949b7823704720b3c0f787b521ad02d61338e26814b08d411c80a5038204dc4f789cd0a6e02d44d080a50fd2191c1cd826113aa0834a8d90df013e02e44ec897107b6229c41490a924d6278a09bc0b50ea604da0d9c6272a3504de4f789a104c227341e381b30332278205ac0b50a462bec05240b58a82274c052853107360f144f789cd026e25c405a9542826f14dc39c826113aa1f64108854f1142241caef91b70c4e27ac3f7928d13c649d424989d90bfa4722052c0a5026e0a24ad389a0851304dc4e6828924d6278c09380a513ce08ec11a837b12e2125c720437b826e193405c951a851309844ea89cd075208344f387e30a6e0f7c4528909113e223c4518881026e15ac4e9817f0ea615a486c837f06520cb41bd87310f46183c2db80350102134c14489e310d2230440e890d276e4f6c24b95508ad708ec11c83bb23e115a613089d5139a0ea410689e70fc614dc1ef88a7108a47dc16d89d1047608dc2918137014a19340a891e706a5134e13089d5139a0ea410689e70fc614dc1ef88a7108a47dc2918137014a1faca154137814a09844ea89ef026e268410683ad139a153c453889f108a223c0d989e10332274c1e3935b0ad2049c18984d2836709844ea820d0a9e228448388a7113a211445192310a6e0eb411b81810a521cdc2a891b70366142c4f58313093e49ec9a889d1257227722b4c26113aa0eb4106817f0362027caa04137826e273429bc26113aa08dc1b2835713d649ec4e84137818227bc13089d50a82274c1d089e7026e25c495d89e322d2148c292954513c104de29b88a1120e27bc4e6854113a61ce413089d50742279c3f1951b0c4e4aac3b4876d13b21afc291865513d604dc92e849113c514de4f7826113aa15044e983a111d24aec4f1453181825502052c9e70a6e27bc35b826113aa168411d8591046e273436d83ab014a278c3f8928d134208342a7889f1142223c483855113c2066429889d30aee4d6c16d81ed29e627422a8c52912b5029613089d513de27341d586b7042a02944d0854113a61ce42a788a1120e468c291852513c2063c06092ae8a9f09844ea83ab047608dc49d835506ae47b44e84541847608e41dc8982814b09844ea89ef139a47744b8854113a6066405289e08a8302e40ce826106ea0f1caa045378d6e09844ea89e70fc614b44d0820d09de0eec4e989cd24d6278c1b19269114624cc36a89eb0be2126c49c870d13b2277436e8be28a67) (q (ReplayFast.packedGroup 6 0x264402b897c85071aec4068439025604a42e9880480af06644c68527030203541cd83b30ad626044ce89750fca49d4972831f2bc101562a78023004203541cd80a5079e01544b689851322083c0bf84430ab6033c4c0912b2512034c45385230a56149c46781e9133a2634986927309ae1d0c21a85d480ab153c01180d5073602941e7822b018a0b7c2aa821300aa146c323951b013e03cc4108823104e453c463914911f2117c0bf870f25e2429440781b1152225ac0958129261a49cc984805705061a5a22fc0a5136a570c2bc40558a9e0154a1d80d480ab0b7c1098555014a03141ba854f004603541cd83cf0456191422f85511362258452f89f92a36027c0799319250620844118283229e231c8a49249261a06c48528055025604a434b445f814a03541cd87e50a66384a16fc54f0046008406a839b047608dc54189bf041605fc16f8a6d0eda2adc3228a090f0e28d4401856908bd200e11b823b014a082c3c38a351146229c44f8933108a4eb4447814706960d543444787814a031406a839b06ae0f6c45388290a6603ca3b6c02100462a0c2a789bf05760b7e4b3851b156e28244d382de8e1f08ac50e895d25e9110e28d84428bab146425689888a9f04dc0114339846e08ec9128a630a9e13b41b78a76857703541cd80a5046a08dc53687d921ce229c41488f100e2450a09bc647026d008e01089950046270c06a82bb077e29ca15dcaaf0a5a2afc3eb80d5073602940698e130a4a027c15d8aa4804702944ca8021155e2a2406a839b00462afc1148a730fca4a240698e13114e148c04f88cf0c9a4a1c986422987820352011c0d5073614ac0698a730766283c41f8a548043007c05282bf0032038c95d929b2a562a249358abf132a270c105855b014a03142ae83cf0b42008c00f859d141e0ce41e882290ff2175452a873902fe54f4552819b0ea2081c3e781470dba07a401088970fa61e1c55d95cf14710b7e0bf820b0ab6029406280d507360f3c11580f326322084411914f111e231c8a4930924924d6c986925303620a0c02a82df0a5204ac34bc80311864e8a2eac3b301a90ce65078abf132a270c10580a50cba156c4b480d507360f3c1e38a7303321f6419c8aa51c26229c44f88a10e6e14a405080a3108a2274467914f120e21343b5876d01a244b495292732492175434b870e934f027caa144d3814a19742ad89a50416287406a839b079e0f1c4fc837503321f6497c8a05114e227c45087370a524b6444e88cf229e2134483876b0b5e4a9493993090ba61a5c2f9437f89a60dfa4d1c81102dd26860359462933f17ec2fb85a2933712cc26149978a9a264e4ab81ce931f085c8ea81cc9317091c8e585e11b51240606f80268c774a3c31d425d8732081c164825c8a1b0604107850c91cb125c1098f928de3138c97e86f105f51c9e39b841b082e1744238890111ca4a4a2c7c7370a4a213447980fc8a0f1f0c3da872689bb178411b858e88af137422b8506831712dc35481248027004c0c546cd80261b324c3c01326bd260e00992d092f7004c85b497380263c6a101c0130405126600984988877004c21d497180262f7a4b7c01316dd259600995b0849f004c127495780264c7a375c0130dd5253e00992769297004cad1493f802655722a3c0130a8d24ee00993a49273004c88d491f802651ba46ac01328c922fe009936a9127004c897469380261a4a448c01325a5221600993309107004c8924879802646b20a7c013029d18ee009863a84ff004c13f486d8026255a435c01323dd214e00991649097004c85d4811802642e20adc01302b5009e00980268b47004c2d1448f875a52f496a848e8f0f0e94982458f8026438431082028513163c11a82371b9656343c3816905111e1e11a82371b9656340b48e4a8b1f08d411b8ff30b1e1004052823b0f0e0924408803904ce3e54800948d0b6e21e445a840b1f95204611d82351d9e3aec67c8ed28f0f08ec11a82371d4e3ccc7918f3700721c0c1de458f824e100411d82351022391c13385399b2e3aea200c235046e372cac680d5047208643c3816908023acc7688e370c121d4c11a8237279210f2200c235046e56346e5816901aa08643c3823b080216cc2c78f230a72392a2c7c235046e56346e581690476099c1448f950a7300e4ae442899c6e099c73442198b22168436d8235046e163c6e583550d6e02941b7915b02d2212c124821913e229045128289146a504c518853901823922425c23b046a08dc7918ea71e66392c08280390b5a4e82420c0d50ad60f144d6483d80720ef210cca2501aa0e6c1e3837504310ef634d83bc902308ec11a8237101a3ac41878f3e901b08ec11a8237064e3aa23f8c35906c202c2344c237047603540a8927b06a62acc36e87b30f761f0c3ef86890bda1c3435b86bf156e15ac1e2876f0f1a26fc5288aa10a4650148fb47eb8b6220423d3ca3512f2124c51441f983f227fa3d1c23b046e53ca10ec20f043918362c6860c89370da424d40cb8cae032a3cfc5b1117d14161ec85048f3b0e6c46a478b875a36f23b8c7cb19751dbe3a194ae8eaf01c49a645d78b42175a23ac19108e91cfea148cac8e1316e463246ed8fee445a0b6c36b02d9199e3f2959888ab199c22a467d8016346232cc013057e02948fe40f1842603c210ec7d70439) (ReplayFast.packedGroup 6 0x42945468a8103320f1c52487e90e8614ec6df878d0aca1adcad440858042007c94d8647014a084402a80d507362a0c32e836307b640b445188a7113e09244998845111e1a243d34057803e00844da8493253626fa02ac01f0016008450789fd09264a6c50440238a5203541cd878b03664b6200fc975003e035401183b312f9008e011858512f1008e052823b046e092416d8f22803f002c4ca813712da008c4ce89810fb2002c4ca801f0b3a015429186470146066422c898d03021d1c233405592da08944c08023133a002c4ca801f0b3a191c051819908b226344ba87370a520604a2987d901aa0e6c11d8235237211441aa86b70955008e0058995004203541cd801f0b3a1fa493589910c86152c2368463013e11640cc876f12fa1adc36a89751332146c298821506ca23a445383c5108a25b43468dbf0bda1594388400b80420dfc0058985004649ac4ce4023814a195c3ea9161047608e495d9189255225b43d881eb08860e644be400b814a195c005849524d62a443ea802322c2297a011c0d50736439c44f926b1522008c13d8a8c804708ec11b823923124aa43d987b103d607b41a9839914524d3c524402181aa0e6c05280210cae008c06580c5010a015402b4085842603143f0865711a2231c43a882b12324b9a02bc02100ae032c0688023042602943f085550cae42cc99f80cf010a49540a284ff0a0203e2042c0a501ea10dc21c83f9018a08ac079917111ca4de488588f30056014c2d385cd11c618cc884890d0e760214251850a81e713fc2808213014a03143f080f325d2530a079c40d0fc215540528657079e08ec11b82890d06433449089190dba13549d6914f028e03cc16340f58872084c06287e10cae45ec9418873229e23ec414891925da03d49ba86830056169c96f40f9881a029432b83cf047608dc9df8681262a248436e84d5275a051c079c33706a613a451640cf8196008402b8023019e029432b87e108d1034606880d4819f029406a80cf01a32a441e08a5e819f084c062882901e603d43f088fb0ada36ec2aa83cf21664cfc04180cf09ae07a40d1852f11da4324aeb93a301f1033e0628657019e24648a7917b058e4e8c45d9118819f195c9ba86832bae22ec9c940cb80ae03544ce80cb07822602065c057133a261401180a50042195c06a839b07be4a2410a925f114e227c45288cf229e242498693090196169c296896d0a4e4e8c86490c480af008401187e10aaa029432b80d507360f3c068898500ae0f7c8959289042a497c2928759114e227c4c6884d119e1b74939840d09aa2ca44c440579302033c4b6805712ea20fc4be40d18042008c3f080a50cae19cc10980d107861a040a28919229e0a0c0528a5f0672570c51243c38786029410987e125d24bc21e1c0a50cae03143f083c308be11a695082898bda0a2222fc629042623ec41488cf26ae03d4079802b2166020c87143c381aa26d41df8a5e81a3029401086570046031406a839b00ab4a242bd88a7114a20a448488f104da032a011c0a50042195c06a839b01a203141e1802300aa29b2011c3c3014a034406280210046195c06a839b257601544d843c380460f0c06a83bf137d0f0e1e180a50042008c15f86732a564b0c052865701aa27243ea83b3134a54f44d687f90aba0f4406a839b0b4216744dd87510f9e1b7475285788787008c06a845f078644744df445f80460354234845f078a26d2234c0d5078a26fa22fc0a501a2031401080230cae03541cd854913621f8cad68d1721ce189c04f88a7119e42cc21a854508d10346011896d25762642067c3bf01a9008e05280210cae008c0688985132225f4067926b133a1f5422180a512ea16144bc82db26b622544389130888705fc05280cf0ab603541cd823b046e08944c083e1114e227c9d6914f26e2051c16386dd066e0d4c4bc40d181aa03441e08021057649ac53642bb814a031432b80d507360152068c0210576034216fce6d1cb20c4471b42bb8ce60a0e8ad80d3989a0a22068c023033a028e1e380d480ab56b40d98d168047008406a839b0046015410583b30ad62adc53d8a910fc6439c29f922880ab03541dd899c8047008c4ba80230ea6067406a83b309a627f2011c0210faa06641ba80a50cae03541cd83cf076608940118985131a26042ad80cf03021cdc29492d907c24c5c31588a7113e2274467914f109a218c93993090ba60152011c7d5033203541cd80230a4614a45338a812452439a011c37500464ad453640558d3a17ca011c0a5018a1f5432b80d5073608acad68d1721ce18a405080a3114e227c4228829119e453c06888f122f60b1c02891a910d220241fb933f12c5008606a80210046153c02a82df01a629441d9856b05762ada069c0a5018a03541cd82130886034c141851b076627d45248a5b0cba14ac978847d11e623d48a788c722924c34068933924920284051895f014a08ac02c880910d2466498442838426155405280c501aa0e6c1e7896114be291432e81990ad6299c53d84d30302149c97887d709b20a0c9a040d381aa0e6c05287e501a64a2470985230a56149c453809f119e117c5248a5b261a1914943445f833215ac555444381aa0e6c4d6884103320ecc4e489b109b6034a141c47d25ca23cc28695e10c0e2134360828285bf01542a7802112da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51429181a308c50a6e0cc8d890b362a1c291846d033236242ca87c503f61edc25f8729028a068e32385fe83330f7c0a281fb0a4608043e2855f0ac613142618437241a0a6c6618ce31af608dc2f093df115a22dc864885b0332068c2d184590d52005464a41a3846e113c9d3830304de3554631811700c2010401341999af6330c29184c3098a06646ca81a328664e8c67a83830ece35a214dc523098a130c1ef843703f6483421c82010f8a110c1a79433022e07cc0ba85e1046e1f2410280610082009c89f829b0f2d11a610081f302e9110e29184c509860f7c21b920d087242b49228443198232dc6598c511b4a00c423b4443888609bc63044438886117e1378c5a88874f7c45688d71b4a09bc62c443983f608043e2835119c2329c66c90ad27be334c45688d71b4910de29184c3098a10e42218381086d110e29184c50986098c9068cc28873148c26184c5117222b421c8d7b08064f7c43e85b1198631d41578db4887322e445688bd11b207ec3e28201048e0d44856840d087206cc6a58d53080610142be8003095110e645e88d91b4a10de131945e87f3503c85684c287e3177c21443df83f6341219bc4cf07024ebc9c741458b7a05120fdc1fb0f7e1f343db83371316091c6d485610ac647fc2de872123d210bc965852302d248045a1433783f615842b191ff0a460cdc2654379919a009a163cc67062231620a2c5230b1a0512113d23b1805087e2b0855f0ac6005400b943d08b1086601d8ef883f707ec10f4135807650bc09a41fb8f8a080429181fb098a50b41a982c70e4216f43df8b4329660dca0fdc1fb066e177c1638647226d07ee1bc82c70e4208640fd8ccb196e089c2d88403116243f41148a8726fe1d4c31941fb82d24a8c0fd43c398c6314c6308381899e44620fdc379058e1c8429187bf040207ec3e283810bbe458c1148017286a2a1c2cd937f2a6e4d64a8583728703336c132816918b90dfe6538ccb197232dc6368cc11986101c267884686f30cdc1bbc5230abe158c2ef9163002a185a1a6c03527050ce607687a4858f4764163840d066f05a421741838aba158c5e241478abe15840a3940f03063262163cd11043e0864291842b098650b414182c7196e33cc1328c5a858f087c215821919620aee15d8c5904ca31da15dc311274d0a0e674828319990a262db8311272d0a166b9943519dd0a0e1328c668457086465842298a46118a113c6070c1232f4a1a8ca8844b1b242c1890a843f086466881eb1a65086610c923b0b7e148c2b0855f048a00446b642199806148c2b0855f099635b42e2938683d7099c65841e784da315a0e5c077004d06ce6a984cf1a99068e25f8d9509f6368a0ccccc31af635546d189fb1b29060e6d683271981051e0a38ca518fa0c4464541479b62356c1878ccc828b132c6c484c2826f1a6434d812d9af250b46a541098fd2285a07cc879130503d604b816b2b0903ce34d85af0ec218243648925118203fc1bb40d381b6037c44240578b6a1d7c403916c80471bc40ab84e4803f16f43908d468017007c011800b0b0a27c2005c02322b6035401180a50492002c11b87f11e4a034c1f383f08047007c0798a1d014a015c062800b01aa0e6c11b89f904221f64873889f229e008c1e389f5033a03d4198888d22620dcc10f8a0e81eb223c00f80f3143a029402b823b046e27c49128a010ab203d407c82c126e21b74ac940f9803e03cc50e873901aa0e6c11a82391d660e04131826503063d846e7821902d23dcc0968e5081eb08dc11d89f1244a28042ac914f143a257405280c5079e16842c8822b04723c7c7918941050a0de432d880f028e04243d180b10db63cdc34d8db90d7a20ea011c1990a82281401189a481e7007c005897501ea03cc50740f581aa0f044fc82bb092e49ac50440f38fd249fa02bc01f12e901560bc87310731007e00f800b00aa198c347864700a9007e0798055003e08ec11b87b30fee564c02b40f38016087c02a4089864e39ba02ac01f00aa2654044899901ea313407940f5811208d411b84ea8113015400f80a5047647e4044897880ab015406940f3847608d411b85f11456372a044c249011103467c68fe706223b1a065cdf91c0a0c4470c40a39f9e0c447c5405786e62fac02b4055803e456c044823b23f20294051827b0492015451c40a3814a092451282bb1471022611d8235046e032a02bc23b046a00867d68ebd06223e1a00fc01f0146022406a878900ae029411d82370b3210042f68c4d226e1c5c2b889d7004228d451c897929fe084c32b83630395028e114808980ae03541cd80a50b4208ec2c882370db6100410c85ed13ae008451c89791482195c3ea8683124622a4873915b14490216060822680af16842c8805704f649ac36d4057847608dc00f8401189a1c8438b834d004228e44bc8055892e28d2010c0a5046e2f1a00fc00b0cc6022406a85a10b22461c0f386da801716842c880210016007c02b8085253614c40518054819f37149938dd080ab015c01080a5003e01540058085253614c411d8235046e16143d3824901973c8c75383111e6d028e8ad851b0db502165448a73092645845574057803e002c01080571512124c95a8aae80af04dc00f83d900aa008406a839b00ae191c04284932512229c42283632a361a3404f85ed0bfa) (ReplayFast.packedGroup 6 0x434029855d0ac62f0a086c02502161edc3e281c90e4a071c215810d1ae235d42b3810b00a615742b1807b03e6060cae88af08393042c02981c9085604346b88d750ace01ec0f981e70403014c2b08563178107ce0128d83026e312402981451a5615842a9855f0922124c2388d73286a116c1418cef1afe31c411885af0c1218bc48689131222230445c8587103a24149f685d30826103c00086c902fe1c9c59041c9804a360c02993951a6503de0858071028a031c4724025828a34ac10081f30392042c9be8cb706fa042c6bd816919224df465b8053028a34ac25d8d79020e31e441888d7007208b41428c71050635cc1fd85610ac610ac6b884cf094e2f0407b8024850b051469584bb1af21304648810700660a141fd810b00a608040f9817102664df44188cb711ae08b43fe837d01ef01346bd81451a5612ec6bc810b085635c46d2805901ed0a16041808105090a0e0a2845d1a55042e62b810b0ac2158c21791ff19a2099465842298bbe10ba113c42f0bbe17fa10fc58d0bfd07ae0a28d2b198212f463e41e789da02c20eec36916910726260817083671a642e541478b6a08a2085c2270575014e2af8561043e3404a078053044e042a086c3f507ee35c2085c1e7098d03de6a593ff19b1014e1fc81eb028e079c21c810b00a633346608cb718a216d4018840b115a22dc45988b911ae204c470838107bd014e687820103e605bc09381e703ba0e6c10f8283007a16e420588ad116622e447080f71b5a0cb463384cf0cea46ac43f805309e21f74498841b0ba61c3207bc5b9007a08040f9816f081622b445c81dd05361f2410280f707860cfc98090af070616543cb825a81ef16e401e840b1166238445b881303ba051469581c9024e014c03a827301ee46ac68f40f78d721afc3808d1f1166238445688d7117207741cd8283028a15842678417095212942788493021a49d488595e116be2d7407b8b4e821707ac21c840d07f2051c0f3821f0aa6356c6598c471aa60b1c6a581b30d3200bc02994bf115a22dc45988b911ae204c470841b082e12a42528075235613c42e885d3018e042c086821309261c0423d8503240910e60f58cb118ae099467843f983d6330c1fc8c9b1af6318c017821f1aaa077414d855f0ac64d2c45688c104ca09cc6718d33067e4ffc98090af238200541c1859b057e33d422c88771b2907ae14d8169190e079c0f543f983ce36dc1938cc283d7049c0a384c683cf077414d81451a561e2421c801f1a6636a40f5829b03ba051469587890872007c0f341dd83ba34cc6d483f903d507761fc81dd08d2330a0eec4a308860514695829b07f211f465a801f0f0a11dc2158147095600e41908d671aca35841c085b903b912ae6608cb9199632dc1c085b100760772251c29b08ee0fe423e8cb508be335c653447d8886051469584c108ee10ac14d83f9028e087c63e8c9b192632646458c91007a16e420588ad11720e0422f8c7e88ef110c0a28d2b040207cc260816e88d3110c0a28d2b098235a41908c9a8887110c6a1445f80c24ffa221cd0906460fe465843df988a1a640a2855319ee0f7c02991ab0952105c27880750e02042c08680c70926084c916856c828f0514695849f097612f40a34439843e340221bc33105f10fe61fc83771a86079e9be81e686ef089c1bb43f987f20c9468443f9844e321a14dc2831a09087e10f830f1962087c189829b26fa350a14dc21f0536079e69981e71b510a6e093829b06ef496c15dc20103e605ba14dc30f1961087e643829b0576087a14dc29b05770c440a2945b1a550a6e6018cb08507051469582bb05060a6c2df925b0f9a1f243df82050f6e315c2608c87062e34241fc898b06ed0fe61348cd087db16fc67d42bb85060a6c2df915f05760a0c14d925b07da09a463343ed85060a6c2df8245008e00441aa87c504020aec1238351063e0c1c18c8c91191631a464782f7053e0ab41ba8c810ffe328215dc28305360aec18f8319247616fc3e4820518fe323c2f08377853e09143cb800d227d0aee141829b0b7e1f241028ce9247617846528245062e00346b78d3b227d0a6e1aa82010506300c0f9817085070d5410081f302e20a6c1aa87b703e644ec141839b05760ddc1aa836306ce1f143db8729028201c4093855d0abe158c5aa8c0f183a308410795551086209ca128b17092645ca141c7c506aa1edc0a28d2b05761ca414184bd06ce0d8c100856103e60fb45f58c1706a2091c1ef831d062a35ba1efccc1099e33da1bbc35508d10aee15d8ccd063e31f215dc31b063a329214dc145098234aa141cdb7063a330a115c72f04bd05160a28d33045609c41ef42298626484a10fd23b196107ee92d8cb6828b07ec10085610f8a158c1ef8145053610dc8ff842b06a20fe410f84bf241a0aec14193df115a03fc1378c6118b208a4562428384c633ca114c3330606327a10fc43703460ddc215814507be148c261821f04520a0c15782bb99ee09a46284283886e0a6c0fd87c5040215842b191ff06a20fe4215814507be08f414182bb08bd0fe629185610abe0fe221bc1451a210a6e0a283df0a4615842af8d6d098a040400b942d034635c46498d4d060a06620d1c5610ac60fc20a2c1fb040207cc0a28170833300eca1f4145853606646c485950f8a07ec3db84bf0e52)) (q (ReplayFast.packedGroup 6 0x28e0518ec08dbb377c76682651e611b361e981108d9305dc6eb46c19ec23e8c7928fa108e23e7a356cbeb0d5901ae03581530851044e089811d098d02d605a8e02893b12748b646bd84ca3cd235dc425004d18461328f2a88e318440438471279633b235cc811004e044c0b846afa0f2413c746814720311ab6058836917391a767dd8dd504da3c9a34bcebf1f7609cc6ea45dd8bba1bea345c7e90f1d1a2672e83271f7d1a062d585a71f9919d601d8e368cbb16ccab2465b8a9244e2321c1fd03de05c231ac1fd0c6a0b52314c54906a5185e25884e48c2b1d343a4899e8be7075426345ef83f644da2eac7db0e25174e2da85b92aae3c722e8c5bd040e1b6a2e6c7c30f6a1ca22d0d5d921f51676312843a8b0b1d241cc45818e9e52b22bdc7e90d1515e622490ce8ae32ee435f8c208ad7152c236456980d209622a7c7790a9d159e2a4812c8a37005428d45639dda3b541898e3a8aa303742a8456185920d4a2afc98b04bd008e0ea80228abb18543a485a28a37003428d4553a43e1bd42d1424f857e02941274551910a05ba2a7c7830259152637b86f30b4515163bb812c83b71f9c15f80a50e32076c36645418c3e04b229dc6d90b4514e638c871f025914ce04980e28a63085c0e6452f88ce11b429a86228a5b17a44f9451f84be255c42581108a37005c4b24519822e07ca17ac2f50b45108e3f684228a1b1dec1034503a9d647fa280c16b02c6023227fc16b02c6044207ac09301e913c6a7a88d489d7255c08844dd822e009a26dc75f0eca3efa228c1810e6e1142234c4690a71136618d831f1da5106e24c841a89ab0c6c76344d39022440a255c59b05f10d7e1af80b08953026408844a789321462252c7b30f861a3a251c19b022111f64bd85a288f704147c744799f6e38447fb8ff521e23fa223bc2b707120af2234c3272579113e227802688871f1c3dc8728887f080c02944398132025410041f383e60bea20dc61f08b1106624c851e882f3b2c733830f1f211056019881b27e5104e19083231cd9103e08e802687f306540c8802687ef1ca437482fa82ab055409243df87aa054408843c392fe38f21dbc4ad0f590dfe1c1888680d301a4032811086fb048c35993e8867300c419c437991fa4614a3d43778e8a0edc3c8432d812e044212eced3200209cc6f24007800e0972174c00713410b1e00384dc81eb001c07a42bb800e572a14dc007299d0a160038b248027001c00941db800e076a141c0070d5d09fe00394028463001ca50408d800e0232103c0072b89081600395488403001c87b41fb800e51da0f9c0070d5907ae0038882823b001c08e41e7800e09fa02fc00700bd0726003911e835f001c4a641a3800e1c8a0c1c00710a5051600390e0826f001c86a4113800e044a096c0070f9d0446003820682173b7c6f440f1842e51ac0b840538dd61ca2001c0090006029a012c5950d564b2c1a94007828a34ac085802501e204b4088809f006e001c2158053026e189c0c18c7d197212f43cf916d197a0dfc4569435021a230494a8ca8826f014c085812d0222001c09b8053021604b40888007085600940788037028a34ac22d81831972330c0f58cbd080a133c0418471115a22e486484150afe10fa0c1c10b025a044492d8006826f496c6654053804a014c9d3411198de0444699813704ce36a2088c111021610ac6884111826e009401e934b115a03fc45c81451a560a0c0c184bd0222364c0d18cdd070236520d1c1451a5612f41418d93021600fc02987c9046e0184922810d0662327c6a7811706f1044609b8025007a4d2c45688b901e233b466880f1004a04dc01e934b115a432445c8471022203fc0c1810b0f9208140868797021649141988061046e00fc029808f004e040408b82e91a01060e0968c86826f04b401281370b6216d40c18c7d055e32820c1c183055e339a0c1c1451a5611846654137804a04dc699812d035e100c459890503d6321c02981451a56330c2608ccd0d324e7a09bc10b08560a0c01f812d01e2009402987c9026e49140868331030632e465e8c7d03d6100c23888ad01fe432464f93b1196632a408b808f12c9060e085810d0f9208141508796826f042c2158183026e0ddc65c418386ee329a09bc28306ee03c40128cbd08064434676412d80a6009401d9441025a350c0a28d2b0976347a088c5830b020442096c7f50bde34040a38024822310fc002841881ef19ec88240f19b3603dc07884cf1b3200940a28d2b097612f4a168d9f1aa2051c64b40f781ee34cc678810b04ce0444a22858924ce32fa088cd3319e2099c65c8d330216014c3db87c526fa1c949ca8d8e81ef042c2158d8481e31034216820101e2042c07b810d004a080407881451a56364466f845b050644646ce8c73117222b4203410d80c24b0207bc7c9040a1e5ca1a8d1281e310d423c810d021601c402981450aba15840588bcb0fba01ec57980f101ee027c4bb8bcc821b103408580530aba15845e5807b15e603dc5238bcc804b35ec0128d83026e042c029810d00ee04b46b881a31a6616a438186c7022213da096c183021604340128d83026e014c09684f711be249c36385a50b6e5182096c0251b06042c02981451a561c1c3818d5d1a6605a42638c911aea127c238812d1ae6041422d82831afe31c49a181fa8307) (ReplayFast.packedGroup 6 0x1f0c05e8c109393054c97e95cd04bd271e1f8842e934307bc920499ba062266c4d08fbe938b571c0dd46e58dca1d2a4e1d5691b8927067638dd9137f09bc7d149bd83f6168a4ddc5e1203526e626384cb0a6a503a4dac015002e562c17444f3a16a10c2064c0c909e526c672d8f9d1f5a051c7c349af8b7a17fa4d6c99f0c3a18840a244e5a5fa13924d5d2cd085d26a61c6819a89d352c427446cb84de3b42362c6cb0afa1b122f4d5af23fd139685a94b12b6d138e87690b509c613942f494b0934f0c1c75d49a583aa130a4d0c31d1d7d267608d82fc933740c47cd49999276121a4cad55307c6548c61f43a1975a0e845ee49918c2a0e4a3bdc77b17fa0e9c61443a597f20e94611498da0e241bc33d90629317549c5a38497159925e64bc898b164e1254619498b8922125c58f4989aa5e009a4c2c58923991dee5a48b548acf1dec3b98566930719bca92450983021422229c41f08a507360fa81cc8387122c61e41bd838606f408845138996144c26347ef8fde235416f93a70ce9260601d939a8a3b126428e497f864235124bec589244125ee304867b0c5d25e65958c41092630da4bbce5d1f7e0c4c7c4494d9cc60c947f347a7929a38da08dc11b0f4d1e7e3cf8f9a88e33f5479b8f7308e23f6a492c2b7124a0af24bac3c1057925bea5382fd071a0ae2366c11f02361b3417c44d989b23af472d83271f59144e28984b892db221c261496b9cb63eb41898f868c3f0c8430f405980b225aa251c3d107ca0ecc251496b8b9e09424b4c7c51ec1187e1878f888c37186c30f81a318bd259e18e93a692cb1afc7d6443f8bee10fa4b1c0432472499c2e2872a91a33e7475e8f9f1e4a23449ef47138fda1c4a2a0c61b0a81258629a932c92bf39847ea83251f612236446803b006e37c24aec26b1e55136626c8e37129f0c74736494d864a3b4a498cbc52ba22bc42488af689ab135473148e990f23212234c8e91d9d0f0e23483c2924f3f0c7638fe7296a398a492c28f078d0ef61de8f228d131a2475f4923822e532244cc489090e4cf40f781fd113124463df82fc91fb398c1938fe691f3188430e853891eb0ea424b84912a6a2c32478c2671c960c3c79148ed9d8a4ec475948e99cd20c9c80048df8c162c7246ad13511aa0b7e23482de85074a641414035807a00d22b3c3d50acd2366af4933c88e723647e590011cd211cc7ca4869852621a2441c03d11051bde37b92ca91b309ac7918f291c9611cc79b4035806a00e46f948d58fde4e9c2058ed327023aea468d10d288d087e2ca821e894f12cc25348c38a6a266c4c3434d869a37e4769956d1d810d369d38e0b069a3f3a382cf311ff2099c766460b8c161c147d487031f5922f65ad8ad509262d8245dc93b0919225643c82d4911b382c0198e5e910700dc6fc487fa666224a43ac5f11f5121a612a85a290c74b342f585968f3b39a4767830f1f2907360f681cc87871e741e140f78b4e03da429c1512a1503ce18680f2909303544b744f18d0e13c21bcc03b06f100963598024908f16cc9ed47c5806e513a306c59b0c191e8e02487c48e9b1e8c68146b18d621d323a5c20f14310ede3a583b686ef1fb41bb4843892a42ca420d4d900151c3e123870e8823169c20847a58ab24a5a2a1c5290a850f5e01887a483af18240eb423187ae08c2104c7d7041105760ae92fc907b0f346d7483b842e56d2102c6130409151e11d854690574b3421648279cb63e7475e94b51f59208e87d825529b9206e9b280e28153124c05442f5811e0a949dc8191804e064417a480d842e478426948099f6e3fd47c88ff701e63daa403cec31d8a3a9c76384711d6520169ef803d115a22c445c90fd070250248828f6687033cd47e983811fd9200e72f8ec1061e3e2a3fec7f7241d1fe6049809704011fd67e38e671d9652d47fb47f19fea3f1c7b587ff1c211fbe7e78f8b1d8220f472f445988ce11643e7c53508d915c67c38fad1d7a0c4439143a9875215c41d583ad16710d3e1a794ef10951f3606a88910a611f2615b87bf05391f16a3894548f7f0adc1c182bc8ae32ee41d78b5087532d8c61183a917b914862b88c228833148425e84188f6f53bc4a7447588ea0f1a10dc3bb110e086a3d6c29f2a290bd606a82f5072d1e9e08f8110817302e496247a3999e098c656479f9e4e09ac7dd43a38f3e1e8c5dc83a317f11e8e9de83a917591e7e5a893bd16891e4e8008ed304ce3cda3c8cb63168235045a2478b8fb221223c3cb9316e22e445b58d4116ed1e1636c886a85eb0a5c17a83948ef3062c997433b86762e9a2cfc59f17fd056e0ad84e68edb025c14e4767898a04746b6456d91320ada00dc7d7003615b2277d27d09dd154e2a9812c88d3049c234421d874e08723b2cebf0aef15dc79347598cca17923a6c38705f11d2671b82671c951d1e2fc85a28e8b3afc9d38fae8e4f27dc7d24725a0623e6c26c8e5c8d233b2c9d38fc6880317f43f794430d221c9432f86610802080a391cebd274e3e7238cc36306d202c2389c74302591c463de87928b3b1eec2ce462f8b62563c317470f999e262a28acf4304da379a0cbc595032e145401381912305065e0cb81950ea11c063eb923e8497092c3fe410b82164d1a141c2832b9a168a30bc5ab248e100a0abc1570c2d1bd6ac08df88de33b1c79582631f45))) (q (q (ReplayFast.packedGroup 6 0x1ecc4fb4899821647a40dd4227844e10ca3fdc21329990c5e18b87fa902f3e6c7d6830d1f0d0c5e40b8e6d062e3efa40bc319063e39723fdcf9b1f5a0c9472d47f582360bda1cfd475159a2c2c1cf8ad8890f107c33584868dc313b437047cb864e37123bcc26d1c951d960d48e1881bf122c96680de8e6324ec867472f940241ca384ce4b064e3a9a111c22302dd1b865d58b37176d095e12b88928d47431c70a4619859209622b3c3111f290f0e4f88b1681ab3eec3818fbe806b035403d80d50036496c0b4842b006a55841b8836b22c2087c91589270ace0f0c2a882de878748ac1e14567801616ec49884cb08b6266201ac00b003616ec01a87210ee20dcc62f8567245500d606a801b02d200d41b7925b0c3100d600580d50036058c0b4837310c200d2244c48906e5184e72e8ebf1f120c3c3a245e3870a0f1a2e4c0110a674fa42ca93ea845308a43848f070b523c0a207c00b01ea14cc207455d8016009c07a8a028037006c216438786860e1c096448f81b61232240c3d305ed006e06a807b0016006c2f186130f961ef43da87c30902467c32580bd29ba123a240c0d500361ed40b4800b0bc6184c3e1806313065494966848108de261c306848f04061a9c06a937d02d213141c98461240e2234153843d0882102c2ae88ad0f3a432447888ec8abb12149d38ee71d91123e06a816900363b6ca0686e10fe90e3e1488a028037035403d80d50c9a05a4351836f0eca18f40b4940d0b821adc1b790b504f60dc437e816b0016018c313835504061b3c2e4841f2afa3fcc4988979091e4f64a8c855d05f2272c29c801d08b611842a6838701c61cc41c7801a891f1e7440188f10c2e11042018e371d7622dc01d81051072078c0978565091e1cba3b2d40d0c331bf426584c708c2075430c4579804e036c2bc46a381aa058c0b4800b0c9a01e43b285c126fe4cbc4be8b430d46538c22d8d59219e07dc3bc80da8ecb03540b4864d281a1fd4370876506d6205a3b2c0d502d2002ca0687f50dc245540b18373006b131c01a84ca8dc30b7c33880b10e062532338cfcb1cd240040a38f94840b081458a4619911a23522a8c3b305f114c61f387fa89731b845cf44859c6e4e9c72f443b8986282425c42099da63cdc1328de481f710ec97b40d581f6030421980d506e2082206ac0fb0562035415482af0c9a10cc509872106de118421790b50eca0cec4d2899081f703ec8ad8a12843b2bdc57e8acb043a2bb2151d3b5113108163978b1281f703ec50984330c9a002c50b82a3055a0a9c2a8873f040a17dc349899f078e2e9430a81a30ce210bc2408421090a54bc013888500950a8e50b800b142619341b784330e421bf42fb861924760a8c263888d233607542988991130e0cec34a8a148c3310cc2fb836f0e421bf43b282b30e7e18644cf81d30d2a0d3419d83c30c2a0a3c14a8161110a068c03786709433019c0714a1794260dbc4eb4a1592ee3efc50a8fae942708242194a0f85d20fc2240c4810ce1282e2768bcc832303549da809b03212826a9984ca940f003491c4a0596722b2c24b8b3a94071964167490192023a248338313202527d62f889f49403280419283132029280673c830d1d1527fe5938b011a822c1a4fecb3d28fd27ee05f802692a324c4ac1494d9da64e9c7e745498616187c75d44898a920e4a06fc489090e037c90d494381a2560a480c9011cea0c94812490186160c3474e48f5929a3ed2425cf891cba3ebc0a38fbe902f54b42f9478b8cb21e5a2cfd2cd0861154616781ef03fa03642a845058a0a0c8c6f782651eb91416191827304ce373219dc33b166614142cf472f8922125c586433b8a0a0cec599455da15a075426240ef8a5614a461d8c19185a03bc591455384b2470439745038a0642d21d5c49518150e9632b8850874325e435f8b1c81b7036c480439d89222b421c9d59306e50b5e425835284531c242db85ad21250826114921c82bb05741d283ab073a30120cbd35121da0dca05ac15309ce1ecc05a415d87422ee205ac7bb0f86154a041d0af05f605340b740358c9618f429a815d0a92503c1a9401b86ea122c15f852300e2189c03c89f3016a0b5c16c80c300363bbc01a8ef51de637ec75a8efb102e250c24a8616806b00d40418ef71e9a0a340f180c912f21e2c104894524624ae45f2849117d1006e1d489e511ea084c4a888e50036309a05ac0d507260e440cb855c810700f49ef88b7103e02d459a80ab01063dea1e1c4c703aa0f0a4fcc8bd15a612545ac49f78f761f0c3e385528d9b1b3417d49f596762f841d38bae91eb25e449888f5075e22f24f9d245216a10b24f8cb09073e2b5a4c7c5890b261654a2a865a815f02bc4c749d58c8e27524f7cb190a562b3a385c7dd0e1527b67048fb501da37524ecc54925910cb6a4f8630815f02ec0578811238d07760ee89d88127024c196427f822e09fa4f5c86b0d1d27a67df8fbd0ebe3ee24f3cdd91d8e09cc7f149e5aa6a54fc56749e3801e11624f0c037280d277e01b89dd8c12501a4ecc49317ed27564ea868c8a771b4429d49d582e604ec0a189d513b226ac4edc66510fd27664ea89d7a16a10ba4eac173247606ea4e9c091053218924e8c0bf009513a697e84e88ef72d243bd49cd9f3640c439149cb82360bea141c14102e502f60a985530506) (ReplayFast.packedGroup 6 0x3b8c97f814302d210bc0b3814127a248ec2fa84bd032e14d411893c1090108c600a82e903360e3415a4155804a006c771844f00164bfc0aa84c3032305a4217813b0286059c0b083730bea12942c283930f6a4b34129886d0f16221404b823082ab009400d92ff02d210bc2278ee30bf217d400584bd00970dcc252959d07261ad49668c3904a6168c22a8884804b006c22780250fd2131c005868d0d1e445c2fa85f90cbe03bca6e85ad09110096012855b06e64bf4212840d1e9e477c26384ad2ad6054424f84cb0a4619cc00d835500161a34ace85850bf210ac3e887b50b1e113430081550096119c25884350736103c0c883dd056618bc46280ed1bc50f767068fc313c23f920c8c19107ba229c44e88cf091e11fc56885091635123e564850915c1064658c8acf16222b74586950d254905564e989fa81df04344d540258ab60dcc0a884c70996006c005868d094a56742fa85f90b0a1ed40aa80250322103c03c816b10fe248c090839301de001c9ee82b6881f4b3c8c7829b8d0a0f1a0c8d25b053e165c217402580361294346815107aa131c005861f032201dc03c810d02d600942158353294e248c44387bf091e0a6a0c8c4a502a2103c21741558016006c263855b06e605442c2868d0bf212940c892eb110e0e4c0aa82bd056a21a425b80bf13b5055600d84a50ab6131c005837302a216140c892eb110e0e4c34685f906624a6c339835524720fb492d802905724c4c21782930676140c4f686af08de055405a8901093a414480889591d09055639781548323006c34684a502a20f54263861f056a0644207d2cd0c31064600d868d0bf217d4ace842f00ee01e40b5840f032257b230fc15124720034960861993720d4a2c2c68d0bf217d425283730d1e445c32f886b29ba00944d583928ab7006c00587f707a2131c2658a9712521a3486f865f0cc217e42d184af096612dc97f82210766156c217807700f2058c01395130b0917064a595a48b5b44a449445858962119c22c83e529be4d94088455b936a10a22acc26d2001113e2fe93668097012c22784668aab01e401344b18a5e0ae2220c4411d8216b47e5415b803a12c40ad4023a5fa008a278c3091cb1134e6e187cb1bc90eae6f88e1906263812102c205181a125c1d544878e6e3062240c9f7085111c672e861f1d7d07ce24081f288b73cdc72583131e450d360b494fc8567375c0768e0a84af022c071420184da3cb20cacdc104da380205ac2b3016102562aa85590ab630aa00dc64d016a0e7400d82a70016170403b80790856116c2fb915b130e065400e9479012a173435491f9248a280c2784195804e2e941e3813909a5025600d82ad073a1d3400580b50b76116c2e0807908560a9c15885f70c7a261c24389d90de21c9c34a915b0dfa01dc367834d09b2050444283c7032a161410081d5012a095c238831d0d81121e922810d0cb60bcc3c5445ba56a006c2e080b50c8e48741ce8861001616eca768079055a1bc49158619090e27dc22d8a088c332c744bc893106ce25922e0c00b00360a9c1ce80b50b820ab42dd863d0c321ed421f4619837617dc4dd842f27f6218c1a494dd261d170605a85bb0c8e089a12bcec11d863b2444184cf019102d600d82ad073a56343a68257054e002c31e864b085a27cc96688630ca602d22bacfe31d8e09c47d14443a596263c9bb4257873a006c156810a838701dc4d141598e4248aa00dc64d003503e67638fb50642398a057cfa71f4a15947d1401b82b20e7400d80af0b82002c0a0813b028618f40e186cf040621e412b80f883874d8c2e0932f1a8e1a9432d893d0d5a110a057c01b073a05cc03c807726c605642ba86470b82002c057863d03861b3c101843f10f24bac449833b029a05c40f7851f04aa0be430941c38b824cbc4be922b2a121c5422d81c282b3006c323839d0aea0564367800b130e17dcac685eb085905662e0932f12fa351c915815904b656322bac01b073a4df42e0915f02e5110e19d8f9a873b191c01a401b8c8e006a077c87f01de21a2159caf709da2bca0e3c317016105565658af715de15d457e40ef896e055200dc01b0c9603bca06822681df006c01a899b129a27349c886908037002c077864d003503be32086390dd6071a00dc01b006a03bca06923b02e503be01a84430016006c2fb89870d2a1bf40778077073a0acc38983eb8ff222121cec4610166132c4b984c281df1bf400d85bb0bee18f401a800b130e1a54375935d01de0aa430c845b073903be00d85bb0bee18f401a800b07d61734375935d1186189c1598461017e030450484c313ee53744c880ef12850e7626194dd200a0d3200dc01b0e5503be4bc839d131603bc7dc47138e4a0d3230cc99b12a2037c0dd443f8dd610fc396458f91aa538a28fc84111291376032861889330f44389423b8476137217ac23905e9106611b851e87a7126420c400787a6001a2abc5570b1d16763e1859c88a314a422847a5879a1e922a1c20d0a85194e41194aa8ca31944329858694030ba421749f98cde27de2bc88bd8842123a1cec8bd13f2125c45e839d13f11c263848f3693e30bec17c811f2375272e1868eba82b316543798158934b19644c1c8790f2d23b699982530f861eda057c217015e478405d84d2815f085c05791e1186a072e03c81ca91ab)) (q (ReplayFast.packedGroup 6 0x152601a8e670e060aac2734547806a0a7c7288e5f1cce16942e18e6b0e061b0c28cc6991cca221c1ba87ff0a070aac6f844e78b4a170c73586b70b22320c72e87610d8a1b0c18683170d323964732888703aa048c1be8e4b04da370c0218077004e151c1ebc501057100d635b85ed1c6e171c13880351cb506962df85c31cd225ec735404f810216c419c83f50c1206940cf802b2872501c49683d70faa22b407288c128fa195c341892103d2040c027883287a3041434d942683d74f4428c401980320f42079c0f303d507ce3e181f28273053409c40358c8200d225cc25f0b2a08dc2c4898304b1129e10a80b90ff511fe893899488b308dc281411f823e25ba20bc7d70aad0f4600688bc865f21044d241798736152205ec599131d02a636a95bc812b09b40ca8f1f13be3ca2012c5d30d1a579c97f87fd22b602f40bc83b3152e009405885ed06aa1fdc1e880b90d6e14442e887150c9e1994331929b012a12e41978b3f17ba2bf45e48bd1041602a2197c7d30e1a24bc8a7937116d22e6c57695c317510ba6a25870c8363129497b4179a5fe174c3fb83d1004a1ddc0fd80b900161a3c32f853a817b55842e980bd0fee10ac3fe816302d2496caf3868f0eb2456c97f80b9001619cc2fc886b0c961a9c3548b4302f20a9422e8803082e201c120880482f3174c3fb868f0cbe437c11083d108b2024c15b40bd8ba61fdc347865f21be4bfc2fc80bd0556278c12240bd8ba61fdc34780b9001617e443591892bce1d6432f86612b3a437c88b87fd06aa4bfc11083d1004a1adc05e842f0c3e01ac00a801705d205bc26083b3044210bc035816f024e05e48c7840d0736456c005819b03c2129c04f843522861b246ee86dd0aca1e1c273847f119623244409149065e08fc0f189ff0f22082c0d844e7980230cc5f68d411861009605c80250ff9136e19d874488c31b5c2fd872a82f7469c7828624801300cc20588b7107200240bd43978066236c0d48009801204ba0dbc46f036d0cce1818f98863327a426d855a85ff3e247df83071f35065e27381970f66481a17dc2fb24763b8a17dc2a10556011418c81170f4633ec2c682fb06660bfc1cb87bd10fe217a17fc2ff23250cce18c811705560a843d18cfb0b1a0bec17f92c90f76464c1cb4319808a48e4906872b06650c0640b830106323e62199c2ff05420aac906860b26c602c440b8beb21f647b4431843085ff02cc0058077110903ce07982ab0e7d03ce19982ff0e5232b4150874119fe341c67580f308c234da3a0c7411a7d1ca611e873e86670bfc3a08ccf0f821ee41ea87c70e7e0abca1b878d1a421ca469f8cff1a4e34dc68183330ebe1c1c5fa473f8e7e05a43a64741a41a333c3a08cad04ce34ba3a0c7410e421d323a0c74d07aa42b466782470f8e0f441c9472f8262480c9c246938d26466c042472d9e6a3c7c70087c51e511a4e05c800b00f201dc0608217132d06f610b80b9001601e403b8163037a264a1dccf8b1cbe0c4c7e74285842e0504142814f82e202e4005814e850b0504349816307720a12393c3fd1d811a4e05c800b0d25079e05c800b03ce24fa1fbd0ad07ed0ee61dc931a895308dc08d84a913122672254c23702360d24254802683e71ecc1a181f28e4b4b8449e47138fbe0da4a544711860a51ca37dc37527151bde0b491388dd7281c96046d380f6006a055c08110ce206487e93ed01560e9c9ed46c18f661fdc1c946898d12104c3d346bb8e720e9caee457b8b6219eca8045458a8a15ea0adc79b02b61aea09cc139291102de3d980b68d5f006c15e46ab8e820a72352c3c5260d1a2e3be8775040e26f2343c7df0e19196eace868a83bf3eac70389691f39039e0ef80e7036918de2c6858918f514363f485bd0ee618dc343850d1379194e33d93e08c9b07549b08bd683670fec0d9464b8172009231eca331d7518e64ce82fd003a0172317c2491e5d187e4e384328c33182414545e78f6a1c42211c3c10845174e05c801a80bb017407145ad9f2a37441398eba8b2f38dc73482731b8512be2578fba8b0b0cfc36644db8ec6136c801455b9ff61d847fe44e189c2179c35586fa8a8b1ed43de878e8a131e84386434b86961bdc89c44b39f4625747f144b19cd21de46e144af9ede40047ca80f31ffd12ae304840e89470cfc9dd93e8891f174c8ae44818efe151222ac23700da009a227c67b209d113635489f0884b31ac21290930b5e4242212c5a70b524252207c5af1a390d9636a95a086af0d5c1b28bf287bf282c058435f86be2e8a1eed3491f550e163d98392846320444428170812f0f541ef811b012d02b62d480ac832319743694155867e470204bc097135104663df84ab0f9102b638186c280cf3f348018f9706f239aa025cfcf1eca3e2c0798fcc804b00943f4801b001617040564025804a006c00581550096248c9e880670282059c0a18169078e0e1409b80d30cb2280440d4067804a012c9e8892302aa006c3fb83e502c205a41b582fb2a2207cca7286630d1a283c217404b804a006c005844f00ce1a342fa85f902d20644025842e80cf006c0aa802500161fdc346868f21be17d42fc891f10d6046425784b3028205840b4842f0852005403384a282ab055400d80251dc648ec2fc85f50462130c44394dd05670a5c15a423182aa248c012801b0016) (q (ReplayFast.packedGroup 6 0x16949338228812b006c346407fa2b602c2028c217109100a601283728007372c01491a1012a000c70a82af05560a840238fff0d3a3dbc9bd86090a8a1d84072840f0961000e04a80030ba63ffa001c0f70d3a00a404a8f3300a234b46988dcb234200c42d88407115a22dc45988b110ba20e440f890521fa02ac1cb84b122be48342c685450ec208944858631061a15fc2c186030c0a3e5436190af0fb60cc4128800301da432a001c81f0002000c27180a70342069c439887100fe07a43d786df029503de04a8f330052372c8d082ad1ffe101c45890fd116e207c45688c10b6201441178d2d1a6200c41fa829f1ede45ac3ff860928fa27749ed883306ea1ce4160824d0faa040486685870d3e1a5417e8f94812b00a46e591a104da16aca3f88ad116e22cc45888c1103e241487e80f709624f349068f350a8a041c0ca818d0d3a0a7c0d98f1f0e5a02540018d2522d61ffca3e93db0cf203ac99d805a831b1d8448586310b0617c436141079b9603dc07284b081ef00a46e591a128fe22c487e826d031a151407b8e01055e0aac1508f350d3a3c7c3b083250c1249b42f8862c81ef06342a280291b964684a3f88b7103e22b413682010d3a0ab479a81471e4606cc08380f706fe221c6728f1e840316ac19281a9043106360148dcb234251fc45b881f115a16ac13685c519f606540c68f2d020e06cc34e81a907f906ce01883f5053e3c7c4198073276d06366e580290b8a33ec0ca91a10b5609b400484bb1e6100260d5800881ef08047f540299bc23724135957b00520e746f140299bc2372c0c68de526f6011c0ca8029241a12c46eb85ab080e22b445b88b11182207c87e81b30d3a0a7c6e787c50ffe2774a3e93b727b603dc10581ab0e72468c06290e88367375c2be8406831b372c6f08dd70d6e063425881b30022011c0ca85d31bc6101c2ac88b10b061a5434d869921fa37446ed82fd06ea1ffc6e7837f12161a722accde11b961adc0c684b10366011c0ca8dc91bae0fd42e78407115a22cc45885cb120a43f46e785591b9506ce6e58dd7048a170c6f181b31b820a841558dcf13021a720d9cdcb1b92378412285c31bc6375c1fa85cf080e22b445988b1120a43f40d985cb1b9e156614f869d064a08920d9cdcb048a170c6f18dd7080e22b44598905116243f40d98ddb0b061a6c4858dd10d3a221c14f83750ffe373a0c6cdcb1bc2375c2a293cd1bc603940ca8407115a22cc458890521fa06cc6ed818d0b06254c25e8dde836737842d48dc90b9e372c34c81b31b9e0a7c34e87610d8617c4318418d9b9237846eb803707ea16a42e7822f2abe1c0c43e8617242a063445645459bca156479b450b8c6e091220ac5b1278a21da1d2c6450a8906d629487370302083445388a1108a227448389cf036a4a4c28591b7020e10520d2c1a50ed10e461e783a486030a3c1c881f70e490bfe18082fe8ad3168422a451981721aba0f8cccf03e214641358d028a3307c42f685690a32333c1338cac8ad3333c0f8826d18a9156e1ce82b68a334df46c041f183e2146464441f183e234ba28cc73f247634ba0ffc0b9160507c60ff81f12476496c0b744e3a76e029c03f82c488470c1c9c243799c2e03b47f2419f99f60ae2011c0231371039605c82fa80cf3f34072923b06f2138c033923b24b63b5c3908423033e0f043bf8777072612942f744238e4248e400783ed247616fc11a82b90846156c28c84888ab71c8491d925b1dae16fc91c800f07da0ae421181030d82481a28cc54b26fd108e5a185e726220e4c8bf842329ee1aaa271c55b09c648e40088569200614647de887d0afb22dc41c881f072d15a62ad84e301ca16d4004455b87da385a1bcc4e301ca48e400683ed2476496c2f095c727fe4b04198855b1c3a0de408283fd1c6a15f489b88370cca0c2c714829f259e1e5a2add2390052039427188ab116e20e440f8533a91e04ba271d23b1cd5040e2df82350e4214ca072d23b1cd6496c072810309c6051c6f644e3862604144aa8835116652fc7e6410389c6040a299d22b0ee2317c345410387da040c7de44e387da0e6c46280e505b206ac801819f0f123fea0cfc721053e16fc92d82350db605649bf86a7085e067c0128488833f138c43140e581ca3e5c91d925b1dae48e400883ed0b7e067c8018519a8620eec00f419f8a3204a483c81a91c6904a60f986a9003e5464a18877d0eea04b449c85ee81cb0fb407281038352385a072cfbd1f2e496c6f19239001a0044299829f00520fb42f688c50ab6067c35b8355041603b40728d391f9a34d47b88f3521ea0fd402888ad1066040c094810703d23fb44538921110e0f6c33f83b30c962eea2adcfcd1e6a16d4a0b45578b6a328a2a4c4ed2b21151e3b095868a3314640d681a91c65146671481ab20e908963b085af044901d60258fae800b03b40158813103e01d4002890e8a13563c9ed4503a2b2089a273c3cf105a44c21a2c3450ad10f561ea86f9035d06963cc8508806b397c2d2926f1cce00d438184e7034a396434d80ad0a0600d42e18e6b1cce1c0c72f83f5080e22b445788c110021044725885f057e51f414f8e50834b399c72f8703006a139c2d285c31cd60a7c72881a50a321b1a0d2c0350b8639ac7338e5f0e06139c2a3829f1ca215246f8888d0ffe1f140d2883f03c5) (ReplayFast.packedGroup 6 0x6440988ecf1ffe55c47ca413180661c0c058837102623aec1e8872f05d61d4c37d413184ce0ef2097c04b0f25041e02586f5016e55fc0d4805900ba10f4114821881c7012c001958d020e174c071410783e202e407a816b0016048c443838d00be1552071c0b700961bd4019805900ba3fcc0c8810701c6400449a8fea81c7099c79b80e31e59041e7678ed31d92038e381913280b307c402e80030172012cac680f502d605a423486890e120b7c13385cf045e0dfc1c18ed31d9216a41fd8699054a1bd402c82a7276a0a741ff8ec50c02166c417863910164fd202ec1f1000602e4025958d01ea02dc005805d2afe038c1908ecf0a3200fc15483ff00ee009c21e81011e3200ec07bc04b016e0c8420583fd116206b41d790fd0e0a434c22e8ec481c702dc071803901ed038e0f8800300965634767810700ba03d42e982bd000600fc02580b70172002c03b80270202038a083c0b90b4e006c76840f7817203dc00d956281ef090c42c88b500964f7c21e406386020cea02ec0f7054a018c0f8804b054a0a9cac680f7000602e407a816302d2002c083878909764dfc14e87c908ee13fc092805d00f2036a083c1f100960a9437a82a72b1a03dc00180b901ea02dc0058705020e4dfc0f087c909121694004843c820f0a9415383bb2bc903de0f880030096563447c837102d203dc27f83890eda0b543de81db0d260f1a07bc1f10006012cac680b901ea23e400580f700ba52ec29c866b040503de0f881f70e3e0a9447c837102d605a414782cd040e14e43bb87510a7a0f1a031c05901ee012c37a80b723a2000cac68169054e041c3ce88f107fe3aec2d3810500c61c140d5872680c702dc082804b1d4e000c7f98789097610f44be8ec9080e0cdc35088ad1d86235c03194d70851041e02586f5016e041c38284bb087a1104773847b0811041e05b8033009606ac0988835116610f4220840a81ef07c4001804b2b1a05ac354838305f2267417e836f06d60d0c1668101090202dc02586db078e16940ce83fd0879038e204843c80b3000c03c8058816f000c025958d02d21d2473440598096000cac6807701ee47440b48095124e248c05c82df126245848c4827b0709012e001804301c60afc8e880b700ee03dc08382d105420a3c14f816926fa499c01a81010b1a1624055940d02c6012c0918197085210dc02c410780064df476d8106806b00d47344059911a11e40a58133025e257c0c6840b115a217402c83250ec901667dd80591e4d063670581a91f5d052e4188835117222cc1c0840b1c163f3c7e290f11f5d041e00180b70086038c03b80f70202499c2c6937d015650340b482bf0f6a041c1b58bbd240e0be4155829f0ce2223401a8195026610244188fcd1c1642f47b2410781c61f0c00180b7008601dc07b937d12460e4a05bc00300ee041c07191d101724df405b86650a0e182c58e84b2816f000c9be940d020e038c05c807105a20b54150829f051e0a4406181f70f3e4d8c3e6833b07460e943ca80b717f6148c964929f11ca1ab443a83c2820f038c001804326fa01dc4b1860b016253a4168829f05220c5c11d82fe81c706840718107031a052c216841d1371063608380e3031a0ab41558003008607c40b280b9001601dc23381b308721ae2083c0e30966068408380030172064c0af81650e56182c8af8b1d0b1230f48c485730f6652da0c9c0e3096606840838003008602e412285890e56182c58e8193187906360d080e3031a02e417d81a6831b063400180e303421cac30581c703aa079e17f80b083ab07c40b28043022e503415c838d052a079a0e3c1a101c6069e305872b038d06362e9800301c64d8c3cf81a100ee1cac305818d2b421dea0c6c1f1008602e40058217031a0bec0af889101260ae20d0d37d0005066e2298730831b02e4005880c812b02e404a414b88e626c2083c0030c7e499a071c003281a1a340f8800300ee499c2d2816926fa503402180b90016041c0c68671006a012c155829f01c6223427f81bd07f20f1c3a98195029604147c58f971f3212ac7af41958342066a0a5c4091f9e0f447c5404b82d24df49338671006a1694a0680430172002c0a581a7004e04040ca8fcf1f9a012c7c583250ec20a8444683d081c701dca0680b905564d94071418d83e2000c933858d281a0634a5384ff26ca07520fccf690ffe3f920eac1f124ce1634a5384ff055601dca0680b901c7038c0d9c48308590636001940d031a069e0f880f507ad0636001807726fa010c05c800b1246009a083c00306d601dc933858b0b4a05a49be940d02d6010c05c800b098e07543388107006a069c0a5818d23c226dc013829d0202065402541a786d607540d3418d800605a49be9267006a55848ad816b07de052c3d883950319069e0b4937d24ce00d48ad836b0b4a5034155829f0336068405885f10e062db43178ba28343116c189822f0b9e3e2c7af8f9707ea100c30491bd0955066e7e78f3720063e6470c8f7307ea100c11785cf020a18243ff88ad05c210220c6d37d031a27d40584035806a39b20cac409031b0c941858f9882974df40b4884a820f07c4001937d02d2131cab0915b06d601dc933858d0b16503402180b9001625c41fc89570242144c3b691810336140415c83e7085a1384a6081f881ef07c405c855c8157))))) (q (q (q (ReplayFast.packedGroup 6 0x3f84217914322aa1304068409b9d8e3f0c17d8169274e0b8c17d8ec71f8609447ee8dd927be026c7da83091f1a5144308409b915a235c1fd85ed1fbe0e947c686a11b4a4e3c64e8fd109a213e427e822d28ba3da47eb82390c46026c2108884845b22c487e88ad1f8616e41168d150ba63f9488288470ca21d7419842fb93823e8c17185bd1d8e0104ac18303062a3e347da81170d524fbc197810d0de10b8e17182519d8e3f7c25e8fe10ba63f941288fa305f612fc7f387070ebe1b1449588b511de3f0a17dc31d05f509462e984bd1d8e12fc7f381691bb200bc7f08fe50ebe3f0c9ef88b7116622c442d890521fa445412888471f6a3e341bf8f6885f712fc7f3420186ea221a07ccec7024e03e447e411fa7be3f0a03dc07b1f190276285800280f73e8c02183d71cc6045c03d82fb04d63cac03095d322be4f343d1823b0cb2163408f828f040202721ebcfa30d6e17b43958cd481f33b1c09380f9061e3e341d2c385003d0dee100888486670544a4842f380ee01e41fc42e1894e0a345a842a39da20c447cb41bf809e1f12071c5bd01c61b3c1a78796837306e40df811085231f7c3ec8c4283570b844754191863a0cca0c4d33d054504e640e918b035614ca039c07310650496049878a8067199428d83a5004a004c16980b9001617e42fa803308be062423e40338ba602e4ace86650212445c008801302d617d400e803324b6009428d81690c6a0b4c00586c1024a048400383c70322030415b41258022049409c83f9078d06261798372806719942e980330bf2004c93382b50526445c975851b1126042432586650bea17e405c800b0b46499c01281690c6a007c0c581790312136a019c03f00860af2009c013006626841bd90da8067199405c800b0a36491416a90a3038e190a009d1530f66199499991392592178400980330c864934148829300f2199499980b90016175c3a3403380820f5a009c665266602e4005801322a61ecc89c87e90fee174c4d081730d0a1e8c08b803310fd0dee85a9245085d036606c88850c8501661d6837a80a301640284339810216e419c40698d625444034443d8d124e640bc44398646272a0c1c717034e060a21bc25b000510662798002882b1a6c189955a834b1f5420a8933034a1c344a387a92a9d10563ea891b128a145a201c0b90016163c2ef80fa87ff045c9fe43ef844205446be41fb8a2216f43f481fb13d50f5e08b8892873b088489d87ed22b600941ce83d7245625f48e6800287af0e741eb43eb84be000a1ebc4d90787496c933898500050ef625c8002874b01e4449439d82a208840b843958172002c2bc43918f7e0f1a02ec16500b90e3e18d894e871b023411d4389803a0bbc14e4387888e26621c2c3bb0f1254c21c0c70f227d0d3e15f80a510f1099e33e8266868b19f41c843438cfa139a174c67d05d1013e33e804e866f19f490243318cfa4332180c67d28990bfe33e884e83d319f40f442eb8cfa203a170c67d10290b7633e87ae858f19f448142c18cfa214215dc67d109904b63bf8777025900e601c86751d8100e601e80391cbd05e6238817909e238da154c74325590a9e34a921483230b240c8428985be0cfc26c41838b7a060c2d1427f84424da2133c2dd0e664b8a02fc1590efe017a128c75f0511092e108871283a349e40e841c3801a00540e1413f842e02e400591e11345016605c800b027e057c02c4195840225ca004c5ed001101a603481948113158c95e8311011107c60f88500825307c4094422983e20d12081c1f1020508960f884fe837b07c40de420783e212a2100c1f10871024e0f8809283f707c428641db83e21fd20eac1f1070d071e0f883ea836707c413f411383e2044a08dc1f1023506be0f8861a834f07c42a041a383e21d9a0d0c1f10a9d065e0f885d0832b07c42af419383e214e2034c1f100d106460f8841881eb07c407a418d83e20aea046c1f10119060e0f88206829707c40fd411d83e204720a2c1f1035d04de0f881a2826707c40c1413183e20512097c1f1026d04b60f8812c822307c4088410783e21fa43a181fa81ef07c405c800b222606bc29d40e383e20b2c16340b783e208e44d6408786160c34736405f83e217bc3bb81588097003c025405d83e2024c35c405983e2085c275404b803a0e3a009c151002500ce022959480370044177834e800707c402c80091ede006c7ff804b1d9e558c05b80391e6608bc001958d02d605a405c800b087a0fd420594b5274e22b4800879d06421aa4abf94a700be0adc01f8501004e040409195db1fb2021c125841480371b4c0014009800602e402580711fe602dc02c805d0dea10f4220801b0066102c45890fd1166238445b881f115a2304071808107fe0024a3e9105014e03142f888e509ed01760f8804b0006563402e843d016e00ec220957f0172140401f800b00ee006c01383ff020203dc204405d8096016407182b107fe182402e40e39e3e099c759405d80960ac41ff8441087a02dc01d86532af9016602580e3020e0164152956e80b30174097810700963fcc38180e3016e016421e926d0ec20aa41ff4107809602e4098957f020e006c7ff4131854a038a083c0b700963b3c01c805d025e016488a885710aa241487e822481c7012c37a80e3020e0a9c025958d1fe602dc02e812f00b2) (ReplayFast.packedGroup 6 0xcc96540f98e4216f4012837302a20b4c00785110e2a02e4005937f0c5200441e381992336467414780ee802305a409d8143085e4afc128400f8e4202e400586d103f50036390816d020e00348c88789001d00360b685bd0e42040c1b9815126f60044083812924764df4967800d0172002c2cd80f9003e199469d41078b7a48ec3908b4302da040c1b9810707aa100a083c7210b7a05b491d8b4326fa466c9bd80110172002c6b6810707f649820b6d37d0e42140a081d23b26fa4b3c390827f004a05b411081032af2087c91585dd0932068a169c721003d0836108820d15a90aa60638655228e4a7211bc0ef29160b8c16983c1046e16342c5899f06e60d1c0d082530b7617841c084e905510e06215846d054a02fc3cb887f03de072496742a9899610ec154888485a70e04169858d071e51542df8570871f0e042df882686070c0c1c7438185c60f0416985fb0b1a0e0449182fc87031ab489c87b30f761922171c5bb2b410b4e2dd83bb2b410b1e888824280ab0b6402a429d8c2a469a14bc093056d0a4e050800282a7054c28741eb825a0f1a0eac1d503d50a2e0e78c0909f64b6212ccbe70dce304a0cbc3bb2389051624a917280a301dc03c80508273091c00441098cee1d5416340a191b2019612c80650141014e3f9805281bb237c03d40d9908a227485291b5254902ee05d868501ba036205dc6690b9a19b410140a98ba602a204ec6e90d69018e91e86bb0c1e0a2a00fc5d3004a129403180bb01de192c00f8392801f018c91c86eb07da003c00885d3057217f405c800b094a00941b98393013a0b8c14b8852813b166c178829c80c7192c323809d07da018a04ec0b9001602ec33282d30bea065c019801f0c6a0af4a4c82b505260b8c360809d266622148cd818b017e224a05dc6450172002c1f040638ba6018c05d82bd0f1211b205dc7530ce6019c91d80bb0f1218c448988b5111a10147e48e5f0272382a05dc2b92472003c00687e90172002c2de8721094a5674084920103f605141c0951f0d5253dc24440638e42174c00f851112fa11c49be923b111a11cc91c800d085e018c38a842880c7019c03d867308de437c96386c10dd602ec0318faf13da1272239d239001a4df43908511003e0a7c01494d5085e187c43186c121bd11c62e982b70e42007c23387cf298e188c86f92c70d822494077434b80f201dc05c800b102225cc0b8433786964dda0bfc17f0e720cda1f4c3c324ce08841b582e507de16341f4811719890d0e06283428133026423343fd8a1600342e4419b833622ea1fdc44b0a750cf613a826d0679022604483fb063a0ff2052c2bf014a22fc096446982ea05c403b837a83a712b49a841cfa5f252e495241cd8a6a234a078c0c10a9a03c40e682170282073c0fb81bd107503c60a0854d01e107360a094f0838702e400581c282df0c9472c4087810e25da09fc3bf03a502ee0a0821702de04fc05d81cc838b0ad40e282b688cb506c0f1445f837648ec001435ba6464b221a8c35b06a1116e2248466887300c401e8dc4872b10e485342918cc60e52114c00d11d907d60fa8228803b1f8c148401b803a006a222c5bf23d1006600b8018840f081c366444382d2110a220c5ab0ca510fe1ec847e81cf082c073434b82a20d2a11cc461087d071e11c81c684c309844fc43fd860e0c7c71c40df888a037a1fdce6d1f320c14044406b844201ac0ba43f98a9618ea1f0c7e90cb61a3c368878487af07f40f781250c850d7e3518e1086b747b4379945486af0d5c5f48bbb06b630921abc35706bd0dfe1f0929105210cbe30e8621026d064631e8311041100860108191134e3b4a054c4650a9602a218ac1fd0ac10c0ea2a819085f712e416742e38bea1d1a08fc211023d02669b280990221094685a887f259908d637787b684331b3c49d813083f352ac2b4879a833300cc08641259082050c442813b0249047e3ec84b512b503e62ca858d227e18a2068c30f1b8502de144870881434b342f2848c8093010c02481728137034c321407b80f6028404d8fa309aa560a04dc0a1013601ec73180f92b05028604d925b0141026e050809b1fce4df403d8fc31cc63b1c05b94db1f1902de2ba80a100060cfc4f940a18866026c7f380a101a23e3435483ed24720044a188375023e38347e1809b1fce174c05b81f8823f08d40fd850281a33f0c05083ed1c1a17b403d8e631bb2345408285d31fca16c40cc83fd0616013c7da829f1ed1028603d8e631bb23f0c04d8fe71d8e0994a6d8f2b1f1a26fc35482370b7a1c840fd91e8813701ec731809b1d8e52d47e1409d84b61bb41b9409b80f6398c7ef8fc30136010c92d8fe30e0610547c6809d07ad026e7e185b500f6398c35b8d151bb2539ca5f81471fc622b47c688c101363caca0b9239008e383405088f5053e0ab47b481bf1fc9028603d8e6304323b9c0d480a11fba3ed4443837f055a0dd47b486191fc9026e03d8e63028e3e3491c800d27fe05ca03dc07b0136539c91d8fe280f7026c906809b02d23e8c08f80d11fc63f9c183807a823f3f7c0688fe31fce1c0c1aa89b281a3496c04dc09b13ce05a42ba409b84a23f747638fdf01363f840688fa305c60bec7f386990b6e1c1c363892b116a047a17dc09b09823f82171c31d09823f9a116c06d27fd0346ac181690136)) (q (ReplayFast.packedGroup 6 0x13948d58fed0d66048ca0794dd191a14d42258d1b08d502560148de3011f09d47d5402980ee3f34735802902d6023c00180951da24df41fe9003028e3e5a04acfcd00763fd47ff924311662384a6d8f9722aa0cfc9f58fd30b1252d4801951906fa046c7f684dd23560f4437e8d46811f3f3492d800d1da20176a5a9002805339ac7e68fab005222ac45b885b24b63b4418d8d4480533eac7ff83dd26fa1cac128402591563f3200fcfcd001a019c8018ed103ca52d49d382651f7a39ac15183ff1e69003e0078094802717ac0e48454801f041c0128647003e119c11d87cf0c4611b4339802909820e6400980ef111a4b2400782e2805303ec014800f03a2191c00f846702a211a44ea91ed02ca26e2007d29b0bfa01ec11d800e8053191c00f846704761f3c311867313aa01dc7ce837b1cb600ec171401f8802109c04a807b0bea17e400f814f253608ec01f80f70c8e01dc0148025070e0e6400980ef04ae4b240e082a1011e0bd425a800b05660174080843d022a07743a241c1812a00a41f681c0822b3e747d595591cb500a600f8427012a0e6400980ef259200941c3807700f64a6c11d803f01ee191c33982ab054a02cc08a803905c6003e0ff8bf10926003a00fc095084e07c407b801f004a0b8400582a5070e11d4014442789fe275220dced11d7e1d8476941bd88ba3d9a098c0f116a1024600685bd0ba6130425f8143027606f423680910016009c2179193084e13f420d94670261042637f8108895b378c35e8ed0894f1c0ca5f941f09ed11368ef844c87ef0fdc5dd84ad00f6125c95a8bb887ef4a6c5dc807b095a124c24b83f6894b02a4058444d89ce52921fbcbbb04762ed21adc3fb16a2124c24b8b4d04762d4a192cde5064a370a122c049048907560a8835a837b174c2314051837a01420d9c1d503650f461c2844c833300ec0cc43078ba625d211bc00d1ba508a62de823683eb162c1834015802a08a20f6c1ed03e90d962e9836480cf174c03343998c8e12921c3c6472b3906d61d681b484cf1b8c1334377822e0fda1a5c31307a106f60b481bc83f31be40fc43078b360e1a10cc5bd0431060e38e818285c300340a09496831b0adc0c6811883970a3425381cb05c1079e395860b03cd0bde2a58376859b1c3c001429997c228345088b3b0dca2eba148c0d91291076e08b839883630bdc17c801727ed06360ed82cd03190656506813f177a558418340fb8bf2191c0d889d500ee10ac0b295fd25ee03ec1a58195053213520d8c64702e610ac0d8423b812a0a4411d84ff012a10ac321948289ff041c04a42918476041c0b9423b8286198c00c813b052104560a0823b004e0454a8a41ddaa4e07741cf41cb84220f820d1c5d3078e0dcc07b91e7043e214c11b91e88017002c0e540b98172068a02ec00b00b9083605c820c89fb002c28e415b8016056a27dc0b91431014e0058052853b002c14e40dd8172037205dc00b017502a600580a888d3002c23441f9801607e21c3c00b070d086600582188137002c04d43f980160fe2170c0b905c10dee005837a85e7002c1794195801606520c1c00b0305095e05c825689f3002c474419b8016066a16bc00b05ad08c60058230816b02e405a44f180162242102c0b9040908e600582388887002c22144eb8172281207dc00b01f5087605c821c81b7002c06d43a181720e82229c00b08a513a605c89ee89cf002c29d44e3817227921cfc0b9073d138605c897889b702e449844d5801616721e9c00b07a5106e005841a89a3002c30a40d38016034a25dc00b133d0a3605c828c8407002c10144b980162212099c00b026512d60058810896702e457644b181722bf2256c0b915dd12ae05c8aea895302e4579449d81722bda013c00b004d126605c8b04891b002c2d1448981722b82241c0b91591120605c8ada88ff02e4574447d81722b7223dc0b915c511e605c8ade88e702e4586447181722c5221dc0b915f110a605c8ae6880702e457f43fb81722b3a1f0c0b915a50f5605c8ae4874b02e4587438f81722c4a1c4c0b9162d0e0605c8b1886c302e457a435d81722c42005c0b900150b1e163884686170c2c7ce433b887251ea185cec104de375a183cb3b14222ebc3728be085c73e747b089dd1f5500f601e844085a708242698327229903de2a586470172002c2e080950bea129407b427f9f9a1d847e742519cd6335480141fb8dfa46aa0f7c3fd0005053e10b8141029d003e007836106d22f9202ec04100b9074600980ee83472bf457b852515e9046608c82b7052a4f5a098c131135d044608881b90bc60d4a0cfc3c7067639720ccc30b0aad00064fe800082db0e24488405ba1824d1402d4159867e4dda094c1430475041e006864a820725ac18f83071cb103e6147858080bf067c15a403389b242bc010400f97de0d74607400d8066152c081810701f200342e9805f056a5264231800f0172002c39085bd0c4602fc4b0802700ee089a02fc00f00bd041e08381ef01f202e42de91950016066a083c0f90b7a1c8400791e90172002c02f85ff18be48ac8ba91df07f21314a0784888207003c00685d300be0af207cc169001e1c842de82268067003c0ac40118d0e21ec9c4400f8e42003c1d2801e801f0094390837302a202e400585bd0bea003c288937f0e2a18a400880f903a2) (ReplayFast.packedGroup 6 0x1f405694011c0a381c2e9805b002637e420883fd1c01016e193803a809f17b492d805b05b201cc18b82ab053e01b4446803b0c4e01d41e5804f063e397c6e18df100ce3942027cdd31cb63e747038f61009e077a03ad237063e397c6f887ff1ca101ce263800f00b6174c2df83ed0d66008c2ef848d035e119a033c407116243f445b881f115a23042d78d25242e4fb459a93db01d6492a02dd25b0bda00ec01b83b902060aac14f83f50b6a019c44683ab080e22b445b88b11182207c87e80731b86396472881d704661a6c692921727da2cd49ed916b0ca203ac02d40738626374467e81bf1ebd00ee0408fcf00ea40042d58e6d0076000c04380371f320aac1568305020a38640098fad080e22b446080691bca0a7c0098e19080e22b41fa8f7300e6485a043c075000602048008fcf07fa0c5c7d682ab055a09d470c80131bca101cae988ad053e0afc4609576810301d412e8075000613640b58e6d1f9e00ec03a90011fee490c45988e105be0df48aa808100b901d603a82df011e021c6f2408f8856008a043c00f1fee01d476984d905be44d47e78e6d00e2565c45982d311c21784116863706fa17fc040cfd503f63fba03ac5ed1f9e34f473685bf24b6379467d8e1900ea101c0df88b71ee620e440f829f072e3efa03ac01300ce0ab418b406d8ba6004a02bc7bf00ad01a61fe95d3053e0afca3e8f73028e3d7a02ec28905be1a241b983e700d1011e0158047005e0ac43a98029002601741c2800d00da1e74401857b00f501b6023805d00c70034771405d8056011c2a5802f07760f041e282b10052479c02e82df027605a403180a906e5018e05f80b3096a0dbc1a981a308aa10c202ec54b12d9015e19f81b0808f00bc01583bb05620a94014804700ae017426c81430276515498080bd0b1a075443692fb001e1e5c221889880bb015c01780290041015e014802b054a00bc02b86d90da21dfc3bb82cd0052000c96b810b00ee4b2c8e684f907ae1e5a02bc00f008e015c3bf8777029626ba02bc3bb00ae086c0444057801e011c10f94550041011e36a87e716ca13641bb8020805f00ac01786d501621ddc3bf83c107ee00a41b4872306e6003400183470e1e0294965859e805f53f409d802b0562004c1528753005202cc0058047274e00bc6eb40479da63acc2d793db122622d419d8ec0805f004c32e802f274e0b1c7b2404580520ad2015c0bf24d600a4ab0802b0ba6152c98894990d4a0d940ad800b02762584262940f0242065c3098179074602c437086908057174cad086d9001e0d94113402980520aac15780470a964dec3ca40299a36011401482ab01ca0c5c1f681ee8053346c01582af00260a8407280571cda1d8401440579a36011401582af00260a84155805700ba3dcc7e785b1007627748b688ad1162230486490fd0182117429f807b1fb64ec4248849527aa0f8202ec00f055e0aac1508d1b008a00ac02b80130ec201747b2860908ba14fc485807b1f8224340db84e080bb0abc0098d1b008a00ac3b082ab0542015c20786090c0e06f202bc01300ba160c3048f651ee63db401d805680bb03942648319002601749e48fce80bb004c2d7840f1f9206b43198915113608041d8402b855600ac1f68fba80570aac157801305423d8c30480e51cba3ebc01d802a808b0abc0098d1b05420aac0728cfb07da01d42578037099600d4404845d0076490c45688c1008a3efc06a84151f1101162a38f731f32515c7ed403792ee021c0b78f98805b003c5a39527092e0e7a015c44100f500a672f8e510b621422012c3b51d65007e11e839507e60c247cc40139f9a003c0148fab004a400c00f8ed10002004c6f1802b04c610ac79a810d267a0242015c029003e0f72014c0131bc605a40004025803e3b4400080131bc605a44b38faa803f00040098de3008205a40728fab1c2e3f3401b801f00c2059490689f31fea400c2da870728f622cc48284231f2e045c3d182f12ba61964103401f9e6a004c6f1800102d23eac135925b1ffd004e00f8001241a00940098fff20061c0c7fa402580263ffc047801f000200a400f80131ffe09b479a83fd1f2e3fd434d80131ffe007c7e6947f1166241445b881f115a2304340800101ca385c01586c70d860c347de829f1ee2485c0408b3501da03ac253852b00c5007e00980712ae9004e000801f01ca3b44009826f1f55004e000801f01ca3b440228fcd0062101445b885b00e200348018d450546045c0f98167016612b4217801301dd007e7e6807b1c2e00947d580671da20ce400f8f70804b00943654029a41a400a012d23b000300940008fff00ce3b447358fcd001a0172000c0290bda00946f182731da200040f78f9680033f347358001028e400a000c029000217b46f195751a360de2000c0292ae63f340128e6b00120ff47cb80011c2e346c155900303323ef2000c0291bc61a047e68e6b23ca22dc40f802d01023dc414f800103523ef2016ce6b0052378c01680a6804b3fd40148de31f5600941348f34804b003c0128fd30052378c7d5809504de3b4422286fd1cd600a46f180951f9a1c447cb806d005a032426683f1137218342de84530bd102560148432804b00a46f18fab0d96003c20680291cd6378c7d580951ffe16fc7e680250e2222cc1348f9711c23cd42f084450dfa))) (q (q (ReplayFast.packedGroup 6 0x3c40a580d900e502e60f283f68143029c00783f7073601ec0d68105011a054c94480fb114e23ec42280f102960f1c295874b01ce150c8d7807280ff03c40a5400f811a0ecc1e083bf001e01fc03d81ad011a1bf405081d0816b1eac1fb40ab8fba4f3c1fc8072803747e4377801a81370e6c1b283a9050a057200dc01b05e20384130819b00f217ec219408d81ca006600c807a805f00f46e94019813602ac24b81ad016a122c5b580c50cae0064058802f179602342e980a9039a119c5ee846317a61f5439b854d037e082c0c087a5174202fc033836d195e03bc11a40b5803202c4055808d035a111c3f983710471023607880ab0136125c2e981ad039a2f4c00c80b101522f741fb87e3037e073c0c08435011902ae00c827b0161026e00c80b104f6006405885d3035a127405481cd09620d8404d87f307ee03c40df84e301b2229c944409b835a0064058809b06aa02aa04dc461013608e42cd819a8157006405881ad02a612a405484b10ba607341b08737093a1f841b8836f07ee12ac1e4821507c61b9c453889f01e2227415d81bf09c619dc145402f8a1e07f48e94019a56a06b4050802f0ba606b40e68361093a00640558527017102ae2e980192c0610d42a5802f09521b7c37e80b5035a07341b0849d015619ec06b88f711e624cc471870b030e1adc25995a105ee0e6c8eb83f681af035c05cc6a5037d02ae2e9909e803300bc25486df0dfa02d42e981ad039a0d8424e84b101721cdc06e80ab01c6193c32b801909024cf4245840d086a112422b84a101fa06fc277874a81fb06742a684f1026a3a8a071c5d3035a073405c836101c6153484f40e389621cdc24e81bf043a083c20b8701079e038c27140ab805e174c0d681cd06c212c439b80b909521b7c37e80b5093a1f6c33b80ab0ec203c48eb81bf07ee48d406c84b3068a038e5de848081bb00bc2e981ad039a0d842588737017212a436f86fd016a12743ed80dd01c619dc3b091d701e20fdc0df820f246a105c25983b31abd038e2e9802f0dfa02d484640dda11a02ae3ed867b0cee1c2c180893703b223ec07e402fa56a174c0d681cd256a06b401780a1883a51e4044c157001610ba017c089092e4ad45e987db01e206fc0c0802f011b0f642e9846308ce580c291809f0752355a017cbd30ba610d40e78bdd005e15aa044c0f1256a0fdc24b8bcb17a606b42e981bf04160604033808501422e848e8814906862daa042c3ef224601dc25c40678166116a022d2f911520eb43f183c90a524b64084811e8087011415c4041831e021201ecf9d0082396c02193df116e216c48b93a70076010c02080890ba63e7400193df116e216c72d897f1f36004c9d3830f1f0e3ea403383831ec2182401e807a811301040218f9d0c86396c9d3830f27be22dc42d897f115a22e401a842b00f6022404685bd1f3e3e1c4688f9b1e4a33b435483851a8e11bc7d0851f0bee053c0c1408d9cb6245c01d408980863e74020842b0c8601dc9d3803501de272403489b9011101a62f080e303b9019e1c29399069208041f783c6808700d475e404182ca057c03b8041046211a404685d308cd00d69be8067006a00de03b81c6806b019c14f804300d2496c03b81e7006a03d4013403580ce0a7c034925b24ce174c21280290202223401b803508123ebc7e78f8b04fe0d2a034c60d1246019c005829505f9019e033925b03de019c034860d24b61cac199800323b6574c5d880dc80d3019c92d89230052010c03b84b906f609143d1952f0b1221b4001406780d2019c92d800324b6010c0308337027619643c580ab077901a6033820700c20cdc3218068840f496c00140ab8f861bda034c79705f61f0c89c4067840e00a402185d324ce48e40b48069069a00d40338671292e02ac1ba83e9078d02ae00987f10e063dcc3ff8fce80d3081c0b484cb24ce010c91c80290ba60834009803500ce2234a4b806901561e0c32440ab878e0bcc3d64069808648e49338169041a00d405587bb2b3e0e4c05883b908162194034420d85ca0f0a103c0290ba60ae204cc0b30131081603d844f1f7507de197819883b736848ad81ae82db05b415b41c58ba60adc02385d3056e02cc0e282b5028605a41e381db0276115421741db85a20b3c50187bd03ee076a100c217028205c20ffc09b0335003e0078298832b003c0ca41fb801e083206ec00f01b90796007837e83bf003c1ab401d801e00720eec00f135d075e007850283ab003c2ed41d1801e0f7a0e4c00f040907060078226837f003c27541bd801e14c20dbc00f074106c6007843e835f003c91541ad801e136a0d4c00f2a2d068e007821e8333003c62f4197801e199a0b7c00f2a45056e00791e8829f003c8a0414b801e2cea0a3c00f174504860078bae8237003c5b64115801e2e0a086c00f170d041e0078470820b003c21d4103801e2d4a07dc00f179903de0078be881d7003c61240e5801e2f6206ac00f183d03260078c1a8183003c5ca40bd801e0f52056c00f16f1029e0078be0814b003c5c74095801e2cba048c00f16e5023e0078c3e810f003c60a4081801e309a03ec00f188101d60078b9680e7003c5ea406d801e2e32033ce1906be38540938e0b111a0fd492188ad116622bc20a8905100238140338e0f06fa000a033ce11024e1adc34c87032756) (ReplayFast.packedGroup 6 0xf1c15282f1137606ea035c7170e3a17dc10181a70ba6130423140338bf6457c0a185cd006604ec43f80808037006c01e40698ba60a0c0b9842f0bbe07042df808700d602040a181bb00d247fc85a8925016607e2043c42f038216fc4d082830842021c89189c4810f02048e8866f00d20a6a040c0ef037501ce16f800e80bf003c16f85510d1101561a89300805b002400dc363001d002602a8009003600b40648041892e01ea016d2b5005a0234004801b0426065c2e9807b0392125c03981530102021c0338737008201e44dc84c723f2127c07b8c09079a1b9c0a488e7113a017c16088dd0186193c9e984de80f304ec25c800b2acd017e04381811372131c8fc849f01ee30240a481aa80834ad40e4802d0dae1b3c0ff836f001a0a4a00dc08d001200b495a85d3020e0e0400d835d00f201040e6853503960fec27481c908e6575432a800f11e6506441f914f0bda126402f874f01f24d84956864d0246002ca08927a80f300b400d81d306b9006e00d80f107f5006e03d819d011a138c95a85d3005a002404681970702041c0e48153074a01e424c87370a4a03644a493290ed619dc35b809b080649ec1b7801b01de1caa04dc3cd0dce0b0203cc7370a4a041c1e583a701b2225c4a4912126520b6433b91f905821b9c201405f80be11f2039c0f106b5017e09c924880ab4ad42e9807b039a0722004d2b5005a01e4007805f00e64ad404d800917ce0d6402a40098136002403992b500be302c0e4828d01aa0e3c01685d30dde027489c92c905b2091c8ff80a70bda09d439591731042453c44788c724924d6c4218b7f17f210d412a828f0141029e37792c9048e44e416c80d50faa1954146838f0ba60aa4860843512422464414914f111e0514924935b00e22dfc5fc8431053a0bc4053409d8dde304c06a87d5181619540e4838f007a3e949648173232647fc21885ed0bf617dc15480ab218210d4267892107a622746048c188137002403983af256a017c60581c9051a03541c7802d01364bf487d840d05b202ac99f8db30bda09d413988cb0e56220435b832a81371334004802d256a0e3c06a805f1816072437e8be706b200bc01e8fa509ea238429b88b3081a42d4055947f0a29002695a80d500be302c0e48073071e00b41aa836f00aa14dc20690b5001202aa02acbe7079a0e3c06a87d51816031c32a81c9051a29bc5358c1304b205240bf826717f2015404d888b111248c446781e912120bfc0c0817d2b821a0c39a862b17b5026e0a483cd01aa1f5460586550392033495c833d16fe0b6419880f9090d01560a483cd071e302c06380d50caa07248b98d23104a20845bf923105d60aec147805525710236054802c80bf4ad4016805f00f302a4611405f805a4ad42e9806700f2002c0a6813b00be0bcc046841f0856000c8e692cb06de006a046c1f5085a12ec268818b096e183404e405fa56a00b4039800f0136067406a80790ba6019c005813b0ea61bf41e3819f025602342fd842b0312017a046c98d03c6081203cc5d300ce073460c81531826003c03c842f17f2108425c817306aa0dbc9598be680f3054c00786fd0866019c21784d10842086425c89b9009e1fba039d2b5026101a6114815a80cb1cdc60482e7234500b603d92b5039200b407580f10206003c95a80d50ba607340648527011a01a4040402d805a125c1c4800f256a07242e981cd01e20d741fd8527011a01a41c0402da56a30840168367001d00b695a81c900ca00b48e84069808e15aa016d2b503920e3c032848b08924cf421092a71832038401680ed00e203c40e58131184205bc21984b900d253f461183a90a421142032d2b5071e00b407480f1039604c4610816f0be229bc53581c90ba62dfc00983cf0cae01e4123806501be25047a78c1910de21cc4388c13030248bc49986df03d209e416e85d509ae16cc2ec807280f34ad45bf8657071e00b40768071039202b47008941016621bc918808900f24d4a056d2b516fe00b4038824917ce01e695a81c902a201bc00185d30382075c03385bd09720824a7e8520805b4ad41c78c210be2072401780ad006a05a40168b7f00f2091c001842b001a51e4058c00f0016248c16f40798cae09f49058940805b05a40b5807901e205bc0e492a72b7603841308c191826089408e86df05e62fe41e5873d0226131435b854b05d2308c0168677034902b695a8c210be2378411b92b50392174c0eb8067085e10844e184b909a502ae32a933f228a4302053c5fb09760d3c94040a182f6080a048c0c100ea02b46a08090811b1cdc1d78291236d01fe41f800fa56a003a00cc3b70899003e00c800e80e7181439b873b2211003e03f8147079a023400787dd0dfa01ec0d681050ba6073407880730296019c04480fb03a220f40a480a1018a077c0ca811a8113107404440a18a4e041487580c528d2046c0ca83f680ff023400787dd0dfa01ec0d685d3039a03c47a780730296019c0e893cf11fe22a40428d2907ed003e00780b1016a003c0588365014e02841d6807e814302c40078365014e01ec0d6808d0ba602fc944400f81421294046800f07ee02ac4538d28815702841dd8121078a052c00783f700f606b404685d311f621140558565214215aa050c00f073601ec0d6808d020a084c2e980a7014202e405fc8a7039a)) (q (ReplayFast.packedGroup 6 0x1403d4017801e00dc0068015000e08f400b85ad04e6034201bc015047a0b7a011c3630011005e00a823d05be00343ce400b80160056003823d002a003c011801700c6003434b83210b2d005e011800f002e005401b803d007f174c021828f260251541b781a2807b08f43444037801e0054003823d0d2e0c8c12e4017801e008c00a8017001a0554003823d006e0c8c1044037800e15da00bc00f0046005400b811700c6128c01e8036802f003c0118015047a1a240019459002e35aa01ec0070a0900de003823d1b8d008e00a823d001e00dc4cd4015807e00f401180152a22045c0a18659025d00fe011801526020e0c01e8bb1215e16342cd8117000e050c50180bb08b2056c218403d807e008c00a95110ba608f408c812f01a6022c27d803c807f008c00a90af0b2a096c00180338066068a01ec007085d00560118015068200f401f803d002a008c0038045867e0d0408b81f300c6174c0a1887f140619640b391230f6a025c3b78110807b008c0a080070046448c00a81670682045c0f980630ba608f40a180450776011c2b6803c808b008c0039123002a0dbc0b3833f0682045c0f9811101b6000c0cc92a903aa06f40d940158046174c08b8007047a050c022815102ea005443f891d02520b2cadc4045800e08f40228069021501160038151030a4b340198430807f093c0dc403d910e0f1c0d084c28047008c01e800d000e10ca01ec023006f001c11e81bb021600a62de803302b5008e011800f00520df42634029847a00a402d914c8053001c11e84d28047006411e84d9274d0066003823d0615002e2b39000800f001c00c803c800f002c11e85d302d2008c07a8007000600340fb852f23a21f240394007801608f40118019001e174c0b58163057a566c030852d02d200a416f8007025a014426e8315027a25f496540298ba6015a003c5d3057a0b7c0f5812d08ee0e2c003819312f9008e005823d0ab5006600c842b22b6068c005800f00e208f428c83c1076606bc181802302d200ba00cc00f001608f400185d3056e011400c400b80ee00a4038802f007e000c29681f10016548401b404582d605a48ad836b2ac2003c8e6897d00b900de014803f000601c4017816b02d2174c11e803707360114021804f001e01540bc404f847a104c242403780e200bc2e9956303e2002c0808169047a016401b804f0d11016611e805880cb10b422e85e880b305ac0b485d3009e010c309805582b21aa41648584809f0a94431842c808b0c84007404187b650540fd403f805201c40178169085600340114037847a00e4121918d0909008e11e800f00460b7a014c02922b600b2014c077005209c41318f3306aa00fc01b937704be19b446684b50e320024110812502e100de03b803f02a21c64004822107de0e34172402984c60d5401980b30052021438c800880530d5401989f31e524e9c18e8beb03b63cda012c00d2476013c0074019806e0e72008c011003201c4ab080250052000c3ab9123242100a6007801122b606bc029845f2246154a012c011001e55848ad822106d6010402a80250052000c0d1804506d608842e981e1056e017c0b080928053174c90881ed052e0782012c01106d60194008915b06d600640388067054a0ecc01495610082003c09f85d30026068c8e0916105f208240bb87870c7a016418886bf0049019e014801122b655841b58041001e088403281a32382020c1ca820880cb154c00140558b26066421b4045a476013a00cc011008a003c1df83b307820064110915b00aa01641b38dd306d601040488de50be21afc6f08b7516fa068c16d80831ba10166060842916622dec5cc849700fd0156008915b001e0ecc1e0803500b20e74221815f00aa000c0d7802080b300d4008915b07820dac0b4804126ee017c0d18002808b00442e9801322b64d8c977836b001e0104022803502d21a22022cdd51bca0c943b08323173201d46e285f124763782020c00d12fa10da00cc04100220f041d99161001e004400c8b910f0e0d9c1b5802e808300448ad801122fa02945c885f122fa04fc9b192ef165a2e4c00783af0d7e3eec0068fbe8033456c008c019008a004403d849701e2120a008c045002202a400480190ba60164020847e80b301648ee92f9075a124445380d908f207342444045802202a40048019256a11ec5c9821101e22cb497c83ad114e22844528829113a233c4838909008a2e0424a8145267e1e0403540458ba607340338079171614a4032401180324ad42e9800900da11ec5c882110be20da4a0e8b8101e20734033807b165a2e2c0448079170a1b7c1258011008a1adca7e8b9280db00640368041085101b6004821506d24e2445388fb0032126c2e9807b0102125c23c80f1039a019c036848309120224291854b036a15245c44019a56a174c00480bd014a02340608d2906d2229c47d80f1012a00642498081022a021c036854b00e901b6057846d001a02cc03c84ca80331f9405e82110ade016497684ed00ea01b400c810c811b4ad405280bd0ba6002403d8493022a02340788094811b021c0548074810f4be41d688a701b2073403640819056000a035c655218100ce019915b007b00b401e4033806605ca029c04f09b100ce91d806b0b9a17ec2e980a9001e00844cd80330b361acc02982c30722) (q (ReplayFast.packedGroup 5 0xdd402b833505da043c25e80148033000c007839b0002174c006923b091e049c1aa80090036009c009805d009e00a4020801907ea10e4a3d94171146227c117824d115a0314440914f006e1a6c2c386030c120b12013c01b0006059c0b083730286012c022801d85ae1f0c0358078803700241cd8355000217b412380412b12015a005c5fb0bee1c6c099813709a20f1a001c00305c20002001c001004a000c000800d00e60dbc00685f28007003c0008003004a0034344400380020094000800d0ba6123c007837302a2088c0e581a3033200241aa82df007602dc14481b100ba013ca0b8003114e0214414809f008e02cc97983c713a206dc177806f004d000e1cd82d906aa00240d888a31102002c03688a512124b3c034864f073600341aa85ed0996086c291801d036e49d4341808f0d7e01f2000c02d005e006c000807726c60ecc001822122761ed40af807500f100be771801a805b000c016801b0002448c040810a805b000c000836b09e5006e00d802d001e0e74000402d82e6006e000801b006a0dac016401b803600041b5822106e25584016800321864734032897d099500b611081c3007d006e2e98001057a0f9c1f283b3060e003c1b583710386063416f897d07d5000603d800100361cac906801b005a00ba00dc00100f605a404340018012000400d8172800301ec1b78001006a1062000c07b06aa00242e980010dfa019c02d85a7011201c401c805d081622cc47084f7224e228c9178003048e0162044c07b010f0dbc20c407b805a01ea040d15f0b1208aa03dc07b006a075a03dc0f100f500be3ab802e80f7003c00480870102174c009806700a201ec33d802b035102062e982a5008e0f1c1ba801300ce01ec00f85a70cf61824882890d118202041434087801214641cd8041114648bc00182472432016201fd0dd0005004601f8010808b01140084081857e0202003c007232d021615f816c80ff001c20d4079824a0042025c04b002101d615f844280db4744008406ba6660042034c2d50021019e0038ece80c7001c65540618592004202ec0071d81016e0038eca80b3001c13b4057800e09e202ac0071d7501460038ebe809f001c6e2403d800e3af201bc007065100a60038ed2803f001c7594019800e3a9a00bc253002100560038ec880170cac003c00b002a001c11e810b037600640148021274d002e00b80630016005400f800e8017005c0078063007a00dc0058015000e0b944eb400b854a018c007803d002a08f400380cf04e6002c077823d038900f600a8007047a064201bc017001e018c11f8015047a001c06780a30482102c002c8b70196) (ReplayFast.packedGroup 4 0x280010006174c007822100ee0e740af80990971000600180050002076c0038005000600040198009224642ba004c0070006003c000923b0041001e000800300a6003a002c001000600140249238800b003c00180230079000e001915b000200140d18003006a00340b4836b00bd0016001837100020094000800d001e00140018007072a00a2003c36b0442068c04140058002174c006848f00ba013c49688b121fa22b401480030766003c00381a328aa015434d823307ea00c402d80130bda001415280b3003e12e49ed89dd009a1d7c35f865108ca1faa002c00f000e000400183b3034651542e9800d091e017402780051259001e0078001001a1a2400183b300020034263888700e5000e0008003001a00d40b481630ba605ac04c80b08007000400685d3000648ec003804300121bf42fb85fb065e0174014807f08720a9c24640098ba6000c0038001247614640a08043050200341aa80090016004c02e805100fe10e41968a1b0056138a005c00302ce0dcc0a185d3000e000491d9499096a14640218011003a005c03080f2800f000c0a08003001e0e6c000923b024e00341aa85ed0ba6006437e800b0012018c009805d009e00a43278041087252fc451889f115a48bc44080ff006e1a6c90a87530eb61d5400383c70576)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32669 : (runProg 6 (evenMask 217) (s32669,get4 s32669 0) p32669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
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
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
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
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h76 h86 h88 h90 h100 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32669 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R (R Z7565 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4398 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5683,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R (R Z6918 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3566,(R Z7740 u98 98),(R u1 Z200 1)⟩,⟨Z1023,Z4630,Z1023,Z1023⟩,⟨Z2015,Z6112,Z2015,Z2015⟩,⟨(R Z2883 u24 24),Z7112,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z406,Z3765,Z406,Z406⟩,⟨Z1289,Z4834,Z1289,Z1289⟩,⟨Z2304,(R (R Z6352 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3083,(R Z7251 u98 98),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z622 15),Z4006,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1471,Z5484,Z1471,Z1471⟩,⟨(R u49 Z2515 49),(R Z6566 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3218,Z7460,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,(R (R Z7592 u98 98) u108 108),(R u65 Z30 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4422,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1798 100),Z5748,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2744 113),Z6976,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z249,Z3615,Z7852,Z249⟩,⟨(R u86 Z1108 86),Z4694,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2096,Z6164,Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z7164 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3831,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1305,Z4889,Z1305,Z1305⟩,⟨Z2347,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2347,Z2347⟩,⟨Z3112,Z7305,Z3112,Z3112⟩⟩,⟨⟨Z679,Z4130,Z679,Z679⟩,⟨Z1504,(R Z5517 u90 90),Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R Z6655 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3237 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R Z7678 u108 108),(R u65 Z63 65)⟩,⟨(R u20 Z879 20),Z4466,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z1896 u38 38),Z5870,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2792 86),(R Z7046 u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3663,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1142,Z4728,Z1142,Z1142⟩,⟨(R u106 Z2181 106),Z6212,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2983,(R (R (R Z7205 u24 24) u88 88) u98 98),Z2983,Z2983⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3874,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1370,Z5123,Z1370,Z1370⟩,⟨(R u106 Z2386 106),(R (R Z6399 u24 24) u88 88),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3152 127),Z7332,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z712,Z4176,Z712,Z712⟩,⟨(R u86 Z1541 86),(R Z5560 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2572 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3256 127),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3510,(R Z7712 u104 104),(R u65 Z117 65)⟩,⟨Z969,Z4524,Z969,Z969⟩,⟨(R u102 Z1970 102),Z6008,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2837 127),(R (R Z7086 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3729,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1242,Z4808,Z1242,Z1242⟩,⟨Z2229,Z6272,Z2229,Z2229⟩,⟨(R u63 Z3025 63),Z7223,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z594 76),Z3931,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u20 Z1403 20),Z5187,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6496 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3195,(R (R Z7399 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z734 15),Z4350,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),(R Z5585 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2624 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,Z7569,(R u1 Z12 1)⟩,⟨Z758,(R Z4406 u90 90),Z758,Z758⟩,⟨(R (R Z1736 u36 36) u42 42),Z5707,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z218,Z3577,(R Z7758 u98 98),Z218⟩,⟨(R Z1046 u22 22),Z4638,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2025 u104 104),Z6118,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2906 u104 104),(R Z7121 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z420 1),Z3791,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1293,Z4847,Z1293,Z1293⟩,⟨Z2317,(R (R Z6360 u24 24) u88 88),Z2317,Z2317⟩,⟨Z3091,Z7257,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z645 79),Z4026,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1481,Z5498,Z1481,Z1481⟩,⟨(R u113 Z2525 113),Z6588,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3222,(R (R Z7490 u24 24) u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z35,Z3397,(R Z7624 u108 108),Z35⟩,⟨(R u79 Z794 79),Z4438,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1817,Z5752,Z1817,Z1817⟩,⟨Z2755,Z6990,Z2755,Z2755⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3619,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1112 86),Z4704,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2107 u42 42),Z6176,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2947 113),Z7175,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z465,Z3847,Z465,Z465⟩,⟨Z1309,Z4901,Z1309,Z1309⟩,⟨Z2358,(R (R Z6387 u24 24) u88 88),Z2358,Z2358⟩,⟨(R Z3120 u108 108),(R (R (R Z7310 u24 24) u88 88) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z688,Z4138,Z688,Z688⟩,⟨Z1512,(R Z5524 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2543 49),Z6668,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3241 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R Z7691 u98 98),(R u65 Z69 65)⟩,⟨(R u20 Z922 20),Z4482,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u102 Z1901 102),(R Z5914 u98 98),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2796 102),Z7052,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3682,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1167,Z4753,Z1167,Z1167⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6227,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R Z2990 u42 42),(R (R Z7209 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z3878,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1381,Z5136,Z1381,Z1381⟩,⟨Z2390,(R Z6410 u98 98),Z2390,Z2390⟩,⟨(R u127 Z3163 127),Z7339,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z716,Z4186,Z716,Z716⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2594,(R (R Z6765 u24 24) u88 88),Z2594,Z2594⟩,⟨(R u127 Z3260 127),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,(R Z7718 u108 108),(R u65 Z128 65)⟩,⟨(R u20 Z978 20),Z4536,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6032,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2847 127),(R (R Z7092 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z360,Z3739,Z360,Z360⟩,⟨Z1259,Z4812,Z1259,Z1259⟩,⟨(R Z2240 u108 108),Z6292,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3045 127),Z7232,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z605 76),Z3963,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u20 Z1412 20),(R Z5419 u90 90),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2475,(R Z6516 u108 108),Z2475,Z2475⟩,⟨Z3199,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z741 15),Z4360,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1653 u88 88),Z5605,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2635 113),Z6836,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3292 127),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3352,(R Z7578 u98 98),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4411 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1783,Z5731,Z1783,Z1783⟩,⟨(R u49 Z2719 49),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3591,(R Z7766 u98 98),(R u65 Z227 65)⟩,⟨(R u86 Z1052 86),Z4646,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2038,(R Z6132 u98 98),Z2038,Z2038⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7128 u98 98),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z429,Z3814,Z429,Z429⟩,⟨Z1297,Z4854,Z1297,Z1297⟩,⟨Z2327,(R (R Z6368 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3095,(R Z7272 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z656 79),Z4034,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,Z5504,Z1494,Z1494⟩,⟨(R u113 Z2529 113),(R Z6604 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3226,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,Z7642,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4450,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5833,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7026,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3635,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u86 Z1122 86),Z4712,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u106 Z2113 106),(R (R Z6180 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2956 113),Z7187,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3859,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1341,Z5100,Z1341,Z1341⟩,⟨(R u106 Z2375 106),(R (R Z6391 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3124,(R (R Z7316 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z692,Z4146,Z692,Z692⟩,⟨(R Z1525 u22 22),(R Z5530 u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2547 49),(R Z6676 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R Z7696 u98 98),(R u1 Z91 1)⟩,⟨Z943,Z4498,Z943,Z943⟩,⟨Z1911,Z5964,Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R (R Z7068 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3688,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),Z4760,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2192,(R (R Z6240 u24 24) u88 88),Z2192,Z2192⟩,⟨(R u106 Z2997 106),(R (R Z7213 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3882,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1392,Z5144,Z1392,Z1392⟩,⟨(R u102 Z2394 102),(R Z6424 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3175,Z7350,Z3175,Z3175⟩⟩,⟨⟨Z721,Z4318,Z721,Z721⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5576 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2606 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3264,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3540,(R Z7725 u108 108),Z141⟩,⟨(R u20 Z985 20),Z4540,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1978,(R Z6064 u98 98),Z1978,Z1978⟩,⟨Z2855,Z7096,Z2855,Z2855⟩⟩,⟨⟨Z375,Z3756,Z375,Z375⟩,⟨Z1274,(R Z4818 u90 90),Z1274,Z1274⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R Z6324 u104 104),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3056 127),Z7239,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3990,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u76 Z1439 76),Z5439,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6536 u98 98),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3203,(R (R Z7409 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z745 79),(R Z4370 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1657 u88 88),Z5648,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u20 Z2665 20),(R (R Z6887 u24 24) u88 88),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨(R u127 Z3296 127),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,Z7586,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R Z4415 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1788 u36 36),Z5743,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3596,Z7786,(R u65 Z238 65)⟩,⟨(R u86 Z1059 86),Z4680,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6148,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),Z7146,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3826,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1301,Z4858,Z1301,Z1301⟩,⟨Z2342,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2342,Z2342⟩,⟨Z3101,Z7290,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z660 79),Z4042,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,Z5508,Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R Z6632 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3232 63),(R (R Z7500 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3420,Z7652,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4458,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,Z5853,Z1886,Z1886⟩,⟨(R u86 Z2783 86),Z7040,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3642,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4720,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2135,Z6200,Z2135,Z2135⟩,⟨Z2969,Z7196,Z2969,Z2969⟩⟩,⟨⟨(R u76 Z486 76),Z3864,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1363,(R Z5111 u90 90),Z1363,Z1363⟩,⟨(R u106 Z2381 106),(R (R Z6395 u24 24) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3128 63),Z7320,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,Z4168,Z703,Z703⟩,⟨(R u86 Z1534 86),(R Z5538 u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2551 49),Z6696,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3252 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3495,Z7704,(R u1 Z104 1)⟩,⟨(R Z964 u84 84),Z4508,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5980,Z1923,Z1923⟩,⟨(R u63 Z2823 63),(R (R Z7082 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3703,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,Z4767,Z1235,Z1235⟩,⟨Z2199,(R Z6256 u98 98),Z2199,Z2199⟩,⟨(R u106 Z3008 106),Z7218,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z555 79),Z3886,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u20 Z1396 20),Z5168,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6446,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3185,(R Z7391 u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z729 15),Z4338,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1606,(R Z5581 u90 90),Z1606,Z1606⟩,⟨Z2619,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2619,Z2619⟩,⟨(R u63 Z3268 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3560,Z7732,(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R u20 Z992 20) u24 24),Z4548,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1990,Z6096,Z1990,Z1990⟩,⟨Z2870,(R Z7102 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R Z400 u88 88),Z3761,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1283 u90 90),(R Z4823 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,Z6344,Z2295,Z2295⟩,⟨(R u127 Z3063 127),Z7244,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,Z3998,Z618,Z618⟩,⟨Z1464,Z5451,Z1464,Z1464⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6548 u98 98),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3213,(R Z7429 u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z749 79),(R Z4378 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5659,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2685 100),(R (R Z6903 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨(R u127 Z3300 127),(R (R Z7561 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R (R Z7566 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4400 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5700,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2701 49),Z6921,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3572,(R Z7742 u98 98),(R u1 Z201 1)⟩,⟨Z1037,Z4634,Z1037,Z1037⟩,⟨Z2016,(R (R Z6114 u24 24) u88 88),Z2016,Z2016⟩,⟨(R Z2884 u24 24),(R Z7113 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u1 Z408 1),Z3773,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1290,Z4836,Z1290,Z1290⟩,⟨Z2312,(R (R Z6354 u24 24) u88 88),Z2312,Z2312⟩,⟨Z3085,(R Z7254 u98 98),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z630 15),Z4008,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1478,Z5485,Z1478,Z1478⟩,⟨(R u49 Z2518 49),(R Z6568 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3219,Z7478,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3393,Z7604,(R u65 Z31 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4424,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u100 Z1799 100),Z5749,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2745 113),Z6983,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z258,Z3616,Z258,Z258⟩,⟨(R u86 Z1109 86),Z4696,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2099,Z6166,Z2099,Z2099⟩,⟨(R u113 Z2940 113),Z7168,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3832,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1306,Z4894,Z1306,Z1306⟩,⟨Z2348,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2348,Z2348⟩,⟨Z3115,(R (R Z7307 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z680,Z4132,Z680,Z680⟩,⟨Z1506,(R Z5518 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2540 113),(R Z6656 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R Z7680 u108 108),(R u65 Z64 65)⟩,⟨(R Z889 u22 22),Z4468,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1897,Z5872,Z1897,Z1897⟩,⟨(R u102 Z2793 102),Z7047,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z300,Z3665,Z300,Z300⟩,⟨(R Z1150 u24 24),Z4730,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6216 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R Z2986 u42 42),(R (R Z7206 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3875,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1371,Z5127,Z1371,Z1371⟩,⟨(R u106 Z2387 106),(R (R Z6400 u24 24) u88 88),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3153 127),(R Z7333 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z713,Z4178,Z713,Z713⟩,⟨Z1542,(R Z5562 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2574 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R (R Z7713 u104 104) u108 108),(R u65 Z118 65)⟩,⟨(R u20 Z972 20),Z4530,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z6012 u108 108),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u127 Z2840 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z349,Z3733,Z349,Z349⟩,⟨Z1247,Z4809,Z1247,Z1247⟩,⟨(R Z2236 u108 108),(R Z6276 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3031 63),Z7224,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z599 76),Z3943,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u20 Z1405 20),Z5189,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6497,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3196,(R (R Z7400 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z735 15),Z4354,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R Z5586 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,Z7572,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z4408 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5728,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2712 49),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3578,(R (R Z7759 u98 98) u108 108),(R u65 Z221 65)⟩,⟨(R Z1048 u22 22),Z4640,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2027 u104 104),Z6120,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2907 u88 88),(R Z7123 u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),Z3794,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1294,Z4848,Z1294,Z1294⟩,⟨Z2318,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2318,Z2318⟩,⟨Z3092,Z7259,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z646 79),Z4028,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1482,Z5499,Z1482,Z1482⟩,⟨(R u113 Z2526 113),Z6595,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3223,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3399,(R Z7626 u108 108),(R u1 Z36 1)⟩,⟨Z811,Z4440,Z811,Z811⟩,⟨(R u100 Z1854 100),Z5824,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2764,(R Z6992 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3620,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1119 86),Z4706,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2108 u42 42),(R (R Z6177 u24 24) u88 88),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2952 113),Z7176,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z476,Z3848,Z476,Z476⟩,⟨Z1310,Z4902,Z1310,Z1310⟩,⟨Z2364,(R (R Z6388 u24 24) u88 88),Z2364,Z2364⟩,⟨(R Z3121 u108 108),(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z689,Z4140,Z689,Z689⟩,⟨Z1513,(R Z5526 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2544 49),Z6669,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3242 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3462,(R (R Z7692 u98 98) u108 108),(R Z87 u98 98)⟩,⟨(R u20 Z923 20),Z4484,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u102 Z1905 102),Z5947,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z7054 u24 24) u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3683,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1168,(R Z4754 u90 90),Z1168,Z1168⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),Z6228,(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R Z2991 u42 42),(R (R (R Z7210 u24 24) u88 88) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z536 u12 12),Z3879,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1388,Z5137,Z1388,Z1388⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z6412 u98 98),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3164 127),(R Z7343 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z717,Z4188,Z717,Z717⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5573 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2596 49),Z6768,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,Z7722,(R u65 Z129 65)⟩,⟨(R u20 Z979 20),Z4537,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u102 (R Z1975 u98 98) 102),Z6035,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2849 127),(R (R Z7093 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z364,Z3741,Z364,Z364⟩,⟨Z1260,(R Z4813 u90 90),Z1260,Z1260⟩,⟨Z2241,(R (R Z6294 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z7234,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z608 76),Z3971,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1426 76),(R Z5427 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2477,Z6520,Z2477,Z2477⟩,⟨Z3200,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),Z4362,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1654 u88 88),Z5606,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2636 113),Z6838,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3293 127),(R (R Z7554 u24 24) u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,(R Z7581 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4412 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1784,Z5739,Z1784,Z1784⟩,⟨(R u113 Z2727 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3593,(R Z7767 u98 98),(R u65 Z232 65)⟩,⟨(R u86 Z1053 86),Z4648,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2039,Z6136,Z2039,Z2039⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7131 u98 98),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1298,Z4855,Z1298,Z1298⟩,⟨Z2328,(R (R Z6372 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3096,(R Z7277 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z657 79),Z4036,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,Z5505,Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6608,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3227,(R (R Z7497 u24 24) u88 88),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3415,(R Z7643 u98 98),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4452,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z5834,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7032,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3637,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4714,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨(R u106 Z2115 106),Z6184,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2958 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3860,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1343,(R Z5103 u90 90),Z1343,Z1343⟩,⟨Z2377,(R (R Z6392 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u63 Z3125 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z694,Z4148,Z694,Z694⟩,⟨(R u86 Z1528 86),(R Z5531 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2548 49),(R Z6679 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3249 127),(R (R Z7514 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,Z7697,(R u1 Z92 1)⟩,⟨Z960,Z4500,Z960,Z960⟩,⟨Z1912,Z5968,Z1912,Z1912⟩,⟨(R u63 Z2811 63),Z7073,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3690,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),Z4764,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2193,Z6244,Z2193,Z2193⟩,⟨Z3002,(R (R Z7214 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3883,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1393,Z5145,Z1393,Z1393⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,⟨Z3177,Z7352,Z3177,Z3177⟩⟩,⟨⟨Z722,Z4322,Z722,Z722⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5577 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2608 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3265 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3542,(R Z7726 u108 108),(R u20 Z147 20)⟩,⟨(R u20 Z986 20),Z4542,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1980,(R Z6076 u104 104),Z1980,Z1980⟩,⟨Z2859,Z7098,Z2859,Z2859⟩⟩,⟨⟨(R Z377 u24 24),Z3758,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1277,(R Z4820 u90 90),Z1277,Z1277⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z6328,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3057 127),Z7240,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3992,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5440,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6540 u98 98),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3208,(R (R Z7410 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z746 79),(R Z4372 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,Z5650,Z1659,Z1659⟩,⟨(R Z2668 u36 36),(R Z6891 u98 98),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u127 Z3297 127),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,Z7587,(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R Z4416 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1789 u36 36),Z5744,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),Z6959,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3604,Z7807,(R u65 Z239 65)⟩,⟨Z1063,Z4684,Z1063,Z1063⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6152 u108 108),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z7147 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3828,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1302,Z4878,Z1302,Z1302⟩,⟨Z2343,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2343,Z2343⟩,⟨Z3106,Z7291,Z3106,Z3106⟩⟩,⟨⟨Z669,Z4044,Z669,Z669⟩,⟨Z1500,(R Z5509 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2534 113),(R (R Z6636 u104 104) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),(R (R Z7501 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3430,Z7659,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4460,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),Z5863,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2787 102),Z7041,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u86 Z290 86),Z3644,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1127 86),Z4722,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u106 Z2168 106),Z6203,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2972,(R (R Z7202 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3866,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1364,(R Z5112 u90 90),Z1364,Z1364⟩,⟨(R u102 Z2382 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3136 63),Z7321,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z706,Z4170,Z706,Z706⟩,⟨(R u86 Z1535 86),(R Z5539 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2568 113),Z6700,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3253 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z113,Z3496,Z7706,Z113⟩,⟨(R Z965 u84 84),Z4510,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u102 Z1958 102),(R Z5992 u98 98),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2824 63),(R (R Z7083 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3718,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1236,(R Z4799 u90 90),Z1236,Z1236⟩,⟨Z2204,Z6260,Z2204,Z2204⟩,⟨(R Z3013 u90 90),(R Z7220 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3918 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1398,Z5169,Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6448,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,Z7393,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z730 15),Z4340,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),(R Z5582 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2621 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3269 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3561,(R Z7733 u98 98),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R u20 Z993 20) u24 24),Z4550,(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z2001,Z6100,Z2001,Z2001⟩,⟨Z2871,Z7104,Z2871,Z2871⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3762,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1285 u90 90),(R Z4824 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2300,Z6348,Z2300,Z2300⟩,⟨Z3068,Z7245,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z619 15),Z4000,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1468,Z5452,Z1468,Z1468⟩,⟨(R u49 Z2510 49),(R (R Z6552 u98 98) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3214,Z7436,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z750 79),(R Z4380 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5660,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2687 100),Z6906,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3316,(R (R Z7562 u24 24) u88 88),Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3322,Z7567,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z4402 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5704,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2705 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3574,(R (R Z7743 u98 98) u108 108),(R u1 Z211 1)⟩,⟨Z1038,Z4636,Z1038,Z1038⟩,⟨Z2022,(R (R Z6115 u24 24) u88 88),Z2022,Z2022⟩,⟨(R Z2885 u24 24),(R Z7118 u98 98),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1291,Z4838,Z1291,Z1291⟩,⟨Z2313,(R (R Z6356 u24 24) u88 88),Z2313,Z2313⟩,⟨Z3086,(R Z7255 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z631 15),Z4018,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1479,Z5495,Z1479,Z1479⟩,⟨(R u49 Z2520 49),(R Z6576 u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3220,(R Z7482 u108 108),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3394,(R Z7617 u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),Z4426,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u100 Z1800 100),Z5750,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2750,Z6986,Z2750,Z2750⟩⟩,⟨⟨(R Z269 u38 38),Z3617,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 Z1110 86),Z4698,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2104 u42 42),Z6168,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2943 113),Z7171,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z455,Z3842,Z455,Z455⟩,⟨Z1307,Z4899,Z1307,Z1307⟩,⟨Z2351,(R (R (R Z6384 u24 24) u88 88) u108 108),Z2351,Z2351⟩,⟨(R Z3118 u108 108),(R (R Z7308 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z682,(R Z4134 u90 90),Z682,Z682⟩,⟨Z1507,(R Z5519 u90 90),Z1507,Z1507⟩,⟨Z2541,Z6660,Z2541,Z2541⟩,⟨(R u63 Z3239 63),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,(R Z7681 u108 108),(R u65 Z66 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4470,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1899 102),Z5886,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u86 Z2794 86),(R Z7048 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u15 Z308 15),Z3668,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),Z4731,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z6220,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R Z2988 u42 42),(R (R Z7207 u24 24) u88 88),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z503 106),Z3876,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1375,Z5134,Z1375,Z1375⟩,⟨(R u102 Z2388 102),Z6402,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3154 127),Z7335,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z714,Z4180,Z714,Z714⟩,⟨(R u86 Z1546 86),(R Z5563 u90 90),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2576 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R Z7715 u104 104),(R u65 Z126 65)⟩,⟨(R u20 Z973 20),Z4532,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z6023,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z7089 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z354,Z3735,Z354,Z354⟩,⟨Z1248,Z4810,Z1248,Z1248⟩,⟨(R Z2237 u108 108),Z6280,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3036 63),Z7226,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z602 76),Z3958,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1407,Z5191,Z1407,Z1407⟩,⟨Z2465,Z6500,Z2465,Z2465⟩,⟨Z3197,(R (R (R Z7401 u24 24) u88 88) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z737 15),Z4356,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1644,Z5600,Z1644,Z1644⟩,⟨(R u113 Z2633 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R Z7573 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4409 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,Z5729,Z1765,Z1765⟩,⟨(R u49 Z2717 49),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3579,(R (R Z7761 u98 98) u108 108),(R u65 Z225 65)⟩,⟨Z1049,Z4642,Z1049,Z1049⟩,⟨(R Z2028 u104 104),Z6122,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7126,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z424 1),Z3810,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1295,Z4851,Z1295,Z1295⟩,⟨Z2319,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2319,Z2319⟩,⟨Z3093,Z7264,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),Z4030,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1490,Z5500,Z1490,Z1490⟩,⟨(R u113 Z2527 113),Z6596,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3403,Z7631,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4446,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z5828,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨(R Z2775 u22 22),(R Z6995 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3632,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 Z1120 86),Z4708,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u106 Z2110 106),(R (R Z6178 u24 24) u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2953 113),Z7177,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3854,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1311,Z5098,Z1311,Z1311⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6389 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R Z3122 u108 108),(R (R Z7314 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z690,Z4142,Z690,Z690⟩,⟨Z1516,(R Z5528 u90 90),Z1516,Z1516⟩,⟨(R u49 Z2545 49),Z6672,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3244 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z88,Z3464,(R Z7694 u98 98),Z88⟩,⟨(R u20 Z924 20),Z4492,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1906 102),Z5959,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7057,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3684,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1171,Z4756,Z1171,Z1171⟩,⟨Z2189,Z6232,Z2189,Z2189⟩,⟨Z2992,(R (R Z7211 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3880,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1389,Z5140,Z1389,Z1389⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6416,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3165 127),(R Z7346 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z718,(R Z4314 u90 90),Z718,Z718⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5574 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2597 49),Z6778,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3262 127),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R Z7723 u108 108),(R u65 Z130 65)⟩,⟨(R u20 Z980 20),Z4538,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z6036,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z7094 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z366,Z3742,Z366,Z366⟩,⟨Z1261,(R Z4814 u90 90),Z1261,Z1261⟩,⟨Z2248,(R (R Z6296 u24 24) u88 88),Z2248,Z2248⟩,⟨(R u127 Z3050 127),Z7237,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z612 76),Z3978,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1427,(R Z5428 u90 90),Z1427,Z1427⟩,⟨Z2478,Z6528,Z2478,Z2478⟩,⟨Z3201,(R (R Z7407 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z743 79),Z4364,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1655,Z5628,Z1655,Z1655⟩,⟨Z2647,(R Z6846 u98 98),Z2647,Z2647⟩,⟨(R u127 Z3294 127),(R (R Z7555 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3365,(R Z7583 u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4413 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),Z5740,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3594,(R Z7768 u98 98),(R u65 Z233 65)⟩,⟨(R u86 Z1057 86),Z4676,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2040,Z6140,Z2040,Z2040⟩,⟨Z2912,(R (R Z7132 u98 98) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),Z3817,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,Z4856,Z1299,Z1299⟩,⟨Z2331,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2331,Z2331⟩,⟨Z3097,Z7282,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z658 79),Z4038,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,Z5506,Z1496,Z1496⟩,⟨(R u113 Z2531 113),(R Z6612 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3228,(R (R Z7498 u24 24) u88 88),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3417,(R Z7646 u98 98),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4454,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z5835,Z1871,Z1871⟩,⟨(R (R Z2779 u22 22) u38 38),Z7036,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3639,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R u86 Z1124 86) u88 88),Z4716,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨(R u106 Z2116 106),Z6192,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2961,Z7191,Z2961,Z2961⟩⟩,⟨⟨(R Z484 u42 42),Z3861,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1356,(R Z5104 u90 90),Z1356,Z1356⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6393 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3126 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z695,Z4158,Z695,Z695⟩,⟨Z1529,(R Z5534 u90 90),Z1529,Z1529⟩,⟨(R u49 Z2549 49),(R Z6684 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,Z7699,(R u1 Z102 1)⟩,⟨Z961,Z4502,Z961,Z961⟩,⟨Z1913,(R (R Z5974 u24 24) u88 88),Z1913,Z1913⟩,⟨(R u63 Z2814 63),Z7076,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3691,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),Z4765,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2197,Z6248,Z2197,Z2197⟩,⟨(R u106 Z3003 106),Z7215,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z550 79),Z3884,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1394,Z5146,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6432 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3182,(R Z7360 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z723,Z4326,Z723,Z723⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5578 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2609 49),(R (R Z6795 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3266 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3543,Z7728,(R (R Z163 u12 12) u36 36)⟩,⟨(R u20 Z990 20),Z4544,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1981,(R Z6084 u108 108),Z1981,Z1981⟩,⟨Z2860,(R Z7100 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R Z378 u24 24),Z3759,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1280,(R Z4821 u90 90),Z1280,Z1280⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z6332 u108 108),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3061 127),(R Z7241 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z3994 u90 90),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1447,Z5442,Z1447,Z1447⟩,⟨(R Z2503 u108 108),(R (R Z6544 u98 98) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3209,Z7425,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z747 79),(R Z4374 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5652,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2679 100),Z6892,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨(R u127 Z3298 127),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,(R Z7588 u98 98),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z4418 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u100 Z1796 100),Z5745,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2739 113),Z6969,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3613,(R Z7811 u108 108),Z244⟩,⟨Z1075,Z4688,Z1075,Z1075⟩,⟨(R (R Z2053 u36 36) u38 38),Z6158,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2926 49),(R Z7157 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1303,Z4881,Z1303,Z1303⟩,⟨Z2344,(R (R Z6378 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3108,Z7292,Z3108,Z3108⟩⟩,⟨⟨Z671,Z4046,Z671,Z671⟩,⟨Z1501,(R Z5510 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2536 113),(R Z6648 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3234 63),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,Z7661,(R u1 Z45 1)⟩,⟨Z864,Z4462,Z864,Z864⟩,⟨(R Z1893 u38 38),Z5867,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7042,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3647,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u86 Z1128 86) u88 88),Z4724,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨(R u106 Z2169 106),Z6204,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2976,(R (R Z7203 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u106 Z492 106),Z3868,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1366,(R Z5113 u90 90),Z1366,Z1366⟩,⟨(R u102 Z2383 102),(R (R Z6397 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3140 63),(R Z7327 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z707,Z4172,Z707,Z707⟩,⟨Z1536,(R Z5540 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2569 113),Z6703,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3254 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z7707 u108 108),(R u65 Z115 65)⟩,⟨(R Z966 u84 84),Z4512,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1959 102),Z5996,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2826 63),(R (R Z7084 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3719,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1239,Z4802,Z1239,Z1239⟩,⟨Z2210,Z6264,Z2210,Z2210⟩,⟨Z3018,Z7221,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),(R Z3919 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u20 Z1399 20),Z5180,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6456 u98 98),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3191,Z7396,Z3191,Z3191⟩⟩,⟨⟨(R u15 Z731 15),Z4346,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),(R Z5583 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2622 113),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z194,Z3563,(R Z7735 u98 98),Z194⟩,⟨(R (R u20 Z995 20) u24 24),Z4552,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2002,Z6104,Z2002,Z2002⟩,⟨(R Z2881 u24 24),Z7106,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3763,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1286 u90 90),(R Z4825 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2301,(R (R Z6349 u24 24) u88 88),Z2301,Z2301⟩,⟨Z3071,Z7247,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z620 15),Z4002,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1469,Z5453,Z1469,Z1469⟩,⟨(R u49 Z2511 49),(R Z6556 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3215,(R Z7444 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z751 79),(R Z4390 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5661,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2690 100),Z6908,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3317,(R (R Z7563 u24 24) u88 88),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R Z7568 u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4404 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5706,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3575,(R (R Z7754 u98 98) u108 108),(R u1 Z213 1)⟩,⟨(R Z1045 u22 22),Z4637,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2024 u104 104),(R (R Z6116 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2886,Z7119,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z415 1),Z3787,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1292,Z4845,Z1292,Z1292⟩,⟨Z2316,(R (R Z6358 u24 24) u88 88),Z2316,Z2316⟩,⟨Z3087,(R Z7256 u98 98),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z634 15),Z4020,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1480,Z5496,Z1480,Z1480⟩,⟨(R u49 Z2524 49),(R Z6584 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3221,(R (R Z7489 u24 24) u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,Z7622,(R u65 Z34 65)⟩,⟨(R u79 Z793 79),Z4428,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u100 Z1801 100),Z5751,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2753,Z6989,Z2753,Z2753⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3618,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1111 86),Z4700,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2105 u42 42),Z6172,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2946 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z459,Z3843,Z459,Z459⟩,⟨Z1308,Z4900,Z1308,Z1308⟩,⟨Z2352,(R (R Z6386 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3119,(R (R Z7309 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z685,(R Z4136 u90 90),Z685,Z685⟩,⟨Z1510,(R Z5521 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2542 49),Z6667,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3240 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,(R Z7688 u98 98),(R u65 Z67 65)⟩,⟨Z917,Z4472,Z917,Z917⟩,⟨(R u102 Z1900 102),Z5902,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7050,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3680,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),Z4732,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z6223,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R Z2989 u42 42),(R (R (R Z7208 u24 24) u88 88) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z512,Z3877,Z512,Z512⟩,⟨Z1376,Z5135,Z1376,Z1376⟩,⟨(R u102 Z2389 102),Z6408,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3162 127),Z7337,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,Z4184,Z715,Z715⟩,⟨(R Z1549 u90 90),(R Z5564 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2593 u98 98),Z6753,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3259 127),(R (R (R (R Z7526 u24 24) u88 88) u98 98) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R Z7717 u104 104),(R u65 Z127 65)⟩,⟨(R u20 Z974 20),Z4534,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z6028,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z7090 u24 24) u88 88) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z357,Z3737,Z357,Z357⟩,⟨Z1257,Z4811,Z1257,Z1257⟩,⟨(R Z2238 u108 108),Z6288,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),Z7227,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z603 76),Z3959,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u20 Z1409 20),Z5192,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2471,Z6512,Z2471,Z2471⟩,⟨Z3198,(R (R Z7403 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z739 15),Z4358,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1645,Z5604,Z1645,Z1645⟩,⟨(R u113 Z2634 113),(R Z6819 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3347,Z7577,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R Z4410 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1782,Z5730,Z1782,Z1782⟩,⟨(R u49 Z2718 49),(R (R Z6953 u24 24) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3589,(R (R Z7762 u98 98) u108 108),(R u65 Z226 65)⟩,⟨(R u86 Z1051 86),Z4644,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,Z6128,Z2029,Z2029⟩,⟨(R (R Z2909 u88 88) u104 104),Z7127,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3813,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1296,Z4853,Z1296,Z1296⟩,⟨Z2326,(R (R (R Z6364 u24 24) u88 88) u98 98),Z2326,Z2326⟩,⟨Z3094,Z7266,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z648 79),Z4032,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1491,Z5503,Z1491,Z1491⟩,⟨(R u113 Z2528 113),Z6600,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3225,(R (R Z7495 u24 24) u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3408,(R Z7638 u108 108),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4448,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z5832,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨(R (R Z2776 u22 22) u38 38),Z7008,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z281 86),Z3633,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u86 Z1121 86),Z4710,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u106 Z2112 106),(R (R Z6179 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2955 113),Z7186,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3858,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1314,Z5099,Z1314,Z1314⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6390 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3123 u108 108),(R (R (R Z7315 u24 24) u88 88) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z691,Z4144,Z691,Z691⟩,⟨Z1519,(R Z5529 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2546 49),(R Z6675 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),(R (R (R Z7512 u24 24) u88 88) u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R Z7695 u98 98),(R u1 Z90 1)⟩,⟨(R u20 Z926 20),Z4496,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1907 102),Z5963,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2806,(R Z7063 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z320 15),Z3686,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),Z4757,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2191,(R (R Z6238 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u106 Z2994 106),(R (R Z7212 u24 24) u88 88),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3881,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1390,Z5142,Z1390,Z1390⟩,⟨(R u106 Z2393 106),Z6420,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3166 127),(R Z7348 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z719,(R Z4316 u90 90),Z719,Z719⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5575 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z139,Z3539,(R Z7724 u108 108),Z139⟩,⟨(R u20 Z984 20),Z4539,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1977,(R (R Z6048 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z7095,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3746,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1273,(R Z4815 u90 90),Z1273,Z1273⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6312 u98 98),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3051 127),(R Z7238 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3980,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u76 Z1430 76),(R Z5429 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2479,Z6532,Z2479,Z2479⟩,⟨Z3202,(R (R Z7408 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z744 79),Z4366,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),Z5630,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2652,Z6882,Z2652,Z2652⟩,⟨(R u127 Z3295 127),(R (R Z7556 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z7585,(R u65 Z25 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4414 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1787 u36 36),Z5741,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3595,Z7775,(R u65 Z237 65)⟩,⟨(R u86 Z1058 86),Z4678,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2050,(R Z6144 u104 104),Z2050,Z2050⟩,⟨(R u49 Z2914 49),Z7137,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1300,Z4857,Z1300,Z1300⟩,⟨Z2339,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2339,Z2339⟩,⟨Z3099,Z7289,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),Z4040,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,Z5507,Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6623,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3229,(R (R Z7499 u24 24) u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3418,(R (R Z7647 u98 98) u108 108),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4456,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1885,Z5836,Z1885,Z1885⟩,⟨Z2781,(R (R Z7039 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u102 Z288 102),Z3641,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R u86 Z1125 86) u88 88),Z4718,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R u106 Z2119 106),(R Z6196 u98 98),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2965,Z7193,Z2965,Z2965⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3863,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1361,(R Z5109 u90 90),Z1361,Z1361⟩,⟨(R u106 Z2380 106),(R (R Z6394 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3127 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z697,Z4160,Z697,Z697⟩,⟨Z1530,(R Z5536 u90 90),Z1530,Z1530⟩,⟨(R u49 Z2550 49),(R Z6688 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3493,Z7701,(R u1 Z103 1)⟩,⟨Z962,Z4504,Z962,Z962⟩,⟨Z1917,(R (R Z5976 u24 24) u88 88),Z1917,Z1917⟩,⟨(R u63 Z2815 63),(R Z7077 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3697,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1181,Z4766,Z1181,Z1181⟩,⟨Z2198,Z6252,Z2198,Z2198⟩,⟨(R u106 Z3005 106),Z7216,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z551 79),Z3885,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1395,Z5147,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6438,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3184,Z7375,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z726 15),Z4328,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5579 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2610 49),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3267 63),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3553,Z7731,(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R u20 Z991 20) u24 24),Z4546,(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1989,Z6088,Z1989,Z1989⟩,⟨Z2862,Z7101,Z2862,Z2862⟩⟩,⟨⟨(R Z379 u24 24),Z3760,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1282 u90 90),(R Z4822 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6336,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u127 Z3062 127),(R Z7243 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z3996 u90 90),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1452,Z5450,Z1452,Z1452⟩,⟨(R Z2504 u104 104),(R Z6545 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3210,Z7428,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z748 79),(R Z4376 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5655,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),Z6895,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨(R u127 Z3299 127),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3380,(R Z7591 u98 98),(R u65 Z29 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4420 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1797 100),Z5747,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2743 113),Z6973,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3614,(R Z7844 u108 108),Z247⟩,⟨(R u86 Z1107 86),Z4692,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2083,Z6163,Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R Z7163 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,Z4882,Z1304,Z1304⟩,⟨Z2345,(R (R Z6380 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3110,(R (R Z7293 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z676,Z4048,Z676,Z676⟩,⟨Z1503,(R Z5515 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R Z6652 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3235 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R Z7662 u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z878 20),Z4464,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z1894 u38 38),Z5869,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2791 102),Z7044,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3661,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1129,Z4726,Z1129,Z1129⟩,⟨(R u106 Z2172 106),(R Z6208 u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2978,(R (R Z7204 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z496 76),Z3873,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1369,(R Z5114 u90 90),Z1369,Z1369⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6398 u24 24) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3151 127),Z7331,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z709,Z4174,Z709,Z709⟩,⟨(R u86 Z1540 86),(R Z5541 u90 90),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2571 113),Z6712,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3255 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3508,Z7708,(R u65 Z116 65)⟩,⟨(R Z967 u84 84),Z4522,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u102 Z1960 102),Z6007,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2834 127),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3726,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1241,Z4805,Z1241,Z1241⟩,⟨Z2215,(R Z6268 u104 104),Z2215,Z2215⟩,⟨(R u63 Z3024 63),(R Z7222 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z593 76),Z3927,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1401,Z5182,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6493 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,(R (R Z7398 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),Z4348,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R Z5584 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2623 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3564,(R (R Z7736 u98 98) u108 108),(R u1 Z195 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4628,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2003,Z6108,Z2003,Z2003⟩,⟨(R Z2882 u24 24),Z7109,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3764,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1287,Z4827,Z1287,Z1287⟩,⟨Z2303,(R (R Z6350 u24 24) u88 88),Z2303,Z2303⟩,⟨Z3074,(R Z7248 u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u15 Z621 15),Z4004,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1470,Z5460,Z1470,Z1470⟩,⟨(R u49 Z2514 49),(R Z6564 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3216,(R Z7447 u98 98),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z752 79),(R Z4392 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5662,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2695 u84 84),Z6911,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3318,(R (R Z7564 u24 24) u88 88),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32669 ok32669)
