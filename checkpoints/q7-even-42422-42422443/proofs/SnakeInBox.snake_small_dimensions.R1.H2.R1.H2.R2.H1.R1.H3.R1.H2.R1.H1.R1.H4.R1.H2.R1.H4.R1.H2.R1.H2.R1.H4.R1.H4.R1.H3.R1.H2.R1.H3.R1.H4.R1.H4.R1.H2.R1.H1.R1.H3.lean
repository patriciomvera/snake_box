import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s33191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 909820588183601188) (lf 57349)) (node (lf 1319067) (lf 1135043456478969976) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 9298276005921082507318) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429734148749317144652) (lf 1062977068226936936) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 40133315338245) (lf 3539327) (lf 8560172046994641551398) (lf 40133315338245)) (node (lf 15772115115) (lf 136347495825424) (lf 15772115115) (lf 15772115115)) (node (lf 761877) (lf 117655261069388) (lf 761877) (lf 761877)) (node (lf 66528306077753) (lf 8707691939896383438856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 900827138327379996) (lf 846777892800528440) (lf 5570207763)) (node (lf 66524816023607) (lf 963853890657894424) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 76973599350796) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105535) (lf 801717707270930444) (lf 2105535) (lf 2105535))) (node (node (lf 6789122479188201341064) (lf 10939367488) (lf 1062957271984472132) (lf 6789122479188201341064)) (node (lf 11806492703664705601568) (lf 1008906378532012078) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693605) (lf 891817741525762098) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 747678909788897300) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204359) (lf 3359067) (lf 1044936275599491108) (lf 1204359)) (node (lf 6509830173) (lf 85764994203664) (lf 6509830173) (lf 6509830173)) (node (lf 59928551710733) (lf 1135009369000869946) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407344877774) (lf 8559919828922833928200) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1006739467) (lf 10939367440) (lf 7453313361573549899818) (lf 1006739467)) (node (lf 32439284424723) (lf 900803493190025240) (lf 32439284424723) (lf 32439284424723)) (node (lf 999917328870719638) (lf 9298167939321234718810) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332443) (lf 8117459179931387346952) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946329107) (lf 4295344163) (lf 8117513249515194957880) (lf 1946329107)) (node (lf 16711622809) (lf 85769423536156) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295962) (lf 945837291984273428) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034753) (lf 846753703544717324) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 138551552344128) (lf 8707908148962381332554) (lf 12550643867)) (node (lf 1026930679425286276) (lf 136347495432238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577798375) (lf 882810542942093372) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 7453313349478921994260) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 1062957271447273508) (lf 4630618117)) (node (lf 1368227) (lf 138546786975760) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 7516815424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 828737101985251336) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 878287699444989976) (lf 8560118010396182773810) (lf 15944059559947)) (node (lf 12416606357) (lf 837753097870065688) (lf 12416606357) (lf 12416606357)) (node (lf 991305) (lf 891817738707189768) (lf 991305) (lf 991305)) (node (lf 70926889558125) (lf 1044909888126124040) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838675991) (lf 10939662382) (lf 8560181066288524214332) (lf 5838675991)) (node (lf 9224227824150620029082) (lf 1008892084880932892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17248821469) (lf 111063492804644) (lf 17248821469) (lf 17248821469)) (node (lf 3293443) (lf 909804098328018956) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569869) (lf 136347495530563) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393151111) (lf 117655261069358) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860028488) (lf 1044942872669577284) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3424567) (lf 8560172037099036901396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 1062970465587003428) (lf 2617368583)) (node (lf 1035927981061849222) (lf 138546787123216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981902380672499858) (lf 1117002666804346952) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 6936741458422261956616) (lf 16712130803) (lf 16712130803))) (node (node (lf 3154255887) (lf 963859940656201752) (lf 891810590539431986) (lf 3154255887)) (node (lf 65424633159703) (lf 900803493458673688) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 860280996711710732) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104127525053) (lf 909804095509135372) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 31337759301641) (lf 102265520652346) (lf 8707755023276515573828) (lf 31337759301641)) (node (lf 16980091067) (lf 927827292662120476) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 860285396771553322) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 882786895388770324) (lf 3408145) (lf 3408145))) (node (node (lf 121508719730829) (lf 1117010368419266646) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259970569) (lf 100060658925622) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 108859436556358) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 990873289667346452) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548869) (lf 3342667) (lf 846774590507466788) (lf 548869)) (node (lf 1269911) (lf 819738698689216528) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 1008908577555349562) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484331) (lf 129755190820972) (lf 16980484331) (lf 16980484331))) (node (node (lf 9740205143286557491204) (lf 10939662403) (lf 891803993469665318) (lf 9740205143286557491204)) (node (lf 1400973) (lf 6862891440528599253016) (lf 1400973) (lf 1400973)) (node (lf 7852499013) (lf 1117015860944044108) (lf 7852499013) (lf 7852499013)) (node (lf 8121032761) (lf 7453331357280361742344) (lf 8121032761) (lf 8121032761))) (node (node (lf 82814444134824463330082835) (lf 107212853313564) (lf 8117450199120411656248) (lf 82814444134824463330082835)) (node (lf 1405189058732695606) (lf 9150593950447406153752) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6510321693) (lf 860280997248581652) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 7453313345080875483148) (lf 2023663) (lf 2023663))) (node (node (lf 828750302635278472) (lf 113262784528448) (lf 8117513257211776352326) (lf 828750302635278472)) (node (lf 614467) (lf 900822184887795758) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1062954527366152242) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 765693308298412052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3318163) (lf 891816085010481188) (lf 1335435)) (node (lf 4362346513) (lf 85767007469584) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468941) (lf 1135009369001164858) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242088) (lf 6124985639985762959368) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 117658683621392) (lf 8560136020396645777450) (lf 5033517067)) (node (lf 11289920815357227327522) (lf 981868287690653720) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 794711) (lf 107764958093380) (lf 794711) (lf 794711)) (node (lf 16980599019) (lf 8117477194329896861704) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321931657363) (lf 109962102112302) (lf 990893080876646456) (lf 86321931657363)) (node (lf 32439015923739) (lf 7379517370382741323804) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944732) (lf 1062954525352886292) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 8117450174931155845132) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627467) (lf 109962102440008) (lf 8707908153360427843666) (lf 12550627467)) (node (lf 47834058006599) (lf 1008916274136809518) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 1044938474622804028) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 8707691946493453205524) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9463472261) (lf 3178861) (lf 1044943972181000228) (lf 9463472261)) (node (lf 160535408844834) (lf 1116992771199516688) (lf 160535408844834) (lf 160535408844834)) (node (lf 1687752) (lf 1135020364117164096) (lf 1687752) (lf 1687752)) (node (lf 16846315699) (lf 909801896485879816) (lf 16846315699) (lf 16846315699))) (node (node (lf 42333143932933) (lf 837759151089598488) (lf 8707709977384637136946) (lf 42333143932933)) (node (lf 12617973938) (lf 837753101091291160) (lf 12617973938) (lf 12617973938)) (node (lf 6510157849) (lf 945860934235734024) (lf 6510157849) (lf 6510157849)) (node (lf 68727329366077) (lf 6789068428839538032652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268893331) (lf 136352529055790) (lf 8560199080687033729084) (lf 10268893331)) (node (lf 35738222026781) (lf 900805692481929244) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 120952655151140) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 945832895347048460) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280076) (lf 963883583041880142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486430125394151096454) (lf 1117012562409111598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 107759924928580) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277113) (lf 8560181044298291658772) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 129750157590564) (lf 10134560903)) (node (lf 12416508041) (lf 109958679560208) (lf 12416508041) (lf 12416508041)) (node (lf 761939) (lf 9150548940839411433544) (lf 761939) (lf 761939)) (node (lf 16577880279) (lf 7453286321284087955464) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 1008913529116033048) (lf 8560235103986494619698) (lf 13892706443)) (node (lf 101717107957911) (lf 9150485864056349065240) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 882782499154460684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 76973598867468) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825410069) (lf 963877535123947578) (lf 8560199085085080240196) (lf 3825410069)) (node (lf 16980091037) (lf 9298122869240100470812) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 891817740988891178) (lf 1925315) (lf 1925315)) (node (lf 3391763) (lf 990873288056274964) (lf 3391763) (lf 3391763))) (node (node (lf 8117414157133615939724) (lf 119859854573658) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15638012103) (lf 1135007169977516086) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 1062960575552520266) (lf 16040943787) (lf 16040943787)) (node (lf 3522881) (lf 765703198936973348) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3359055) (lf 990889780730806308) (lf 548883)) (node (lf 1237135) (lf 83567984181264) (lf 1237135) (lf 1237135)) (node (lf 981897982089117834) (lf 900822185156345914) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 6567671468958578475016) (lf 7584211051) (lf 7584211051))) (node (node (lf 110511187370119) (lf 89620666875920) (lf 8560280133385698639910) (lf 110511187370119)) (node (lf 1941645) (lf 7600761203478323494936) (lf 1941645) (lf 1941645)) (node (lf 1761367) (lf 1135043453861691468) (lf 1761367) (lf 1761367)) (node (lf 136905708339384) (lf 846751504521461768) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14161191059) (lf 981891931620196380) (lf 8117459206319666413624) (lf 14161191059)) (node (lf 12416639129) (lf 9298275989428408090648) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 860290892853379092) (lf 8389369933) (lf 8389369933)) (node (lf 9445859000902036996286) (lf 828739305035202572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1946378251) (lf 119859854393408) (lf 8707908146763358076998) (lf 1946378251)) (node (lf 1663171) (lf 102262098051118) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 882806686598291512) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 7453286327881157722132) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 1044938474622779428) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 102258474074128) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339945998) (lf 1008916274136809536) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 6936642379230459625480) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624254603) (lf 123156241842192) (lf 882798993238163498) (lf 13624254603)) (node (lf 12550856883) (lf 1134990677302951960) (lf 12550856883) (lf 12550856883)) (node (lf 8120967255) (lf 666607518017028104) (lf 8120967255) (lf 8120967255)) (node (lf 16846315707) (lf 8117513223126915891208) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537345173) (lf 117660831105070) (lf 7305793462074738245692) (lf 10537345173)) (node (lf 94905178124558541550665754) (lf 837755297698627612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 122606955348004) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 113262784528460) (lf 1044956067614490716) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 113254932774958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 891820491177246788) (lf 1908841) (lf 1908841)) (node (lf 3457327) (lf 7453331363877431509012) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 1044946171204288548) (lf 13221601413)) (node (lf 1368103) (lf 102262098051088) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1135026961187029056) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 1062924286098178056) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887797112474035109892) (lf 83567380529176) (lf 7748515314347014651954) (lf 9887797112474035109892)) (node (lf 1499191) (lf 83567984508952) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 1044940126038065160) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 8559955859918876213260) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 107214598045750) (lf 8560280145480326545468) (lf 12282159251)) (node (lf 1423172670715281436) (lf 927827290380402716) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942187) (lf 129755190755364) (lf 942187) (lf 942187)) (node (lf 3227913) (lf 8707908114877520871436) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230805) (lf 1135020366734786638) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899528773) (lf 136347495825454) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129425608) (lf 945864779774967878) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506491) (lf 8707773011286746021908) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 7231952430489609371686) (lf 13355835527)) (node (lf 1908873) (lf 136347495530512) (lf 1908873) (lf 1908873)) (node (lf 6241804357) (lf 1008916275210747976) (lf 6241804357) (lf 6241804357)) (node (lf 16577650871) (lf 8707664918298619166728) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 1116976278525206552) (lf 8707908135768241799218) (lf 18143082815497)) (node (lf 135801968418967) (lf 981868287690899480) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510321755) (lf 909832137485139980) (lf 6510321755) (lf 6510321755)) (node (lf 1056879) (lf 7453232280287582666764) (lf 1056879) (lf 1056879))) (node (node (lf 84626873552489231146975240) (lf 1116994973108994106) (lf 8560235113882099269700) (lf 84626873552489231146975240)) (node (lf 516155) (lf 9298167905236374257692) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 1062954526829281322) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 6789149498030877360148) (lf 3375389) (lf 3375389))) (node (node (lf 270351) (lf 123158389456992) (lf 270351) (lf 270351)) (node (lf 128106595131529) (lf 900819988549009462) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 1044950569250971730) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 891803990382395428) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 891813885987192868) (lf 1204357)) (node (lf 1318945) (lf 1008889885857349648) (lf 1318945) (lf 1318945)) (node (lf 59928551710789) (lf 927843783054819386) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 7305541231908302716936) (lf 7449927727) (lf 7449927727))) (node (node (lf 13490004101) (lf 10939269136) (lf 7231925411090868355114) (lf 13490004101)) (node (lf 11142112669538808283150) (lf 9297861658262689251352) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211661586583) (lf 9150593984532266614870) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 8117450172732132589576) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 8117477220718175928376) (lf 14161240211)) (node (lf 136901614297241) (lf 85767007617052) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218715) (lf 891794096455729172) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067553) (lf 7748479264659274694668) (lf 8658067553) (lf 8658067553))) (node (node (lf 3959644171) (lf 13087146048) (lf 8707809069770579001418) (lf 3959644171)) (node (lf 97926681079912863791333380) (lf 5100797998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 945860937456959544) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 801722105317441556) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 909834881834975268) (lf 2483101701)) (node (lf 303139) (lf 117653515911184) (lf 303139) (lf 303139)) (node (lf 13893197967) (lf 113254932774976) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 7748299118475156291592) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 136350381572112) (lf 8560280135584721895466) (lf 13624369291)) (node (lf 16308986035) (lf 819738700165857304) (lf 16308986035) (lf 16308986035)) (node (lf 8120885273) (lf 860288693024784392) (lf 8120885273) (lf 8120885273)) (node (lf 2072701) (lf 8560280116893024223240) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 123156241842222) (lf 8560172059089269456956) (lf 1237015)) (node (lf 102816351084699) (lf 900805692213428252) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 107764957872164) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 7748542315054057996300) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477261) (lf 123158389325900) (lf 33537319477261) (lf 33537319477261)) (node (lf 113812943986823) (lf 7516815406) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044900) (lf 945863686705791044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195187) (lf 8707709960891962720276) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1044950569250865188) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 5100797968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 63227757748243) (lf 136347495825472) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896983) (lf 7305658325498614562824) (lf 7986896983) (lf 7986896983))) (node (node (lf 85771370446980) (lf 89620398833688) (lf 882803391284674610) (lf 85771370446980)) (node (lf 65424767508503) (lf 1008889885857677336) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003542139091) (lf 74774576095240) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 828739301008506892) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 100066497790006) (lf 1044938475428446268) (lf 14429905047)) (node (lf 1548475) (lf 85769423781916) (lf 1548475) (lf 1548475)) (node (lf 1990885) (lf 882810541465698342) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 765693303332306964) (lf 3244301) (lf 3244301))) (node (node (lf 121506840682637) (lf 1008923977362178134) (lf 121506840682637) (lf 121506840682637)) (node (lf 4899528713) (lf 7379535399074901999670) (lf 4899528713) (lf 4899528713)) (node (lf 7449960491) (lf 1044943972181205062) (lf 7449960491) (lf 7449960491)) (node (lf 3277117) (lf 8707809040083765051412) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 846767997195878438) (lf 7305658333200028598407)) (node (lf 10994520702000933650442) (lf 1008923970718318608) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5570600981) (lf 1135017065582559304) (lf 5570600981) (lf 5570600981)) (node (lf 8121147497) (lf 7305739390291907379208) (lf 8121147497) (lf 8121147497))) (node (node (lf 1224996691971768328) (lf 89620667023388) (lf 7453331383668640809016) (lf 1224996691971768328)) (node (lf 9076653869361651826838) (lf 1134990677303197720) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869901) (lf 1044912086343999500) (lf 6241869901) (lf 6241869901)) (node (lf 115457138689183988937637950) (lf 8560054939110678544396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88520954912905) (lf 109962102112320) (lf 8707854102468317904964) (lf 88520954912905)) (node (lf 1564855) (lf 837769590141796398) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 882803388063408178) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 7453232284685629177876) (lf 3522845) (lf 3522845))) (node (node (lf 188431) (lf 1135030264486920288) (lf 188431) (lf 188431)) (node (lf 50033081294923) (lf 1116992771199696950) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930661) (lf 1044956072647655516) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211591) (lf 828755793682972708) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3195211) (lf 1044928579017981988) (lf 90117)) (node (lf 1319063) (lf 1135043458626453624) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 900822184887844922) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314408012) (lf 1062977062656868447) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 40133852274697) (lf 10939293712) (lf 8707745999584586399782) (lf 40133852274697)) (node (lf 15771984011) (lf 1135043453861691408) (lf 15771984011) (lf 15771984011)) (node (lf 958533) (lf 1117010363385823308) (lf 958533) (lf 958533)) (node (lf 8121131065) (lf 828737106011947016) (lf 8121131065) (lf 8121131065))) (node (node (lf 3422740499) (lf 85767007526940) (lf 7305793459875714990136) (lf 3422740499)) (node (lf 66524279136281) (lf 9150548914451132366872) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605853) (lf 105013292859412) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056439) (lf 6936804511016068513804) (lf 2056439) (lf 2056439))) (node (node (lf 720660063086346376) (lf 5100822592) (lf 8560199086184591867974) (lf 720660063086346376)) (node (lf 11806492703664705568800) (lf 100063074762798) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 909832140035276850) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 6567806583544469602324) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335431) (lf 3391835) (lf 1062950674377408548) (lf 1335431)) (node (lf 2214797329) (lf 837755296490422288) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468997) (lf 9150566947541339553850) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946281) (lf 8707493781512778776584) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885787659) (lf 13086851088) (lf 8117396148228301717546) (lf 2885787659)) (node (lf 63225878470707) (lf 83567984361496) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951382) (lf 1117015860944175200) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255332411) (lf 8560181037701221892104) (lf 8255332411) (lf 8255332411))) (node (node (lf 15944596496389) (lf 10939269166) (lf 945857084602859576) (lf 15944596496389)) (node (lf 1531963) (lf 1116978477548290076) (lf 1531963) (lf 1531963)) (node (lf 123160135155868) (lf 990873288258060308) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657969249) (lf 7305793435686459179020) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 109962102145096) (lf 1044946172009840714) (lf 14698127515)) (node (lf 1026930679425286276) (lf 138546787123246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 882808887433527356) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 7748461254658811691028) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 107759924707364) (lf 2483200005)) (node (lf 1400995) (lf 100059853537296) (lf 1400995) (lf 1400995)) (node (lf 15101190345) (lf 136347495530560) (lf 15101190345) (lf 15101190345)) (node (lf 16577880275) (lf 846751500763168776) (lf 16577880275) (lf 16577880275))) (node (node (lf 42332338626571) (lf 89620398587928) (lf 828760195756130354) (lf 42332338626571)) (node (lf 12685041813) (lf 7379535382582227583000) (lf 12685041813) (lf 12685041813)) (node (lf 598041) (lf 891787499385962504) (lf 598041) (lf 598041)) (node (lf 70926889558077) (lf 1062924286635638792) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3691175955) (lf 7516741678) (lf 891816088097570876) (lf 3691175955)) (node (lf 9224227824150619963546) (lf 85769423683612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101304993) (lf 111057050353700) (lf 15101304993) (lf 15101304993)) (node (lf 3318163) (lf 8117513225325939146764) (lf 3318163) (lf 3318163))) (node (node (lf 85835946946058649289785356) (lf 136352529055820) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023044231) (lf 1117010363385823278) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915977) (lf 1062957277017636932) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473719) (lf 8707745989688981749780) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 120954064437284) (lf 2617434119)) (node (lf 1515687) (lf 109956263641104) (lf 1515687) (lf 1515687)) (node (lf 1089988771729391762) (lf 1135017065582264392) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 8117333079141820743688) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301739535) (lf 963877532842246168) (lf 8560199075189475590194) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 7896107267041817853976) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855771) (lf 860285394758287372) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606910172) (lf 990868890009763852) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1677910025) (lf 107214866481210) (lf 891820486144081988) (lf 1677910025)) (node (lf 139100906021021) (lf 9150512887853136592924) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 860288695306485802) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 891794094777729044) (lf 3457297) (lf 3457297))) (node (node (lf 6936696433977169445004) (lf 1135024766928781398) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7047028745) (lf 1008906378532094006) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 990902981514461258) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 8707908119275567382548) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 90119) (lf 3391821) (lf 882803388063301668) (lf 90119)) (node (lf 1269903) (lf 837753097467133968) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 102262098100282) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484325) (lf 129750157590623) (lf 16980484325) (lf 16980484325))) (node (node (lf 9740205143287027277830) (lf 138549404860483) (lf 8707773021182350671910) (lf 9740205143287027277830)) (node (lf 1941675) (lf 702645109048705048) (lf 1941675) (lf 1941675)) (node (lf 6241689621) (lf 1135030259721961548) (lf 6241689621) (lf 6241689621)) (node (lf 140754200477928) (lf 8117414143935113560072) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10134659219) (lf 927831143905607708) (lf 8560172056890246201400) (lf 10134659219)) (node (lf 1405189058262908952) (lf 9298167903037351002136) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68725987057741) (lf 801722101760671764) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023615) (lf 8117396131735627300876) (lf 2023615) (lf 2023615))) (node (node (lf 828750302635262088) (lf 117658683621440) (lf 8560235114981610897478) (lf 828750302635262088)) (node (lf 680003) (lf 102259682132014) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 97864320016434) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 6789203541226405904404) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3375457) (lf 909830483788398628) (lf 1597579)) (node (lf 6509830161) (lf 1008892084880637968) (lf 6509830161) (lf 6509830161)) (node (lf 12249052438445024641036) (lf 9298276008120105762874) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792662171752) (lf 6272559592575707807752) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9597722763) (lf 117660831105040) (lf 7305793452179133595690) (lf 9597722763)) (node (lf 11289920813158002606098) (lf 1008889885857529880) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 712777) (lf 860264503768612872) (lf 712777) (lf 712777)) (node (lf 16980599003) (lf 8560199052099731406856) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268876947) (lf 10939367470) (lf 8707908139066776682552) (lf 10268876947)) (node (lf 67623924949035) (lf 819740899189112860) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553499295900) (lf 1062930883168428052) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249050849) (lf 8560172032700990390284) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111115) (lf 109964249923656) (lf 1044950570056351826) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 109958679560238) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 1044940129527726140) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 828743703081713684) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 1062958370958917668) (lf 10000343173)) (node (lf 1315106069256880132) (lf 102258876825616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1835214) (lf 1117010363385823296) (lf 1835214) (lf 1835214)) (node (lf 16309182643) (lf 945830694041714696) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887580933094851559428) (lf 878304192119652376) (lf 846774594265645106) (lf 9887580933094851559428)) (node (lf 12349489300) (lf 9150422813661565763608) (lf 12349489300) (lf 12349489300)) (node (lf 8120967193) (lf 945830694914506760) (lf 8120967193) (lf 8120967193)) (node (lf 68727329235005) (lf 6936642381429482881036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10268893319) (lf 138549404860462) (lf 8707773033276978577468) (lf 10268893319)) (node (lf 68723839311931) (lf 900805694897848348) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 127556167467044) (lf 942181) (lf 942181)) (node (lf 3383707) (lf 8560280119092047478796) (lf 3383707) (lf 3383707))) (node (node (lf 85837127663780156267462668) (lf 113260637323342) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466154191170060422) (lf 123152819290158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 909835989198389318) (lf 16712016101) (lf 16712016101)) (node (lf 3359035) (lf 891794097865015316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 7231889380094826070054) (lf 11208302727)) (node (lf 15637733513) (lf 1117002666804314128) (lf 15637733513) (lf 15637733513)) (node (lf 680005) (lf 9298122893429356281928) (lf 680005) (lf 680005)) (node (lf 16577880247) (lf 7748434226463977652232) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 89620399128600) (lf 945853786067976242) (lf 13892706439)) (node (lf 135802102669491) (lf 9298059816646293913624) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 891817738975625228) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1139548160517701820) (lf 6789149493632830849036) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 31338296188937) (lf 1008908582051905594) (lf 8707773037675025088580) (lf 31338296188937)) (node (lf 16980091037) (lf 8265123215508996046876) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 909832139498405930) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 1044916484390027284) (lf 3277077) (lf 3277077))) (node (node (lf 8117414155484147122316) (lf 1117012567442522202) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512009) (lf 900819986133090358) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 111063493148746) (lf 16846250187) (lf 16846250187)) (node (lf 3547567) (lf 828753594659684388) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 97864319909924) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 927825091356721168) (lf 1564823) (lf 1564823)) (node (lf 1053955576127045770) (lf 900822187572265018) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 6789032397843495747592) (lf 7584211023) (lf 7584211023))) (node (node (lf 13490004103) (lf 107212852920336) (lf 8707908129171172032550) (lf 13490004103)) (node (lf 129754989936780) (lf 8264843990133075312664) (lf 129754989936780) (lf 129754989936780)) (node (lf 5839151175) (lf 1117005965339525198) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315186360) (lf 7305793433487435923464) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 8560181064089500958776) (lf 12013723795)) (node (lf 16711622839) (lf 837755296490569756) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 882810540257738772) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 7231970430594467725324) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 123156241842240) (lf 1044943972986585158) (lf 3959660571)) (node (lf 1728707) (lf 1116994970222805038) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 882810542673657912) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 7748434233061047418900) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1062952873400696868) (lf 1089541)) (node (lf 15100813465) (lf 4295344144) (lf 15100813465) (lf 15100813465)) (node (lf 12322920488879339913230) (lf 109958679560256) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990771) (lf 7231790284410349322248) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 123158389325840) (lf 891806192492920874) (lf 11476787339)) (node (lf 12282388627) (lf 6863008534118911098904) (lf 12282388627) (lf 12282388627)) (node (lf 6510272537) (lf 105012487553032) (lf 6510272537) (lf 6510272537)) (node (lf 16846250203) (lf 8560235080896750436360) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268876933) (lf 119857706909742) (lf 7453367414664683094076) (lf 10268876933)) (node (lf 94905178124558541550600218) (lf 8264979100320919928860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 105015306240036) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 8560181039900245147660) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 117660831105100) (lf 1062970466124005468) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 117653516156974) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642343) (lf 891820484734795844) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506479) (lf 7748479269057321205780) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 1062960569982205988) (lf 13221666949)) (node (lf 30239724199943) (lf 1116994970222805008) (lf 30239724199943) (lf 30239724199943)) (node (lf 6107619411) (lf 123152819290176) (lf 6107619411) (lf 6107619411)) (node (lf 2023543) (lf 74774575611912) (lf 2023543) (lf 2023543))) (node (node (lf 9887797112474236461060) (lf 107212584779800) (lf 8117450195821876772914) (lf 9887797112474236461060)) (node (lf 31339772796967) (lf 927825091357048856) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 1044909887320743944) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 8707529812508821061644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 107214598144054) (lf 8707854098070271393852) (lf 14429642899)) (node (lf 1423205656265465914) (lf 963856087936237596) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 106994141370981130044981282) (lf 129757338239012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 1044912087149379596) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 1135020368882270286) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 138546787516462) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 990900782491205702) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 909808496374530068) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 8707691956389057855526) (lf 11208417415)) (node (lf 127555698213000) (lf 138546787221520) (lf 127555698213000) (lf 127555698213000)) (node (lf 7852499027) (lf 9150593976835685220424) (lf 7852499027) (lf 7852499027)) (node (lf 9150697582724241866934) (lf 801715508247674888) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 1116999920173121560) (lf 1044932977870307378) (lf 1224988445433233416)) (node (lf 7010591510958326464662) (lf 1008889885857775640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 945860934504169484) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007727) (lf 8707610877302113878028) (lf 1007727) (lf 1007727))) (node (node (lf 84122774184073) (lf 1135009371618508858) (lf 8707809066472044118084) (lf 84122774184073)) (node (lf 516151) (lf 1116978477548830748) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 105014769909802) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 6936723450620822208532) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 1117015863829921888) (lf 221207) (lf 221207)) (node (lf 15638012041) (lf 9150485880549023481910) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 1062964973599031378) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 909818389160312868) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 909828284765110308) (lf 1335429)) (node (lf 2214830105) (lf 83570400100368) (lf 2214830105) (lf 2214830105)) (node (lf 42336231399437) (lf 1008908577555447866) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 7453115184498247565320) (lf 7449731119) (lf 7449731119))) (node (node (lf 13490135177) (lf 13086752784) (lf 801734199945347114) (lf 13490135177)) (node (lf 11142328850567594852366) (lf 819738698689396760) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 9298167937122211463254) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615723) (lf 8560172030501967134728) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161436819) (lf 1134996726765027356) (lf 8560199078488010473528) (lf 14161436819)) (node (lf 1515673) (lf 927827290380156956) (lf 1515673) (lf 1515673)) (node (lf 123709890977949) (lf 909832138022010900) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067521) (lf 8117414146134136815628) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 136350381572160) (lf 945866980207509578) (lf 6107389979)) (node (lf 125907571875973) (lf 117653516058670) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798631) (lf 1044940129259290680) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 6936804515414115024916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 945863679390810148) (lf 4630585349)) (node (lf 319523) (lf 123151745138704) (lf 319523) (lf 319523)) (node (lf 16040714439) (lf 117653516156992) (lf 16040714439) (lf 16040714439)) (node (lf 7986896947) (lf 8559955857719852957704) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 136352529055760) (lf 990885384295252010) (lf 13624500363)) (node (lf 133603213598867) (lf 8264961083723387158552) (lf 133603213598867) (lf 133603213598867)) (node (lf 794697) (lf 860290892048072712) (lf 794697) (lf 794697)) (node (lf 68727732084845) (lf 8707854069482969071624) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1677910035) (lf 123151745310766) (lf 8707746011679214305340) (lf 1677910035)) (node (lf 138001260109995) (lf 85767007764508) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 107758515421220) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 8117477196528920117260) (lf 3252619) (lf 3252619))) (node (node (lf 33537050976269) (lf 10939662412) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 136347495530542) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 945863680263340100) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227955) (lf 846758101591228436) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1543577607) (lf 3539313) (lf 1062964968028782628) (lf 1543577607)) (node (lf 12282290311) (lf 123151745286160) (lf 12282290311) (lf 12282290311)) (node (lf 120410953375891) (lf 138546787516480) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896951) (lf 8560036922513145774088) (lf 7986896951) (lf 7986896951))) (node (node (lf 1171471) (lf 83567984533528) (lf 7453376416366379712562) (lf 1171471)) (node (lf 30239992635415) (lf 83570400428056) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 860268902083624972) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067049149) (lf 846753699786424332) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7896026202252887867526) (lf 1116992774085738550) (lf 7453376426261984362564) (lf 7896026202252887867526)) (node (lf 12685107357) (lf 1116978477548535836) (lf 12685107357) (lf 12685107357)) (node (lf 1876163) (lf 945860936248999974) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 801722100888141844) (lf 3293453) (lf 3293453))) (node (node (lf 103914386137229) (lf 117658683834454) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259986953) (lf 837769591349788726) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266859) (lf 1062958376529264710) (lf 8255266859) (lf 8255266859)) (node (lf 3326269) (lf 945837293393559572) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1122313) (lf 3441023) (lf 7305793449980110340134) (lf 1122313)) (node (lf 10994736874783047434250) (lf 1117010363385823248) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7852417045) (lf 9298276015816687157320) (lf 7852417045) (lf 7852417045)) (node (lf 66528440295481) (lf 7453313342881852227592) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1204243) (lf 878304192388087836) (lf 8117414170323392626744) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9150512885654113337368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369947) (lf 1062954524816015372) (lf 8389369947) (lf 8389369947)) (node (lf 2105595) (lf 7231925394598193938444) (lf 2105595) (lf 2105595))) (node (node (lf 101715631349909) (lf 109955995164736) (lf 990899677946413124) (lf 101715631349909)) (node (lf 11806208975238779568160) (lf 100059853537326) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 882810542271004722) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 7748380189865518874644) (lf 3359007) (lf 3359007))) (node (node (lf 516111) (lf 136350381572208) (lf 516111) (lf 516111)) (node (lf 58829174317131) (lf 1135007169977614390) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722662989) (lf 1044956066809110620) (lf 62129722662989) (lf 62129722662989)) (node (lf 3227975) (lf 846770192460890148) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 1062942977795899428) (lf 155653)) (node (lf 1319055) (lf 702645106632753168) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 102259682181178) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788191944845590604) (lf 127556167565416) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9739988966106397196292) (lf 10939293760) (lf 882796794214907942) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 702645107840745496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 565269) (lf 1008926169741606988) (lf 565269) (lf 565269)) (node (lf 8658034793) (lf 7231970428395444469768) (lf 8658034793) (lf 8658034793))) (node (node (lf 3422773267) (lf 89620667269148) (lf 7453367412465659838520) (lf 3422773267)) (node (lf 66524816023577) (lf 9298122867041077215256) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321741) (lf 81370236092436) (lf 6510321741) (lf 6510321741)) (node (lf 2056431) (lf 7231952416195958210572) (lf 2056431) (lf 2056431))) (node (node (lf 828750302635278484) (lf 13086851136) (lf 8707773038774536716358) (lf 828750302635278484)) (node (lf 565315) (lf 1116992771199516718) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 945860937054306354) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 8117333085738890510356) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597575) (lf 3490139) (lf 101162854842404) (lf 1597575)) (node (lf 4362346521) (lf 85766202163216) (lf 4362346521) (lf 4362346521)) (node (lf 51132458639373) (lf 9298167921729048674362) (lf 51132458639373) (lf 51132458639373)) (node (lf 70926084186217) (lf 630578722407284744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033271307) (lf 113260637044752) (lf 8560118005998136262698) (lf 5033271307)) (node (lf 63225878437907) (lf 927825091356901400) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553853078) (lf 9298276029010826690656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 8707754990291166740488) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946361877) (lf 4496818222) (lf 8560280143281303289912) (lf 1946361877)) (node (lf 33539064487979) (lf 1134992876326207516) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 1044940126843371540) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969217) (lf 7453367388276404027404) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627475) (lf 109964249628744) (lf 1062960570519355466) (lf 12550627475)) (node (lf 125357547602052) (lf 109956263641134) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 891817742196850748) (lf 16040911047) (lf 16040911047)) (node (lf 3260715) (lf 8117396136133673811988) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 909835981346619428) (lf 4630683653)) (node (lf 1466531) (lf 900819985864507408) (lf 1466531) (lf 1466531)) (node (lf 15034073288) (lf 138546787221568) (lf 15034073288) (lf 15034073288)) (node (lf 16577880243) (lf 882780298319003656) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559941) (lf 819744752580083736) (lf 8117414167024857743410) (lf 15944059559941)) (node (lf 12685090965) (lf 837753098675372056) (lf 12685090965) (lf 12685090965)) (node (lf 991257) (lf 909832137216704520) (lf 991257) (lf 991257)) (node (lf 70926889492541) (lf 666609713080860684) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 5838659603) (lf 136347495284771) (lf 7748542341442337062972) (lf 5838659603)) (node (lf 9224227823600260169882) (lf 1116978477548437532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 115461539381284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 8560235083095773691916) (lf 3326211) (lf 3326211))) (node (node (lf 85837127537679366701088780) (lf 138549404860492) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489772093634) (lf 1135024762163740718) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016103) (lf 1062957271447494724) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 882786898610257940) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 1062977062656868388) (lf 4765048839)) (node (lf 1368201) (lf 981894675969933328) (lf 1368201) (lf 1368201)) (node (lf 1089990970752647314) (lf 8265105225299742343240) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 6936777487219280986120) (lf 16712130775) (lf 16712130775))) (node (node (lf 3154239499) (lf 981891931351760920) (lf 909824989048946738) (lf 3154239499)) (node (lf 93696104730989123407855638) (lf 8265042148516679974936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 860288693293219852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606910140) (lf 1044912086343516172) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 31337759285257) (lf 107214866579514) (lf 7748542345840383574084) (lf 31337759285257)) (node (lf 1548445) (lf 8265105201110486532124) (lf 1548445) (lf 1548445)) (node (lf 1892515) (lf 882810541734133802) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 909808493555646484) (lf 3490065) (lf 3490065))) (node (node (lf 8117288054694580748428) (lf 1008926176385433690) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13490512069) (lf 100063074844726) (lf 13490512069) (lf 13490512069)) (node (lf 15906726059) (lf 1044946177043005514) (lf 15906726059) (lf 15906726059)) (node (lf 3473729) (lf 1044916485195890708) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155655) (lf 3457357) (lf 909824986230177828) (lf 155655)) (node (lf 1564827) (lf 83567178874896) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 1116994970222854202) (lf 129207314768011) (lf 129207314768011)) (node (lf 138554371817700) (lf 5460866824533992112136) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9740205143287027277828) (lf 89620398407696) (lf 909818391979180070) (lf 9740205143287027277828)) (node (lf 1548429) (lf 7379400274593406222360) (lf 1548429) (lf 1548429)) (node (lf 7852498965) (lf 136347495825484) (lf 7852498965) (lf 7852498965)) (node (lf 1153058410315186360) (lf 8560136001704948105224) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10403094675) (lf 927848736091652124) (lf 8707746009480191049784) (lf 10403094675)) (node (lf 1405189058732695576) (lf 1116976278525575192) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 53332555702301) (lf 860285395295158292) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958111) (lf 8560117989505461846028) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 117660831105088) (lf 945864781184254022) (lf 1269787)) (node (lf 1614019) (lf 927843783054671918) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 105015306780722) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 7231925398996240449556) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3408225) (lf 945859281344233508) (lf 1335443)) (node (lf 6510092321) (lf 1116978477548142608) (lf 6510092321) (lf 6510092321)) (node (lf 12249124504285601103884) (lf 109956263641152) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723052) (lf 6567707497755597504520) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10403029131) (lf 119857706909712) (lf 7453367404769078444074) (lf 10403029131)) (node (lf 11289920815357025861650) (lf 83570400280600) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 991319) (lf 630578720997998600) (lf 991319) (lf 991319)) (node (lf 16980598971) (lf 8707773004689676255240) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 13086851118) (lf 1044936276405190712) (lf 10537312403)) (node (lf 67623924883483) (lf 9150404801462079504412) (lf 67623924883483) (lf 67623924883483)) (node (lf 794719) (lf 105013293514772) (lf 794719) (lf 794719)) (node (lf 17249018081) (lf 8707745985290935238668) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698373275) (lf 1117002671837872200) (lf 1062964968565866578) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 1117002666804314158) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 1062952873400983612) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 7231970434992514236436) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221568645) (lf 3342701) (lf 108859436351524) (lf 13221568645)) (node (lf 1315106069256880132) (lf 900822184887795728) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15034073288) (lf 1135024762163740736) (lf 15034073288) (lf 15034073288)) (node (lf 8121131123) (lf 990866690986508296) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887797105876965343236) (lf 83567178965016) (lf 7305793456577180106802) (lf 9887797105876965343236)) (node (lf 12617924756) (lf 9297996766251510611992) (lf 12617924756) (lf 12617924756)) (node (lf 8120770585) (lf 990896930509520904) (lf 8120770585) (lf 8120770585)) (node (lf 68726792364093) (lf 7231790286609372577804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282175639) (lf 837769597188259894) (lf 8560235109484052758588) (lf 12282175639)) (node (lf 68723570860061) (lf 9150485866255372320796) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 127550328922148) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 8707854071681992327180) (lf 3178761) (lf 3178761))) (node (node (lf 85837127663781805736230924) (lf 113262784806990) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489704943750) (lf 1117015860944044078) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 909835982755938374) (lf 15638241481) (lf 15638241481)) (node (lf 3391803) (lf 7748542319452104507412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 7231925408891845099558) (lf 13355786375)) (node (lf 1515657) (lf 1135017065582231568) (lf 1515657) (lf 1515657)) (node (lf 958547) (lf 981894677446475848) (lf 958547) (lf 958547)) (node (lf 16577781975) (lf 8117369107938839773192) (lf 16577781975) (lf 16577781975))) (node (node (lf 113259295359110) (lf 107212585173016) (lf 8560280139982768406578) (lf 113259295359110)) (node (lf 100617327796375) (lf 927825091357147160) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 891789698409218060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060608667254972) (lf 7231871351402665394188) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 2214797321) (lf 1008913531397734458) (lf 909834884653596740) (lf 2214797321)) (node (lf 1564735) (lf 9298140883638609985564) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 945860936517435434) (lf 1990851) (lf 1990851)) (node (lf 3293461) (lf 1062930883167944724) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615890572) (lf 1135026965952036954) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15638012101) (lf 7896107283534492270646) (lf 15638012101) (lf 15638012101)) (node (lf 16846250155) (lf 111058459811914) (lf 16846250155) (lf 16846250155)) (node (lf 3178821) (lf 846767993437601828) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 846777889042399268) (lf 1106053)) (node (lf 1564815) (lf 963853888912556048) (lf 1564815) (lf 1564815)) (node (lf 1053962173196812426) (lf 9150485882748046737466) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 6936606350433440595976) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268778629) (lf 100066497314832) (lf 1044926380800540710) (lf 10268778629)) (node (lf 25841409253391) (lf 702645112269930520) (lf 25841409253391) (lf 25841409253391)) (node (lf 7986667591) (lf 9298276019115222040654) (lf 7986667591) (lf 7986667591)) (node (lf 140754200363192) (lf 7453367386077380771848) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 14161207443) (lf 89620667564060) (lf 8707755016679445807160) (lf 14161207443)) (node (lf 12416639129) (lf 85766202310684) (lf 12416639129) (lf 12416639129)) (node (lf 8389369885) (lf 882786897200971796) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 7305757406889440149516) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 123158389325888) (lf 1062958371496099910) (lf 6107144219)) (node (lf 1613893) (lf 1135009369000722478) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 891817741928415288) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 8117369114535909539860) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3539297) (lf 103361878130724) (lf 872488965)) (node (lf 123156108116120) (lf 109955994992656) (lf 123156108116120) (lf 123156108116120)) (node (lf 13893198023) (lf 1117002666804314176) (lf 13893198023) (lf 13893198023)) (node (lf 8255348851) (lf 7305577260705321746440) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624270987) (lf 10939662352) (lf 8117513241818613563434) (lf 13624270987)) (node (lf 16308953267) (lf 819738699360550936) (lf 16308953267) (lf 16308953267)) (node (lf 8120885321) (lf 860280996443275272) (lf 8120885321) (lf 8120885321)) (node (lf 16846250171) (lf 8707809033486695284744) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 119859854393390) (lf 7748515319844572790844) (lf 10537312389)) (node (lf 103916399648923) (lf 837755300114546716) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843423) (lf 105015708942372) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 8707754992490189996044) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025421) (lf 119859854393420) (lf 1062977063193772136) (lf 33537051025421)) (node (lf 118211393167559) (lf 119852807847982) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 909834889686761540) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522863) (lf 8117414150532183326740) (lf 3522863) (lf 3522863)))) (node (node (node (lf 882786900221427845) (lf 3457393) (lf 111058459639844) (lf 882786900221427845)) (node (lf 10846928735012479320070) (lf 1135009369000722448) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7718232147) (lf 1117015860944044096) (lf 7718232147) (lf 7718232147)) (node (lf 8121147479) (lf 6936723444023752441864) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246859) (lf 900827138058944536) (lf 8560172053591711318066) (lf 10537246859)) (node (lf 31339772698647) (lf 963853888912883736) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 1062954524547579912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 666609718449569804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 927841589735833654) (lf 990895279899902012) (lf 12282159239)) (node (lf 1423205656064114716) (lf 981870486714155036) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892581) (lf 12818743332) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1062926485658894348) (lf 3326217) (lf 3326217))) (node (node (lf 88521223348365) (lf 981902379597906006) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 1135043453861691438) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 990900776048754758) (lf 7315742795) (lf 7315742795)) (node (lf 3178813) (lf 8117513229723985657876) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 7231970444888118886438) (lf 13355901063)) (node (lf 1400875) (lf 113257214492688) (lf 1400875) (lf 1400875)) (node (lf 6241804309) (lf 9298167929425630068808) (lf 6241804309) (lf 6241804309)) (node (lf 2039929) (lf 6936804508817045258248) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 1134996726496591896) (lf 1062947376379822130) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 83570400526360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 990896930777956364) (lf 68725987057755) (lf 68725987057755)) (node (lf 974959) (lf 747674511742386188) (lf 974959) (lf 974959))) (node (node (lf 101715094462613) (lf 1135014320964337722) (lf 945863681672626244) (lf 101715094462613)) (node (lf 516143) (lf 1134992876326748188) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 93466273767466) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 7231871355800711905300) (lf 3473693) (lf 3473693))) (node (node (lf 221199) (lf 1117015865977405536) (lf 221199) (lf 221199)) (node (lf 1044945627757707400) (lf 9298059833138968330294) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 115461539659858) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 1044926379994693668) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3227993) (lf 945857082320945188) (lf 1597573)) (node (lf 2214830097) (lf 1116976278524854288) (lf 2214830097) (lf 2214830097)) (node (lf 59929625469003) (lf 102262098198586) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 7748263089678137262088) (lf 16040943823) (lf 16040943823))) (node (node (lf 900803497552822404) (lf 109962102112272) (lf 6936804527508742930474) (lf 900803497552822404)) (node (lf 11142328850567594819598) (lf 837753097467314200) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 1117010363386036310) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 8707745983091911983112) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 8707773031077955321912) (lf 1220629)) (node (lf 2039993) (lf 963856087935991836) (lf 2039993) (lf 2039993)) (node (lf 139103053766813) (lf 909808494965243924) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 8560136003903971360780) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 136352529055808) (lf 8560280153176907939914) (lf 10537361555)) (node (lf 125357748953282) (lf 123151745286190) (lf 125357748953282) (lf 125357748953282)) (node (lf 6912794663) (lf 1062954527768805432) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 7231952420594004721684) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 990899676335603748) (lf 1409392645)) (node (lf 352291) (lf 7516569616) (lf 352291) (lf 352291)) (node (lf 13893165199) (lf 119852807848000) (lf 13893165199) (lf 13893165199)) (node (lf 8255332435) (lf 8707529810309797806088) (lf 8255332435) (lf 8255332435))) (node (node (lf 7453250302387237781643) (lf 138549404860432) (lf 1044928579823796266) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 819738702581776408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 991329) (lf 882810539452432392) (lf 991329) (lf 991329)) (node (lf 68727732084797) (lf 990866692597579784) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1677910023) (lf 123158389325870) (lf 882808888842813500) (lf 1677910023)) (node (lf 7010609527555859234970) (lf 927827290380304412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 108864469516324) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 8560199054298754662412) (lf 3260675) (lf 3260675))) (node (node (lf 51129237020685) (lf 13087146060) (lf 51129237020685) (lf 51129237020685)) (node (lf 118210990497927) (lf 1117005965339246638) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 990899676537126980) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3277107) (lf 7748515297854340235284) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 115456506216484) (lf 2617319431)) (node (lf 15503646887) (lf 7516717072) (lf 15503646887) (lf 15503646887)) (node (lf 133605092909203) (lf 1135043453861691456) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986798647) (lf 8707610875103090622472) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973579) (lf 107212584878104) (lf 7748524321546269409330) (lf 1140973579)) (node (lf 65424633258023) (lf 1116976278525181976) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 666609717040283660) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653533) (lf 882782497342259212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1253401) (lf 1116999922186387510) (lf 8117459212916736180292) (lf 1253401)) (node (lf 16980091067) (lf 1134992876326453276) (lf 16980091067) (lf 16980091067)) (node (lf 1876131) (lf 105014501474342) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 828743699055018004) (lf 3326221) (lf 3326221))) (node (node (lf 121506572181645) (lf 117660831318102) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047028805) (lf 9150422830154240180278) (lf 7047028805) (lf 7047028805)) (node (lf 7181262891) (lf 1062958370959122502) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 8560280123490093989908) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3473791) (lf 7453367402570055188518) (lf 13745036271623)) (node (lf 10994736881380117200906) (lf 1117015860944044048) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 761925) (lf 1117005965339246668) (lf 761925) (lf 761925)) (node (lf 70926621122665) (lf 8117396129536604045320) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1543675923) (lf 89620667170844) (lf 8560136028093227171896) (lf 1543675923)) (node (lf 1515577) (lf 9298086838244058185752) (lf 1515577) (lf 1515577)) (node (lf 6241869853) (lf 1062926485121916940) (lf 6241869853) (lf 6241869853)) (node (lf 2105591) (lf 8117369110137863028748) (lf 2105591) (lf 2105591))) (node (node (lf 101715094446217) (lf 109964249595968) (lf 8707908145663846449220) (lf 101715094446217)) (node (lf 11806492703664705601592) (lf 900819985864507438) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 882803389875388466) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 8560036929110215540756) (lf 3408159) (lf 3408159))) (node (node (lf 778255) (lf 136352529055856) (lf 778255) (lf 778255)) (node (lf 99740291233317385855918146) (lf 9150593966940080570422) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930637) (lf 1062970471157170268) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 882798990016725028) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 286725) (lf 3293515) (lf 93466273333284) (lf 286725)) (node (lf 1564833) (lf 83565970915344) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 927843783054721082) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358860) (lf 127551134302303) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9740205138888510980100) (lf 113260637044803) (lf 8707755006783841157158) (lf 9740205138888510980100)) (node (lf 1548459) (lf 6715317487938654404632) (lf 1548459) (lf 1548459)) (node (lf 958485) (lf 1135026961187029068) (lf 958485) (lf 958485)) (node (lf 70926621024313) (lf 7305757404690416893960) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5570453523) (lf 85767007789084) (lf 7748515317645549535288) (lf 5570453523)) (node (lf 1405158271937331224) (lf 1008889886931681304) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8389402717) (lf 860278798225293332) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 7305739392490930634764) (lf 2056383) (lf 2056383))) (node (node (lf 828746454143238280) (lf 113260637044800) (lf 909835984165224518) (lf 828746454143238280)) (node (lf 581699) (lf 102258876825646) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1044940128856637490) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 8560054943508725055508) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3539291) (lf 882808885621522468) (lf 1204363)) (node (lf 6509830169) (lf 900805692213133328) (lf 6509830169) (lf 6509830169)) (node (lf 59928551661581) (lf 1116994970223247418) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242088) (lf 666607514057605128) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885902347) (lf 113262784528400) (lf 8707691958588081111082) (lf 2885902347)) (node (lf 11289668611578869858322) (lf 963853888912736280) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 9076798001593970114710) (lf 1135043453861691504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 891787500795248648) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182728842672787832836) (lf 13086752814) (lf 8707854095871248138296) (lf 10182728842672787832836)) (node (lf 33539064422427) (lf 819740898383806492) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135030266232520860) (lf 1044916484390510612) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 7748515293456293724172) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111123) (lf 963880284506996808) (lf 990907374527807570) (lf 14698111123)) (node (lf 1630279) (lf 963880277192015918) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 945860937725395004) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 8560117993903508357140) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630814725) (lf 3342697) (lf 990900775847247908) (lf 4630814725)) (node (lf 160531180961796) (lf 100060658843664) (lf 160531180961796) (lf 160531180961796)) (node (lf 15034073288) (lf 113257214492736) (lf 15034073288) (lf 15034073288)) (node (lf 16846315731) (lf 891787497707962376) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 878301993096364056) (lf 8560136024794692288562) (lf 42333143965709)) (node (lf 103366442500244) (lf 7600896311467144855576) (lf 103366442500244) (lf 103366442500244)) (node (lf 8120967241) (lf 909801897895477256) (lf 8120967241) (lf 8120967241)) (node (lf 68727329366109) (lf 6124985642184786214924) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 136347495456814) (lf 8117477222917199183932) (lf 5838921751)) (node (lf 1548349) (lf 1134992876326354972) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 115455096930340) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8707809035685718540300) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 138551552344140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7896134315035445444742) (lf 1008926169741606958) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 107764958265412) (lf 15638257865) (lf 15638257865)) (node (lf 3211577) (lf 7748524305053594992660) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 127551134302244) (lf 9597689991)) (node (lf 1908903) (lf 1008916274136809488) (lf 1908903) (lf 1908903)) (node (lf 8929206034056095482002) (lf 963880278936961096) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 7231925392399170682888) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 1008895936929988632) (lf 8117513246216660074546) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 900803495874592792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 882810539720867852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606779068) (lf 1062926485121433612) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1677893641) (lf 927843788759089210) (lf 8117477227315245695044) (lf 1677893641)) (node (lf 2072765) (lf 9150548916650155622428) (lf 2072765) (lf 2072765)) (node (lf 1990891) (lf 882798991828877354) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 945837291111481364) (lf 3522833) (lf 3522833))) (node (node (lf 8117414157133615939732) (lf 119857707090010) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 110514274869385) (lf 1116992771199598646) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 1044946171204460618) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 1062930883705405460) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3490125) (lf 945853783786012708) (lf 155659)) (node (lf 1826971) (lf 900803493189845008) (lf 1826971) (lf 1826971)) (node (lf 1053962173398212802) (lf 1135009369000771642) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 630578717038575624) (lf 1957999) (lf 1957999))) (node (node (lf 10268778631) (lf 107212584452112) (lf 945847188998209574) (lf 10268778631)) (node (lf 1941693) (lf 702645109854011416) (lf 1941693) (lf 1941693)) (node (lf 7852302357) (lf 138546787516492) (lf 7852302357) (lf 7852302357)) (node (lf 140754200477880) (lf 8707709954294892953608) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12013707411) (lf 963877533110681628) (lf 882806689819557944) (lf 12013707411)) (node (lf 1515703) (lf 1134990677303492632) (lf 1515703) (lf 1515703)) (node (lf 68725987057693) (lf 801722103908155412) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 8707691942095406694412) (lf 1958079) (lf 1958079))) (node (node (lf 1946378259) (lf 119857706909760) (lf 8560280150977884684358) (lf 1946378259)) (node (lf 1630403) (lf 1008908577555300398) (lf 1630403) (lf 1630403)) (node (lf 129757943210180) (lf 860290895269298232) (lf 129757943210180) (lf 129757943210180)) (node (lf 3309861) (lf 7305712375291212873748) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3473761) (lf 990895278289027108) (lf 1597587)) (node (lf 10805813401) (lf 1134992876326060048) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 981894675969933376) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 6789068426640514777096) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476770955) (lf 119859854393360) (lf 7748515309948968140842) (lf 11476770955)) (node (lf 92487031319406406267060242) (lf 1116976278525034520) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 712729) (lf 860268901815189512) (lf 712729) (lf 712729)) (node (lf 16846315739) (lf 909801899304763400) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321931657349) (lf 113262784528430) (lf 1062950674914705464) (lf 86321931657349)) (node (lf 94902964506261946789871642) (lf 7379535384781250838556) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 105014769303588) (lf 778331) (lf 778331)) (node (lf 141304157634784) (lf 882782500563746828) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 8043618171440365453450) (lf 1135017070347386952) (lf 8707908158857985982556) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 1135017065582231598) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 105015977869372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440943) (lf 7305757411287486660628) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 990902974870536228) (lf 10000375941)) (node (lf 1315106069256880132) (lf 102259682131984) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1835208) (lf 1117012562409111616) (lf 1835208) (lf 1835208)) (node (lf 8389599349) (lf 1044909887320260616) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887797112474236461066) (lf 89620398735384) (lf 7453367409167124955186) (lf 9887797112474236461066)) (node (lf 12617973908) (lf 900803493190172696) (lf 12617973908) (lf 12617973908)) (node (lf 12691900407449786056728) (lf 990866691188293640) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 114852675792889672658419804) (lf 7453151215494289850380) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429659287) (lf 100066497396790) (lf 945859283626115132) (lf 14429659287)) (node (lf 68723839311901) (lf 9298059818845317169180) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 127558314950692) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 990868891620835340) (lf 3211529) (lf 3211529))) (node (node (lf 86322065875085) (lf 1117005970372755534) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 1135030259721961518) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 945864786217418822) (lf 16712016073) (lf 16712016073)) (node (lf 3473723) (lf 8560199058696801173524) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208351879) (lf 3473789) (lf 801732000922091558) (lf 11208351879)) (node (lf 1908921) (lf 7516815376) (lf 1908921) (lf 1908921)) (node (lf 679957) (lf 9298140907827865796680) (lf 679957) (lf 679957)) (node (lf 16577781943) (lf 8560090965708674318344) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 1116982327987077144) (lf 990889782341763122) (lf 9346855575561)) (node (lf 135801968418983) (lf 963853888912982040) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 909804095509356556) (lf 1810525) (lf 1810525)) (node (lf 1056891) (lf 7305658327697637818380) (lf 1056891) (lf 1056891))) (node (node (lf 3825410057) (lf 102265521045562) (lf 8117513256112264724548) (lf 3825410057)) (node (lf 532543) (lf 9150593952646429409308) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1044940128319766570) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 81371645378580) (lf 3424537) (lf 3424537))) (node (node (lf 270363) (lf 123156241973344) (lf 270363) (lf 270363)) (node (lf 13490495625) (lf 8265042165009354391606) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 1044950575089516626) (lf 15772246187) (lf 15772246187)) (node (lf 3195205) (lf 882796790993436708) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 882806686598234148) (lf 1138821)) (node (lf 8191210140627507527822) (lf 981868287690473488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132458688581) (lf 9298059835337991585850) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449960527) (lf 7231754255613330292744) (lf 7449960527) (lf 7449960527))) (node (node (lf 110511187370117) (lf 102265520603152) (lf 1062940779310055462) (lf 110511187370117)) (node (lf 61026049810471) (lf 9150287705672744402968) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 1008923971792142422) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 7748515291257270468616) (lf 2056315) (lf 2056315))) (node (node (lf 12013756563) (lf 107212853608476) (lf 891813889074315320) (lf 12013756563)) (node (lf 16711622839) (lf 900805692213280796) (lf 16711622839) (lf 16711622839)) (node (lf 68725718491165) (lf 891817739512496148) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 7453331359479384997900) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959644179) (lf 10939662400) (lf 8560235117180634153034) (lf 3959644179)) (node (lf 5167980613) (lf 109955995140142) (lf 5167980613) (lf 5167980613)) (node (lf 7047274567) (lf 909832140437930040) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 8560090972305744085012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 891820483057057828) (lf 1409359877)) (node (lf 1335331) (lf 5100650512) (lf 1335331) (lf 1335331)) (node (lf 16040714443) (lf 1135017065582231616) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 7453151213295266594824) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 13087146000) (lf 8560235099588448108586) (lf 11476885643)) (node (lf 12550824083) (lf 7379517368183718068248) (lf 12550824083) (lf 12550824083)) (node (lf 5839069209) (lf 860285394489851912) (lf 5839069209) (lf 5839069209)) (node (lf 16846119099) (lf 945830696323792904) (lf 16846119099) (lf 16846119099))) (node (node (lf 702645114753925252) (lf 123151745138723) (lf 8117450201319434911804) (lf 702645114753925252)) (node (lf 138001394393259) (lf 9150422815860589019164) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 105015977410596) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 891789699818504204) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 123156241842252) (lf 18143888187405) (lf 18143888187405)) (node (lf 127007486189767) (lf 123151745384494) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642313) (lf 909834883244310596) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 8560136008302017871892) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3482023) (lf 990907372917112868) (lf 1105927)) (node (lf 10847144907794593103878) (lf 109955995140112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7718264915) (lf 1135030259721961536) (lf 7718264915) (lf 7718264915)) (node (lf 8121147447) (lf 7231871349203642138632) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537246853) (lf 83567984271384) (lf 8707746006181656166450) (lf 10537246853)) (node (lf 65424767508519) (lf 981868287690801176) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 105012488208392) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 747674506507878412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642887) (lf 1008906383028650038) (lf 8707908141265799938108) (lf 14429642887)) (node (lf 1423205656265465884) (lf 1008892084881031196) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925349) (lf 7785406500) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 747678904554389524) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682645) (lf 1008923975214694486) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047028807) (lf 837769590544482358) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 1044943978019749958) (lf 7315742763) (lf 7315742763)) (node (lf 3244349) (lf 8560235087493820203028) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 7305757421183091310630) (lf 13356032135)) (node (lf 58827831894059) (lf 1135020364117164048) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852417093) (lf 1117002666804641864) (lf 7852417093) (lf 7852417093)) (node (lf 66528440393833) (lf 7231952413996934955016) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971784712) (lf 1135014318682636312) (lf 7231970454783723536440) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 1116976278525280280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 1044940126306500620) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 7231889365801174908940) (lf 909407) (lf 909407))) (node (node (lf 101715094462601) (lf 109955995140131) (lf 8560280149878373056580) (lf 101715094462601)) (node (lf 1564859) (lf 9298275991627431346204) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 860288695843356722) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 7305658332095684329492) (lf 3490077) (lf 3490077))) (node (node (lf 778267) (lf 1135030262339436640) (lf 778267) (lf 778267)) (node (lf 1663051) (lf 100063074943030) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 115456506323026) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162439) (lf 1062940778772611108) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3293529) (lf 990893079265738788) (lf 1138823)) (node (lf 4362346525) (lf 1134990677302771728) (lf 4362346525) (lf 4362346525)) (node (lf 51132458688525) (lf 1116994970222952506) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055))) (node (node (lf 1138699) (lf 109964249595920) (lf 7231952432688632627242) (lf 1138699)) (node (lf 1466419) (lf 83567179055128) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 9298276023513268551766) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 882780301540491272) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496403) (lf 102265520603182) (lf 909828287583830072) (lf 15944596496403)) (node (lf 16711622809) (lf 1008892084880785436) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218653) (lf 945860935041040404) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034785) (lf 8707709956493916209164) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 138549404860480) (lf 8707854105766852788298) (lf 10537361547)) (node (lf 109964384813188) (lf 7516717102) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040927463) (lf 105015709433912) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 7305739396888977145876) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 1044942872669356068) (lf 2483134469)) (node (lf 417827) (lf 136347495284752) (lf 417827) (lf 417827)) (node (lf 131405532717255) (lf 123151745384512) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332403) (lf 666607519426314248) (lf 8255332403) (lf 8255332403))) (node (node (lf 1155085) (lf 138551552344080) (lf 7231952437086679138354) (lf 1155085)) (node (lf 12685090995) (lf 9297978751853001097240) (lf 12685090995) (lf 12685090995)) (node (lf 794649) (lf 882780300131205128) (lf 794649) (lf 794649)) (node (lf 68727732019261) (lf 8707908112678497615880) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3691192343) (lf 7516569635) (lf 7453376421863937851452) (lf 3691192343)) (node (lf 9224227824150620029098) (lf 981870486714056732) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 108858027065380) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 8707773006888699510796) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 136350381572172) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 1135020364117164078) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044872) (lf 1044942878508122180) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3359031) (lf 8117450179329202356244) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3277173) (lf 1044956066809085988) (lf 4764803079)) (node (lf 15503515783) (lf 136347495432208) (lf 15503515783) (lf 15503515783)) (node (lf 1089990970954113218) (lf 109958679593032) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 747672312719130632) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973575) (lf 927848735823216664) (lf 8117459203021131530290) (lf 1140973575)) (node (lf 65424633258007) (lf 1134990677303099416) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733373595) (lf 105012755988492) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224522429) (lf 891789696731217932) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1677910037) (lf 1135007172595253302) (lf 8560181070686570725444) (lf 1677910037)) (node (lf 12685107357) (lf 7896134290838605381660) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 91267250511910) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 846758097832935444) (lf 3375377) (lf 3375377))) (node (node (lf 121508719730837) (lf 1117010366271782998) (lf 121508719730837) (lf 121508719730837)) (node (lf 4899512329) (lf 900819985864589366) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 108864469893190) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 8707854076080038838292) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13745036271621) (lf 3506559) (lf 7748515307749944885286) (lf 13745036271621)) (node (lf 12550758539) (lf 1135030259721961488) (lf 12550758539) (lf 12550758539)) (node (lf 958557) (lf 1008923970718318668) (lf 958557) (lf 958557)) (node (lf 8121131113) (lf 8560117987306438590472) (lf 8121131113) (lf 8121131113))) (node (node (lf 3422724115) (lf 107212853215260) (lf 8707709980683172020280) (lf 3422724115)) (node (lf 35737953558553) (lf 8265105198911463276568) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 105012756643852) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105583) (lf 8560090967907697573900) (lf 2105583) (lf 2105583))) (node (node (lf 101715631349897) (lf 5100797987) (lf 1044942873474957380) (lf 101715631349897)) (node (lf 96718788228421268288241696) (lf 100060658843694) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 1004410480989077554) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 8707610881700160389140) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614215221262) (lf 138549404860528) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 1116992771199991862) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408036) (lf 120954064461916) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 891806189405683748) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p33191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe435d87370f42482c6988d2f100d1e76826847f208d07ee01980d9015e07ec2ba885d0f3a1cce2cb92090fee1ccc420867f0b791e767ff828d241640a43cf88650f391aee7f48ff124161aec904485d87ca2c5a1cfc38d073d1eee01d80391ff91e7642e884124311bb601c803700661e7437691f51ed51bb63ce838d00661bb41d2838d007200cc2c587bb1a9e352c7fa91f7100f073c0ea80d5042e042c40346ed806600e41c680070dda0e848fc83e520911bb601c858b24021eea375c6eb0df61bb23cec039007640fc494879c900f090406c8031039e201a494c03b007200dc7b0807b0066001c81b838f07d209bc4948b171542075406a880da3b20622403c1d523791e761338fee8e8f0534188818080131d1c3ce40078012001c000859d04ae0ebc3cd87fd90521ff23dec08101c600e401a8ee923d615d401c80350076483476e47718df218bc43a874b90ee214239dc86510011aee80187a08cfb1ccc3fb4677800e00042cc82568ceb1fdc31ac8651081070e07080e303ea07c401d8039006a00dc0198009000e000c0d8920f0386036405780b10c6a19d42ee827b0f4e1d0c4038401080a14040e2842d0eea215c40646758522414a31ac2912009070e8f9920f0f7a06c4070808101c600e401980d9015e070c0fdc38d0066401c90587a10e6e1fe490491ff2099070e01c920f036200cc06c80af016207ec0e141fd9eb2482c3d087370ff248248ff8f6283f7175c2ea90008387483c0d8803301b202bc8f9838d0f7a038404080e30072001c00181c30e661e7c3fb827b2412481a0e1c1c30d921ef42ba80811082217490b867f0f79070e90781b10066036405787bd0cea038404081f503e200e401a803703861dc43a5887503fa175c90581fb0b2b21943cf41fd851a3fea0fdc007000607f434081fb10761cec3d1827b1ff2098c7f441fd90ba21042ba85bd0a9e164c2ca86bb0ca107ee42488410aea19dc0fd85ff0b76164c35d41fb8cee19f42ba81fd03f6002400386230b661be431a8552a3e7483c01d803923e6486e1489040a3e703843de920f007200ec0408ffda3e63ff4905879f0e66210442e9043243315d4364867f242f16f42a78650a42b1b34302520f807600e401a80331dba0e349078ee7242716341d252118ffa16f43a18844a41f00d401c803b1dba3ba43de85750102038c906c033241a1ccc33f920ea41b00e401a803b1dba0e3401987f724124832907c841071a16f42cb920d873e0f9476f520b800e000c2eb827aa15b175c2ea90aca413002400092058b2e0eba421c73710851ef607080e3007200cc8f587bd240a47d43dd5205836200cc8fb91f9240947de1c691eb007200cc0048007000615642c5858d20ca419c2eb827b01b21e9c01380b10e864144403840509a2119482cc46d20b11ef633a803b00723fbc133903e8e7f1cfc3de50038e6e1fe233ac1b101c20204071803b007200cc0048007000219d4801859904ae1e4c3cd87330e8621043fe83af23ee3ff41c680d9015e481e8ff8ffea3ef00ec01c803500663b7476f838d07ca0e8c2b985bd0cfe3ba2801c03b007200cc8f587bb23ea3ff61448ffc8f770a2480147b9871a0e8a3cac79510ce1ee233ac0e1010207f40fd80070006000433a859904ae1e4c3ca87330e6e21043d0827b0a92175c2ec85db0b7616f438e862d10a21d2c43a86790df119d6070808100661eec8f591f7240a47e401d8039000e000c00091f3052241042eb827b0f3e1e84399873710ba1e5412b85470a9e16442ce903707d2174433a8b97069e19448215205807600e4019903f24070e341d251f7807600e401b8007000600042ac855d0ae648042c5858923ee402c7b091f32082043c2eb86c904f61e7c3d087330e6e1f5442e879504aa095c168854f057a0b0419190170ca20c041a952018ab600ec01c8033000e000c000903f052241942eb827b0f421cdc3ca82570b3a41248ffc3e5073d47f68f687a6a3d700ec01c8035006647ac76e91f91dc947ee302880110ca21228f8c7170c5d47be43387948f77038404080e3007600e40198009000e000c00087bb04ae1e543cd87370e861e843fe8279075e0c948f791f123e647d62c591f88f7700e40038005000600042a6854f0b3a09ec3d087a30e6e1cec3ca87bb04aa0b4c8f791f5064a0ab28fcc38d07da0e828fbc58b208547d68f8828d04de40528f9c28d204d47c61469030a3df00ec01c8035006647ac76e8ee51dbe0e341f483a0a3db1d0c40351eb9dba162c77251e990ca1e4a8f3c7bb23cb21843d146c18b3216f235dc1fd03f61b0435d86f8a3c703e48f0c82f23bf215c3b151dd82a6055c01851db82aa054401851d98296052401851d78d56068c27451d581c203da1c0c36f07011d2630a87230a5e0384115853f105620bc3a5874910421d8c42a84d501ea108431651d381660a1282bc47f08da415a8e8c4bf097a12a458151cf88d211f488351cd840608240f45119a39a442420d9118a39b107c2129104a3972bdc64484b3190547260cf81a3082944768e4911d084e44128e4c421083644328e3c42722654716102820b03d1470e11c824aa3831c0437d827f068546fe03791bd80e6085a8ddc051074946e6235847d1fa946de8db91b9006a00e476251b9a36e389c01f8e0ca36f00dc01e80431c1d) (ReplayFast.packedGroup 6 0x4a39ec73d00251ce639c80128e6b1cd400947318e62004a127c2390afa093a94ac05324050cbe1b8832e86630dc4198433386e20cca269c52f09a510ce299843287ff0e241ff44038712100a1fec38907f946e624291b8a4270e34909527586ee49d21d1c38d0745497e29a925ea3770e348dd523b8a7248ea932c24324c949561bb92548b570e4c2d55293845648c2802c72720091fce2ee87f2a4370e4490d521d87224872233c64b08cd47de1c891f6a523160449443a186e20e82900c391240140061c39000874b01441d241ed871a07b20fec38d03f9475e28e91d6888314ec220528b872246ea272c53709c90e761c6839c88230e44208440f8722103a17ac37905e90be61bc82f885f70de417d445f8726117a1a2c37706890cfe1bb833e867b0ddc19e4261848209828e9c24323a511861c9846087970e3c1e544a78a72129a252c5390949128e29c84a285e70de417942f786f20bda15ec24505790a161218284879b0e3c1e643c9871e0f221e2c38f07890f1e1c783c688270e44209441587221052232c39308c9127e29c849e894314e425045458a6a1512276c53709d913a629b84e889cf14dc27344eb8a6e13aa8e4c39123914a1e1c7928aa5030c6494346bb8a721aea3cec3790f39218e02891f48edf218c3b7477d8efa07fa847d2811f02121484247c190c61f027bdcf7b211d4a3e1198188a51b01ac03b83f4a51701dc2d683cca513091435686a705794a1e1bc8667029a0bda8e0c1a923814a16236848709063ef2941c6ab0a3a1b9a231c39308c54a0624384831ee93dee9408f7b091e41fa940c47b08ee3dd293fc21f069249f60c981c6a4f7123c23d9170a4f3088441a81c70ef31fac3bc527783361a9422984d2a4eb1ab419f5273a3fe07121d1c04d07452bfe26284bd095a2bfa938c379029a0bca7a0c419084e3d02937cfc508de45d2231c64b08c549b60cf80d503c5423e7c0908f08f24212935c2330309118e08d8462a4d30fd421a83cca4cf2bdc0638a1ca4cb0e442f78570a4c714d4119872b0a890d061bb8340a4c308041048180a4bf08cc2a2525d8bae028c2a9827b107e1ea63ee87a8a4b74964117820903cd16ae08884648b4f16ac2d38710855708fc1555259845e060292bc3930222118a92ac6ad0681494e6218b5b0692307a928c39308c5493e2cb805f0b7a493604488450ea720a43a947ab8c5e1d2e3a587aa8c77038414e40098b3618ec16e855304b2002441f434386ee0d0a925c3770d5a0d0a924c1a103d1491e28f844ea48b15e42de5243847a028c13e524182de059c7644f3b9e76490479484191e99490679d9241082e3cb2920c41d1e773cfc79d84231e4948fe38186fb0d2548f638b86d2a477053c2515179883e106c8bc483b840208240c147f3847a02a413e47a390521fca3cbc201041206223b6c8290ed91d8e21184251c45196e11587230a5a18541ba80e1064620ac417887710ae1dec3d588750ec6215491c829d01ea03dc316862f04ea166402e80a3006a175c2ba827d0f4e1e8c41488610e8220ec3cb80130aa609640a1865b03fe1be40c68697068548e630a837501c20a6a91bc7170d3a17f427f86d50c5a48d6435886d10a548ce38d837ea46314b4391853e900f0354403806f006148be2be922d8072470a6a7c57d1a9d48ae2c085d7047a028c494827b245316543c35227a4121ca4388522582de059c7ce5223815209ea3dbc8650f6d062e0c585850b0246020c5d0410afa410a0c3c1870406062a233c11b08cd0b961b982e4a4431d3c3f7500586de401290fc03b073148760588410a437068c0cf8410a4331f7c90bc8770f554846296853f038a20b43b9c86d0ee5483e0a78188a41b1c8c2968613086618bc905c74b1021482635486a70ae1481e2f38620a40302c420951ff83ea03d28fcc6150c5d47de0588414a3e714748f5c36b0dd546f6296822d200a14fc826c7e7106320cc4185005845a0e0a1d0c6a503360cc20f6c053074107ae0f5820103d934c62a98d310c0909362bd824ca003167403283b09fff470c7fec0871ff31e243a7c8670e9d3fd602480d88d2b10bc22446918d2a1bf43484ff183f63fa63de878a9aa71b1c21486049a9f1b243024d319092219441b424984720922494c239007e093a42ec5d50c01212e2eb860090031b240fd47f9845e06123fbc3990c0a1fc63f887bd90c2212a3a1c7f30e861eee3c791c28f4307743cfc04f01b11e76338815905ed1e4e3c391c28ed7200443287ec8e6f200443287868497010411e858704951cce0bc8173042d0e962b6855907491bb62c2824e8d7719c40ac84a28cef1e34303c84f0ed5180e40088650ead07f602883a082170e4408541fb8c0e152430141c38baa1074302410b8bde02ec2094081821a042c10b400781b600cc071808101c2070c00381fd0d760e341d2803300721bb41c680370ae616346a98f6d1aa241a433f86771fee201c42e81fb20951bb614886ed23f24192376c58b0b1a419235dc1fd007600e490d46778b3219dc2de86358c6a1e4a0fec03b007200d401991eb1dba3b9c1c6858d07420f947748edf0aee1cca0fdc59724224822003c1c301c2020403f80e301b600e401b80330f7a1bb43dd838d000e0a240fe40078dda1eec01c81fb00660e348ff828903ba00cc3ce9209000e)) (q (ReplayFast.packedGroup 6 0x4ea6063821d03914e9e2d8934d07e94c4e0739312a74b053c0c153a3807216149d0c089273f3fe48e1539d835a1adc274539b8e5a1a3a9ccc72d27214aa69548382a72f064c9cac69f06614e4e1b0924aa72308c42a2538f8a2e4b261a692c8a71b132c2598c9ea717476c01882b305ed4e2615b8340a70f184c316538590aa1dd29c1c303270304fc32b82e6a6ff4dfc895868323694dfe33f8689225d4df625e84bb15d1467e0ac84a6a2cf3cec4329167084e467a9bdc4cb2395046608c8115042d4de61f79330a6ef06841ad81e2a6eb0ddc0d08216a6e706841a1537186660e049b7c7cd0fc14ce699c8398a6430d8c990536d8d4a4b1a9b5c1a124a94da611492390e4a485c3ef8382a6cf087438b80c702794c8e41b9322a3ff08743b2877723fd47868f080f4a6cb051c32f81ff0f8a0b92992d32501e94d8e02e8258a5ef088497b53618d3a1b529a4d349038d4d7e381866b0ce2495c274535d809602729adc15105e5205640a882ea6b305642525357829e12929aac0e301c22ef29a9c3930722139a9a8c77b10314d3e0a3865f24214d3603d80f6a5334a6407b534b8ef207229a4c7770fa14d1e3e687aca593064c34f92c903914d163bc86d2a687053c8de44d3832a134a9a0c8430aa54cfe0cb8330a67b03343ae87f4a67709f402e87a78e821e9a99cc5bd266f210c3f753358d6a0a041a1531186ee4c42999c04b244600c2998c04d073d4cbe2d483caa65b05340c2532b8346146c0f452fba5f610c2994c38103921cf63bb87e6827b17f497e413b827a04ec155873f0e794bce0c992f2a64f06740cf8030a5e70d349795325a3be1dfa991c8510c594c860d0924aa63f0e9c219474983361a943a4531da4724c6e13a82928dd31bf438186e8a6330a1414953178cd21c4298ac3f92627186c21853118d620d04987c6450e214c3630d829aa61716f4984c8430f114c1e02080d0a60b17b414253038d6a0d0a980c6ab0a321ba297fc7310f254bf6070861524094b061a792c0a5f74a6407a465d869a197297cc0e101e94bde28787190a7d3ffe1a78ffea5eb0874284904ca5e71a7c19952f18e364bbe1c086d525db217c3f04129825e04a401852eb810603da974c22d20994b9e116834720994b9630a92cca5c701441cf52cd8e4a4b32970c1f5259d4b7e3c887f4a5bb485c3af52db8d4a0fe426a52d9a3b60be296bc0e708653ffe10f850f2099212635b84ec8cbb1a7c0c983710a1e1c64110852d105620b43e5877310be0ccc19881c703921b543698fff0146175c31c80ff018e180442485950f6e1e1413d82ab0cba186441b52d5829a0bda953c613254d4b4e071843307b618ba968c0e1259f0e0495480f4a59b4ab4965d2a30c594b2636a87798ef221ca963c19b09a94b160a682f8a3ff47fc0e452c38b1a0e72960c71b07014afe0d184eaa57b184c21852bb8b5a0f2a95cc1950a064ade34e84d4a56b1f7443852b38b024ac694892af9fd21812318c125038d18ae31886f10c554ab610f92ab8e4a0e02954c7650fcd41363938381209a14fa953c0e308614a9642a862e8753184c1d48432a5471fa442d52a1832a1a7422984d2a53f14fc94ec83110b14a6e3b380f6a53320443af52978c360a7293bc0f70ece18ba937c69d09a549a642f883ea4bb08440c4524fa526478407b52338f521e0a911c06700d2085a90fc7410f01478e8f19292a42307fc41e520581ea18b43b3c76710b546f61da84a4a2f3038c07b47d38fa620d27ffc6d30afa1b5232dc3770cb5201e02788069aa7160c3c94881872249a243fc23d24b91fde1c287f68e9313cc3a440098476002243ec3db249d21ee110921090f300e47ff4877a50a49ba436c57d1aa521ae1b791bc90cf14bc93b4865884245e231dc3750c7521861b7923290af0e1490f48338bba488a414c38724091bb602186ec904b16148e1424d84720932153c23f054d091e11c824687070dbc1c1429b86ea0a6a13ec23d04f909ee11e827a880b0e2420247eb8452475229fc52d0a7d0eae1c383aa87630e1c1d842e786e60b9a12cc23b04b1095e11d825684ab08ec12a429d86ea0a7214cc375053110061c4840085c70dcc1714279847a09e2157c23f055d0ab611f82ac855308fc154437f86de0dfa1bec36f06f90dee1b7837a87330e141cc43ad870e0eb21d7c387075d0ece1c383b289ab14bc26a44318a6610c23bdc7eb0ef51fa63f587e88fa71fac3e947b58fd61ed23b3c7eb0ecd07fe41981fe8eef20cc3bb480f9066203a40bc833102d1f7641988248ecb20cc3b240138fba004a3edc7dd0fb51e463ee87908ebb1f743ae47558fba1d523a0c8290e81207e414881e8eb720a43ad485590ae215240ac85710291ec642b87b0821321b4084485f90da21aa411c86d1045202e436880a8f9b21b43e6483790ee20da3a2c8770e89208643b8820902321dc40847cb90ee1f2a3dfc8770f7d213e427885e8fb3213c3ec47c9909e1f22402c86110091f5e43087d68eb321843ac47c790ce1f1a3c2c8650f091cc643287308df321f437c487591021be241fc8790df120f643f86f8907321ec37c483790ea1be22a9c8390aa51e1641b85528f0720fc2a94781907a154a0ffc78303fd1dfe3c081fe8ef71e140ff47698efe07fa3a2c77b03fd04263b4810880271d1400947418e82) (ReplayFast.packedGroup 6 0x32dc6e3837706f209842b082bd021e4f64a0384550756373c23c8d1688ab37cc23c8d2887570ddc1bc82610ac20af408780270b22157c9ec83ab1a8a11e468143ab870a08e4023824d0f0e1e3c3c486230cfa1e8c421943b073216eca1985f7082633343c2842f08aa0eaa65bd4071af636046998d89008e09343118265196d5096a038df99bf236c41ed943c9bf3501c1e983e12871375ea0394251b7e1d0e6eb8d4b1c02011c1328cd107aa37e467b84270e8537e6a038dd707aa011c6fc8de508321d0e3a188569bf3501c6eb83d500be011c1bc8df9238600543c382610cfa50fa6fcc0b1280e375c1ea805f008e098c8e18d9b0f1e1d4c3d1808910ae059421180d91a4a07746fc543f8abe16449009437885e0ebaa1ac0a301995096a129435286e50f61328cbca86f50dc1328cd4a86f50eca199429287a175ca1b543da87650cc97d86330c823332a19c26519893336023940706f209946608cc907a6470c3c787a30732108c2138ccd286632aa97dc047070a50f411f8783a5f61e0aa1ed40706f216442cb826100d63302a1dc419008e501c8e1878f0f460e641e9943984ca3302a1bc265196950d6a12826519655096a039424a8471d0c1cc4da587c2011ca0394291ad2175c8e187870f1e1e343c485950f6e1d4c3d187d91086215c2138ceb284617f4131828d1b2a3694192835304fa002c007808905fe0a9aa11c3790b7617042c8826100ae131404447ed8076165c1ed805f08320e643f687f50fde19f43aa9422a867135c0588465082a00842af8260a86300ec2cb83db00be1ff43a9942f876212bc044462380760f6c3c787a310ae109c20c8622a85b00e43a152fb8f22470a311c59707b6017c3c3878f0f1219f43a988431052022404385bb0446038c31192faa85700e43c3824ca8530ddca13c5ef01760a12a12cdc71bbe355402383e10b2e017c8e187870f1e1e2433e87532847210ca10c3b10112361625c85bc99e7341ca03837706f233cc2aa85730aae15642c5858d04c2015c00f802100d60a1415e9421284a0f3c6c28ddf1c0a36346aa8e091ae60e1c2cb823f0072175c8e187870cfa1e141d88641092249446fa4d85879e0ddc1bc82bd050a508c6c08d331b0e35846c483870b2e08e401c85d723861e1c33e8785076218dc6c25423879e084c385823f0c7212949289427284611b46e754238cfe0ddc1428597283616f469794231081509e2368deea847165c1c39422a84b341c67983790aaa098400a839ea84719f43c288290bba175c21784131bd1508666b8cd5198233446598cb5196e175c1c38597047218e43c2878704914d069a085bca83f4c242dd541d8bae1e12a0dc3d90b2e16f442394198f22505e01c824ca6f7472c63f937b15dd50562ee8400a8272bdca05d40b17f1504601c80371a05503e00c9202a39712448e584b109722bcaa06c55f0825502e17f8303188533ce6798d06a61715ec985824ca7573fe40444d838972132c53c4d6d94f628742598a7c9ad715dc33f887c9a3f14cc07381fe9a1b28241808a0c99e7501c109837706f21c2c901839d002a005c00c803300a6013402882610abe15842c885c7050a35ac209842f094a49446868cdb08de33ca686c70b04261294928837706f20af49d583871ada34946578d031a12343468f857b00be08e4051810725fd35b61c392511ada028c6c1940b196535b6928846f1ad9502e1c383cf0146091c6c18787199219f424983aaa757345c2378dce9ad70ddc1bc82bd04261c2ca058d6b07120294a0693ab1b06375c6b48d3d1b0215ec11e85dd238612943c392510f0a19046e753ab87120ddc1bc82bd04261c2c6598cb519a232dc11c85dd0af612948e192510f0e4eac664540d87120ddc1bc82bd04261c2c6928d031a1234342bd82390bba12948e192510f0e347c9d5c6410f09360e02f837706f20af41e78d831a5e34cc11e80ff0e62059c3a680889b07017c1bb8379057a08e46c1867d0e620ec408080ff1b0b12449288d849b071e1c9d54d6b9a36372c6b58cc51a82360c1c3823d0146017c07f94092755502e67b8cdb19d6338c6788cab19be33841c3823f01fe017c054824d28131d043c7540786f250162d6807704c1500ea0186890d063812a01cd9b0cfe367aa00c379081e10442af93ff803e09829fec09d27f7007c06c53f98c024fde42693f58f2209229f9d2c127e31cf40e353ef82de02229f5c58b252935760528d5b8f1e1d6c0684d59886a042a683cd5b1aba341c9f592951ab14fb62cb83aaa7d73574683855924ae3564109870b00a60e7c1f284a4a3ef135c8fb53e980da0f2a9f3c0a90bba100a9f2c0a501a14f8e00c802701b135762438d5ca7c31e34427865096f72dec1818a9ea7bf01b404e46078c0e1e349d553dd87da0e729edc58b07394f661bb837927af046c32582bca7ab178c3064d5b9ab611b46ae53d3848e4f469e280cca79f000c002827d23ce0ab29e6c26f05912f9662c830317c94f2e05180d0a7930c949e3c5d724854f163ac878a9ab335642418d5ca7871c04385868aa7830f6c2cb805f07614efe04d8188a77b0f4c2cb9244a777168c1e553b987e2162c1d153b78c2a18b29dac3710d3e20da3dfc7bf0fbd4ece39292cf84524b3a9d8c7e910e94ebe22e84a6a61f192498753ad8d3e1b529d5c043048d))) (q (q (ReplayFast.packedGroup 6 0xbe2471c37b243218ea042d39f0109238647088e30ae1451e10f8229044a28124efc9df096627ca899d133084610648a35133a26e107489951d1a3a22c248e884af193153362f780bb0a3a1052969c61301c61f9c3f28765102e215496980f6a99718742b854c981c24784949486b8e4e21aaa63c0e30c2610caa62c0b909be1052a61c7290d15530618082ff1611503e2308559281d52fe31c82aaa97b51d4a5dc7fd0f1d507ea0f91c2a973015c13047558eaa1ffaa5bc03900ba4e828f1c22b23c5507611e8575283952d61ee9338a96700d443e54b180ba21e2a57c7b7055152b639d946ea9570f8442b54a988360f741cc549fa93e0e629a8d351086114ee29a853b0895529e2bd8928a94b01942ce83aea947014490947398e725286402946ea93f1fd43ae80d0a93b163494a549b8aae480aa4cc2f705f20ad4a4bc25d0ae14c36073930ca92b1c943098229292752441c1529d8e464a4c94e862ea9234a943f252eda5da1b4aa47d39f01195236088846088cf0e4c233548b8bc6103a994c72b0a3e4e42970c517018e087438b834f25c24ca2a44c6b7035a0d0aa43c34f069a2b02977c71b0d3a4bba95dc0772575521618a82f8a66f4cdc2dd4d8387ba15e49d14d6d9b0635b212bc06504ad18f631e86410661520e2d183c88f771d6c3dd54818d561392a3fc5e3082551f62f78414a8db014402680530066005c2c6839b0b1611bca365479814a1084066546da8da51e42368e3ea8f3155c2b9947928fa11b47b78fd30826470c21787870cfa51d421a8fcaa8fb51f42368fe6a8fb51f42368f6ea8fb470c3c3873b28f71a54a37547988da3b52a3bc59900ba095aa37c0a50baa51baa3ac59707b6017c1d754738b324d8aa38c59707b616f2a37c421080151b6237846d1fc951ae38186fd0dc951a605c80bb0685467e338919ea8cf155c2aa84350792007c20951fb814a175421091fb08011f5e8e183550fae1e2aa32c03f0072385aa2fc27f03520cf2a26c107055a517c8e153cfa79e152c12487870b2a1edca2653cf85524f3c39f878d048d1e96021832501fe09f43d285950e7e1e1c156854b2385518e8f78788a8bb135c2d5544d85520a9c2a8800f04f9512ea25944d28b951862c2863923860aaca2fc7b70f0d51761468ce6a89b512c146944ca8b7106467d5459a5821d143ef5457843e4ca2a2ac79128a7161c02391c2a8a3347c41e544da89a336aa27c4190baa1812a26c48f19fd512e6dc82cca8930b4c185544782ce0222a22c00f05594f7e02493dea8871fa41c154418e420e0aa1fc37706f22f6e5958be106922f6aa1ec43508911fb66aa87ed1a7150ee8f48256a8730d9416754338ac215642e853fd80924ff2a18c5890ba14f662eb8605069a1fca6dcd3d9286236e42368dc6a8634f646fa4a9b86020c1454d4df5890611ac6fa542f8bfa4812a16c06b04a209ca6cfc05d011136669ec8d9f08ee3662a12c251284301ec13954078bae21b2a00cfe90c014fd62cb83db00be50829dec4b907614e8e34485bca5bf4b7c12652fb8b0248b2922c5d70baa35bca148de4a46748cc01d803519cd48ce65e804119553386670942919e138262cb85ba995f010ca088cae9a0f05bc9d1406b9a0e099c0354df997be0c0c61a4df38ace0a126a2c0ff020234cc9ec8d449b9f077406c4db1814602946b294291b69361e2ee92330fe5354e70484891bf933ce3a9874280d733cc03583ab875615ec2bc8d38875736fc2c38d4a80d733cc68383ab00d636fc6c38d528ed31f043b44d8784c6341a6a9ce0508ee37bc9ec864d851e0b22311c55f0c1909a61f0924480d7341c6798cb90756354c134804723861e24421806b091e122423b826307c2501c1bc86230b22165c1308d171ba6373c00a805700424e8c9ec815d0592077c09b462387c2500c922406b875632e41bc806b280e33043c082630c4509a66838cf304d2361c8e142698f12210c683940719e636c42cb83790c9a16f41ed8cbd00d701ac13482610aaa157c2b0860d06ce36061678d81059119363268d068b73210c2dc4d539a0e33cca038df91aa5375e9fa88469aa7354c6798dc69b4b041c3984d87807250f26a9cd07280e377c6838cf31972165c02391c30f1e1d4c3c3867d1aa6099466b4d8186ee0de46b4c10f0579354e02f942e999b4edc3a5863a997334e42418d54996f10bc22547ed891e340a3c0c0470fda470a3a1c05f0111188e66b868119710596021816527410eae1d594070c4636c46df8d390b2e099465e83db0072470c3c488430b7a193634082631b25188e1d594070c9a18e43a186231a7a376c3c083e11b4a505c6e5878f08321e8c42b4781a80e376ca1d92fb2866175ca148d688c471d0c3118d51008e1e0466a82691b3a470c34087ed8f12210c9de4781808e0f4c2cb8639047e0e1402f942b285a19f43c28399075e122423b842f07f637f46f98de909ae5002311c7430c72188c1328cb30b2e08fc1c287ed1a8250a469785d728621e023a1d4070e8519361d5864d1b0e4f6423b8dee8c9b501c3268d8127b211dc6e7464d996e4f6432684771be519369ec862308ee3512311c04704720f4c2cb83852386354c3c787890f46210c1cc93bd0b76193422ac5f70f090eaea038dd71c0a50941d5806b1b8e377c66b8d551c1200ec31191c28757) (ReplayFast.packedGroup 6 0x55ac57284c1161156e63928382ab6f161ca1155b5897a2b62ad9c53f15b1561e180830515715586ac383052ac10b8e32b82e2ab63043c09b55af87aa3ccaad6d56b26fa2b62314c7250c5156ae2cc930aa9334a8c9555497861e4a84a4c4159861e4a840ac95192a9a525aad4c7250c5930961c7838d07e92cce612834b069e2cca612cc2506922dc23bcc69f03261de436a4b2d965a0bfc54b4c2b857a0b323e9d2f70fa64bca5fed4c117f92f7656582ff17b926764ce88f2966f30ac1a5834f166d30ae5bb8349185554cea9982ce98032c4417f8c00ab4f288c53051678412084405e91d89e77179c21b840e90cb3cec8b38865085210948b554eba9d6447aad2c06504b118c628a86309447288c512834d1495568e2fe93acab43080c2a252bf8a364afa87cd0f721fe106487c559f8f621f0aab1d5631889288e1a5834f14455676112821b1449566e2ef860cab330d641a155978c1615c2acac11b08c9564e28c86e2ab2304c492c558f823a0b2aa99c3592a65429e1b290a182620b3a686d0a1213e10648534a4986ca0b22521ca491a1a0c141818a429493297c50e82ff14910f061e08078aad71314ab54d6d82ba35b2ac6c3b900f14fee00a93faab170d9409681e2ab132a2c1808a8695672b041808ab2ab0f558418088c6933b267417f895c92b7266c17f895aab0b0d64158945ea9d70684a758340ab070ad41644c5784fe02f2604cb4118120d3462b550386962cc264bc111026d314e1a58b2e97ff540c6298bff160d314e26584b9192d2ffe2588b008e3f1c7c3908c52957b2af41808ada97cb2ffc5f25219a4324e2aaadc5312ab55606ac083dd07c63a12ac0d13907be3a32abfcae3095a2ba2581c4c3098212ac581557d8bd20a12abdc5a5078955ce2aa9572aaf317f49c7557798b62d0c1a68c0a97db050409f8becaa93554caa455758e421c9463b459f8b12167aab9c5570c41308e0ca8193184555b62bf94e88e1b1c3c382870d0dfe55b2ab8c0ad0156085aab7c015002e03b2ab6c5a704c1557e8ec955f0061496e11781310636496c0f38095011e06740cf8031048a0b1aab5c4bf098631caab4c027026d559e1218245131e53f44b0556582720beaab1c50318793c5e1ad82b91e2d5586469830312a1557e0958180aa970c44aa5555d8ac2159c310555b8caa4ed2aacc2b106814a86120824505e920fe29892a10d3a208e411883ea69314549cb834d03264d222cfc59f0ba1532e30f94caa9cb0ae41a04fd9a296539489d4fc39fb211ac7e15557863a4e6aaaac04f026d554e1c9838f093d554612283930c9615c2aa7c059010d553615a82f6aa970ad496a5549a3ba1292aa3cf611eca10647b655458c9e1b4aaa1c0ed042d55061108a24aa7f1a740ca86d30ef31de40e346d78e2a193c36b553d861e54e2a9dc51d257d54e6158879caa6f056417d5279a4f214faa9ac5970b791d5602f93c10eaa021aa99c2bd059554c615882ccaa5f13142618c76a9ef53dc63884cd19452ffe18282ff17fd54b61cb85131e5154ae10482faaa5304fca6a55278e9e1cd2a92c4eb09ca069c928442d872e144c21655238b2e4c2a36bc5110dad523e01c948eaa4344747878f0508323c22a8fc6cd0d9244a2a8ecebf1d561084710551b835a06942324ffd8072505c1ed805f1ff954660ac82f8a87750ec3c35517807200fc71155159d7e45f41ea91909b0b36148005423808e508a12bc59d04ad544e8d08f51083645f2a88c21f2a1f0d3c430550d90461f823ddc03f0f7650d2a85c03f0f76033aa84d5091d4a0f4474e550987be0f648b041cd8e6e100a0e5c1cb03de0732a83c0432385541638286ff0dc9540e6518b0d09663272a80c0830b75414e8208ee70836414aa7cd4f9161a12fc65154ff95ba12fc62a54fd835a0d12069c0d320a6410420b9060a443488404654fb88463b723dfc721044a1efaa7cc4c5097a2c1aa7bc4c9099631da9bec4bf26f953d632b813f242153ce20c8856a9e31e6c3fe9000a9df53bc72283d11c8d53be1ec83df206d538e2108430a707005ca7147bfa7061efc1bf54ed806e3912350c6a1080540e61ed83e122c1034e069903d083a40e2069c4190846413a067c0d30006033aa75c2c103c553a601d808729cf488442b4f1783420d02789cf1708323c4a770cee12072108476e4ee1884e106477054e588363c7aa71c01f013953868c091a508363d52a6cc06d07914cde99b8398900f0904403408580720212a5ac57929694fe62c093f8a89b1904a264d878712361a9b2c53126c91fde2bf87f6a99f19a4a6c48e38452238aa54c0412951333630a8ccc8f0315e43c052d184524b428e8c59f299d2bfe57f91d0a99308aca644d838b32360aa27c57f289d347e1ba8d1ea62b039c98a52db83364b6a97cc22925f14136115904ca54313f495054df8b0e537a90cc155243152160a69484a8cb011ca3253af8cd24eba9cbc34d272d4b0610f92c0a65708c499551d78466483a419c23d10651bb611c86ec8a6f14dc8eb54df808e0e62a55c5792955537605185d704f5536e26b8414a9b315bc2b691dd00620ef425253598ce24d62a6bc59f0b421c42a6ac65705c9205629f88150865534e013801903b203621e3c075078d5346104820303c9533e2ef85890ae14e7e2d283c880e301c410b521984b6)) (q (ReplayFast.packedGroup 6 0x32c1148b26861307fc3f3883d06122fa495585fe86131c6c38a8308837334e41bb81b91aca509c14582891b6a370c67385d50842160495886c91b8d06e60dc8325054d06e60dc82a79b7235ea0dccd3900d606e41538d9305a609242a493ce854f06e469c82a700725a2a153c2471a7106e669c806b0f0e1edc15381b91b250a9e16994af000a0a9a0dcc78706a215240dc43518f6e165413e800f2d060ab20dcc7870f6e1654035854d0aa217642ed85d7055a0aa4007810505ba09e414a8dc71b860a44673878910861e343ec8ca906ee0db4137831b063a09b46df8cbd2a025a441a88353181a2b040dc86c329e95406528950115915a463929322ad1f4f1cb46c5950f0e4a42b45c26d19795a2601e81bb01a15a1e2c0940125215a161a68c04ad0718e46e34fc39f8612142379172ad0308941148a18acff565c372567d8bae1812b3dc59905a616f442091e90f6e096400682aaa67b08f4051873090af4cf442b567989264f02b3bc58d27a959d602880d8a847161c1ef9422a83715eca0d543ba876470ab39c1a30462146c0f3567189f6219a269c4fd09a559be0709324acdb168c1e241a78356069ab23c0492c8d59ae0a79669845e060a9a5d34b0da559960d6884908c65992b33c1ad2ccb1adc1a0487390e61fa41c056638a2a49fab30c66523794d1628a93450c61349e2438d26834f069c0184d2388fe348ab2fc48308fe11b46de84d71b75597639e837eacb7012c64b4dc189063702b2cc20b09d921260d68848acaf1abc3598570aad3005cab456558b4219a42b85653ac86330a658c4871961348e2438d22aca301041ff876b0731593e299852f01521774202564d804204dab25c791252159262eb92ae87ff14cc29783feac8f02c401856458a6614bc2ea83fcac8714cc29893ec87ff02941ff5641822200c2b1fc67d278158f602f83acac7709c470356398b2a029c13e81970e6158de32082aa880717542015419a8321ffa989c0e7262552be1698247279e1e1c2a894aeac6b0de43338710a8fb02eca3e563380ee58ca8dfd1bf04c158ce2d683c8ac63191c3218710ac5f1094a55562d84360874508529781ce4a5ab15c6630cc215c23b3c7250fd61d9c8fc56298c2a18eaacbc6092b2d172611485c88633199c18c939aa4ef08a407187250c2649dab13c31925895896277886aa55351e4301946e8b934aa407b45c38b861722b11c4090881588613886908b931724904408d893201d41e5408b8cca1292000c08d0002022ab0fc35b26e558762c587b8ac3716a4388561990760792b0bc58d0f7158563968544ac2708a4af5561187c60f7c8bf560f84520e029e2d291278a4f2a969c2290e4a4b4c1c0560d8c2a0a743a5937cac171854316874b05394df638e937ca627186c98995fb0539582695480f48cef010c8e18677024d581e138826f030157ceaf9917eac0b184caf5560381c64ecab00c053073d57fe2f5840ea6e3172c2e292088f9b0d9c37547ad8e4a18543d6829b03e207d49b847ad8f5a485c3e687df066607bc95555fda61a4c4cafdc8170f654b2e39292cb06f957e611c805d2be3502412344d587f2184c38b85fd09fe1a7431388590fba205c26a843183ea10c2aedc10101fe43429c4c0bb284e4e240184c09967a301c1a68c4896eb0d2c5ba4b3396663022a54c5792951574e13f95f0ab7f161caed559d83ba574aaa6c5f32b7d552e111959c8e3f1c7438f553b8cd65532a94c3032a514b5e30d92d6aa3319acaa54f178d623c5a9d7c6ab2a754dae3389518a6a3054c9d7436386c64daa634c53326a104ee09f813a98cb319463984a918d14e7e21d939ea7a71b8416749df807e4f4a4ebc9d713be23ba4ebd5f911ce12e44eb55f9899612c44704c65897a3192afbcc41183a0d245ac55f593ba114c4f441af816e0ce408b81ae9fb70ed49ac487790ee4a14242846b1fb5484e0269212abe746ac23c8fe4abcb579476d55f183525662aead5f12baa3dbaaf8c477091e3d9a60dc349183518a631495b8a53f1c8c94f862cabd357a4adc55efab521c941129443a886216aaf6c2b124e918862d2843b0c4118a69518628abd757a49554e199c320f4c71055e9a54656a2a0ac0a92829579e2378481234d3f56243847f08da3f52ae7c01b2b9d5136192944cabcb409c20d902a9ff33fe412355e388d64172af0c58320cd577e16795b1059157762bd91b4abb715fc2bc9064abb315ec2c0858722f9575e31b86391cd538e6aeb8e331c7211dc71f55d7abae123c23c8eb6abaf3a7c23d8e96abab11e482e55d3809e325aae8d03b1ec211ec8214c65895a3192ae7c02d048a04dc166408580ba0212a60c3492981481e2c08878887f10fc90355cd88d6120c75b522190ae00ec91055cbab9646042369172ab9711ac24191acab93017c02e8eeeab8f017c02e9086ab2b192caca53d381464f4aae2c0431c65570e2c091c2ab83161c3dd55bf8afe062aadece8f22ae40cc89d92df80764b7ca5555bb95c213146304bfd96062ff2a48c72529224ab2adacc7706022fc2a60c19328ad2cb6a608b2caaff55fc6445589844a0c14adc54ffa9fe1314ada557f898a2bcaab5c4bf151d558608c8460a9830c14ac4537d8b6e18ba5fed57f098a12bc6344b09845a08944734abba9822ff41828aba933b55844ce4ae5a6fa) (q (ReplayFast.packedGroup 6 0x19e43b487c1065a20e2735c599274535fe86690bf10ff05bc3a1477d80ba4fba39ac16d079e109c08483eb07e6433486a85750b2e09b480590bf25224c249d144598b5a098c3ce826082db109c084842921a605b4222c543089d05b608484270842433c22c80b50172007c0088d7f0852434c10b816d219a10d49cf8f8d079212742af840f09ba1c442a0844482db0424213887f20da1df47338421219e116405c80b5002235fc10b81390176426439a8d7902da19fc86c416d870e017401a85d7047a15d443e947102da21042ca867d2c725374a3a8295052e31a243fc109084e1cd43be8e670842433c68590cd04c6402c85f868928351df639a8109084e10848678459017202d40088d7f042e21fc0a78f8d219a0f5c0bb90bf0d121df42ba85bd1cd6211a7c6c435078d21fe9c184588efb16642cb906d1a16433222cc449084e042421090cf0852434c39a887f20da1df484c80a30b3208ec2178435219a019422c838709ae536c2b385ab1f1a00f47c787ff262e004a7c7c3b30922117a22cc109084e21fc8368421219e10d48668065070e10bc21490d30e6a1df484c80a30b3208ec868900b007e4a443c3867d0e62507422c83b28efb3e3c2f794c50ef921fe08484270842433c68590cd04a21cd4132900b1cce4a443c787fd0b2e0e1c2ba8429084e04248698421219e00d402f9475278210bc989810b0822426426b823d014621fc86884590e811cd6213810921aa1cd4133906c9f1f17ac26e84149a1710d4b1947358212109c21090cf0e6a10e422447358212109c21490d30842433c39a90990bde51f4a6284dd0efb509c14383408e6b109c084842921a643543be8f8d007a342c8668449085e028c21090cf1f1e01942ce838704761cd480183af04e20f647334f8f886e576c26b95db01f600446bf844f0a823e0eb1884649a17042421390d5002235fc21490d30842433c21a9483003e01d420884df042e150c223477d884e042486a8421219e1df48368f831a16433421a9483003e1042687c0b508721042685c109084e343c8368429084e042486980111afe108486785411f063cec68590d109261124032859d085e0ecc3ff8e2d8f2204242138e2c9f070424213842921a6108486784d721a211242178435219a1674032849307661ffc735c7911c59343e084842720da10a48698421219e343c26b8e69a1a211b486c4e2da522402a687c23b084e042421490d30842433ca3e90990bae343c22290d9085e10d42be90cd0b3a019471690d128665172716d0cd070e18dc2a9849320060eca687c429084e0424869852303be14842f987291a1e1c0c3724d0f884e042421090cf0852434c6bf80111e76148439483910e2217ac20a802926e1342eb18945c8efb109c084826721a9051626e95fe82130514b0095a3028a04249ed8f968213051421084292bc21084ad181451f223e3cb008f5b0212403c7c941459f1e10841f683ef028a438c73490e5201a19fca0d414587de0fb4ad18e6b1f2e38b40848f9308da3e62084cf8f00be00d4ad184291f2a343c685838708a2135ca3e8f5b1f0608e405185d71ffa50aca0c873101e203bcb1c93c1028a04243be4e6b87de0fb47c783a7084210a40298e6b21de39b4876846d21ce04449018559202139ae02983ed252a1564a2e8e6b21d211b48794e6b87de3e3c735846d202639cc807d4192cf139ae8078e6b283619fc8754f8fab461084214968307ca3e3c86f90db252a1564870846d28ba4372b41cf9123ea58047c74f91ac023e428fad467086a1ee400a8017281a0f22874d1f521d1590621a83c8ab47108421495a30032009c90185572c82121c87294db21dd5906243846f21d5404692884912c82589cb419010ac83590480655a3ab461084214848708de43ac877962721c95906b2090daad07437cb20d419278133ce679878eab47568c21084290ace1564901839d002e121c23783e521ca0fb420a964121da135c87456418ace104c20a842f2c82135c8775641a01e4374a0c9474ac6f10bca3a55a3a6f2568ab13c4d708c957861ce9331073e155c7368e69002e51b4a6d8e6aab47121c73953bf8466053418a93beaa03199cb1354e58a1221aa3b4c13f0ed254a297ec21d018e4bf23d5c6150f5648e2a57c349255950be17f95e8a7bb064c1a681c8a79f162c9ee531781f61192958c5890c194a66b4693c89b9f013c0588dce8a7314e498b522ba61e0af27a4c717285d371e2ac860c865f064c1974dc397ca2c3207cc04b2c8103ce07981f101f136fe10483409b6b038c94c94c69b631ac4a724da18e2e568a6c9c20903c535ee90593149acb26144c0803091bb237446c80309a7309949b54d13820e58da673c57b049132f6ab9959a99533d443408f549583178c20a483d8b8a172c2b845ff8e060d022ecd595059115262c3857b22150d462bc95e0861311ac2418f48860f12b42628b0485670acc64184af15ed0ace25684c515dd0a9e2b4855b0c1906e62af85570ba1040e15982f28197026c0c3401186f20db40358ca91a7206e46d08287051a0a3c1b283671aca339c6e18db11b8e0a9c0088d93058a121c68940118bae4a443c3859504fa1e2c3de878d0f921e3c3ad87b724560a5414b8581007e175c194832b0c720b4c1558011001a040c00483090196087c10d83068197) (ReplayFast.packedGroup 6 0x120c79f519f871a0e4c43b515b895e23ca8a2cdbf1e2a0e4c89f44f78f8a36fc1c984f712d23c5489fc46b0906453a4b4c1b107220e4c25481c9069244fc4b644f7836213bc1c8839313b2072427b834912d244fe424852289ef0724393913f228a27540ca84f6a28b08841c88393109225a40c99278a27f0e341c9846f090a44d278cd1650926456a78ac38d071e0e4c89a8493226126761c783931e2a124c78c4949a7e2583a465c0c72991231e1c78391072644fc24991448f8b0e3c1c9919f288a54dc4ce88cb288a0e3c1c984a104220e44aa987090882273c104870309da27ac3298139118e0b943e2881713864c544a448cb9b7e232a767c4c511d1232eaa98653071e0e4c8cf94452a6e1284101899d0272231c17287c50fba08441c887090882082438184ed09de3b3c97f8529098a239447b88df25b6193c1fc94eb11954bfea9b84c5259300bc012802b003a23724aec3932a6e00bc1c6801d036204dc43b48c7871e0e4ca9b9445233e231c262895c9d9f0e3c1c984a104220e44aa987090882082438184ed027254dca22919f005e0094015801d1232239446388f311be0dcc25e88e9265223b446088dd111e184c0ca83f9043a038c6344919871e0e4c25082110722554c384844104121c0c2769537288a00bc00e84c5097e27ac4e789f5265204dc48c89c31176049406383f91d9d479e10f8195038d43ae34e871b0da5434605285dd04f943361c7839321d6124c8704f3f871a0e3c1c990d109264332734d36f272d36fe6df848308d60e341c98877058643aa6dfc38d072621dc161838d072639a2107c20f0e21268633382f4933347a426a4995820e0c9415691e70fe51dae3b5946e9323068419e498d847200fc05292fe930b0d2c0e44783847216042ea878292fb00ac00e80d892c70ac417a82f30e0636fa493c26104e523fe2bf94f2913718544964821a9ce02223a4c7030df61a3a279c7290d1d13562ce95a4839307244ca84d528562684015801d265203620e4d42b13420724677899109aa02fc4cc8927113600bc012802b003a53242798d648393135405f89991136249c27781c92992265226ac89b285626843a489951042135428f95d889ab2084a1589a10e922654395889b071e0e449648985018e0a3c47f84d5238a11044a8c7050dcd20864108749132a50ac4d09419132213e44c248218e9226540e4838d1e5213544c2844312f90726a1589a1283226442978999124e226c070837509de147c47f821d032a03d4992875f0ec23cfc90b88210ee6263491c81c910ce051c13a834712c657b44a847499332226c493948109de532444d942b13420e4c3a489910a6e57623a4c4d1124e266444d84ef252620ac90b923904ea14f4a1589a1130a148c3a4932112c557664c280c711fd52064cc942b134233bc96489910be613c4a4055bf81c208ac07a55a3845647868f0853eaaef185494f5481924e18548b5889aa857261435c8999054e17f41c683932b953cfe09c8f3e92fb0e5c4be54198a3233ba964c38d072221944c2516b84564a7a612c5cf18493cfe1c78393094133be1c883932901197632e92f693131454283891291a7031c9ee481385620b22238d14d22a211c489c44d5930a226c4c48999005600741c8839308921354409932911fe036446989910d56146427248d39136031c30980e3071e0e441c983f9032a50ac6778c6911a604e40a084a11319204e4c2898913320e341c889a1054e1c5c2fe8f3f27de204c4c883f922d53cfe4c2889b005600741c8839311fe036428b80c725923cfc4b183f92831204e4cc85fd0e2e226c4c480e327de264434e83f909fe4af4409885f09061b3a26ac38d071e087411188ff11a6026c1fa93290b62268426a899127df146c9f7554381c6106c21392bd24164e1aa9bc38f072653560a784a0a8db08ccb0a54458cca554a9d6c34d275950ae44d802b071a00741c8839324c6147c4c280d911fe3c961fc80c71e7211ac79251e3818e478aa0cc84913214fbe0d19352a2bb45dc74c83db22b94e26117813103cd4dc69b783a0a62f067409681e6a6134b8cb0081e4a0a717f494f4ee19dc2414a8fec51516ad43a62608c5489c31c442708f82a1cf1b7436c8710a1c710d4a3f50df887a55ba86ec5a90ce24fa262bc1a918ad13de11084f724f1436e700842719ed43561a593ac9bd3109c20d8de8a1a716a433293e88bbf177c2f08710a19f55c4aa1501186ca07aa614c66716eb1ca43494b35aaee2dd459a834f18512dd61a48b74a01f04b41b282cca01b509c1ac9388a0175764adf90410aea40fa7ddc4831f75054e0a984a29ffb441c236910e9f2f3f1423f8fbe9f2b12142418fe69f273f04243917e9f2330fc2588c3a88bb0e3c1dd8153094611742b84f8fa04219fc8124f8d81aa55a2716c325288a09f26bfd41523fa20ca6bcc39f28da0e7241cc14f0ed3199425147358c7259ea196c6712a6d05b626b9594821338b44238109084e1cd4733803502da0f3c80592910f1e1d4c19690d507d209bc6bf432d884e0424805873502da108486785b107ea356421a9099065a0bf4139928d08b24a1a196d2910f0e1654a6e93c70f1e1d4c8f485810212109c39a8e67006a05b41e78d791afa42fc131906d0b3201749b194b1052e0a542dd85bd011204fca6a80f10c4a))))) (q (q (q (ReplayFast.packedGroup 6 0xfe421892b680570d3493e40258c36514200ec025003a54dca22888e804b0e3c1c9801d0942080c06495530dfa1514377401d8192009400e946d0ac600bc4fc802b13e100be2b180c9004a0074a36802f122607241c6839319de279422984fd22de120c8d3402b8192009400e946d0ac6224c01783910726262438b831f005627943a484e48057158c0648025003a51b444f802f122607241c7839308a620fc24a9188803b07240178025019200ac00e8391072623542b482330a8a498c22186fb01b20a9c27288b7095a270a2b4c563114607222b1c4a9039300bc487802501920e441c987c513b208cc2a281c92c2a1c4c37d872b043e278427289e313aa0d3c28a864f2bce54fa2add1b91f7e11bc8b7402f930a0096064856d0ab615a42b18827004a23844ec802f273222fa017c025121e15a42b1855b0ada2384064802f071a00741c98137024a23068dc8fbf08d23ef2012c0c9005e007447688e911f6230409b872d088615141009353095e00bc012802b003a239446f88c711b923b647480c9273223ea46ac4ab095a26b2463c3910726114c1fc8901090a3f32064c0c9071a0e4c46381dd10ed231e4be80c8917f13144f048af9ffa120c2359122915719044ca48a7845e078c1048184911f12fc47948278a7a15b42ad85690ac623ec25f88e08ddf5114a9b8ecf13e913de19080ca81930e341c984f701921bbc413888f11f60a9c3708877118e25a40988912914712b44fa489f86ea24f244dc7250c5d224e30a893c911f12a427b46ef819225b427b40c989ee1bbc1538827117e1bbc27b888f113e0a9c41389c701920a7c45189bd11361c5c44989b50d3a14c427784ad0a5224644d592811392254c1a3865f24d248f2449c8930a620e441c9884927de2594484837103261a7c256821d13864a049a78952912703844964827871a0e3c1c9882711da2404210890d1e4d209e1c7839311ee22ac20d8f4709263cd2377c4f7111e227c064829f2652506422186ef219a209c45788a707f22442413c491018e0d9c44946ef8a6226f445189b5121226c444d821d032a114c25680e313864a044a98373028e1dfc3bd91df10aa209c26986ef071a0e3c9d3862e913f13dc44f84ab1349227e27b88d50956227a488c90107220e4c2298483233524362498f2292030e341c7839107263c62476c427083223b247bc38d071e0e4c8b9849322c1235627b89a7095624049948975135d223e44788c1895e12ac46a488f895e223a45fc375125922de45b890d139a24bc4e948b7918222bc45b88bf07f217f445548c191820fe445588ed018e245c2fe891c91db0e3c1c883931e62124c79c48c1922227b449a89e8911f110c0178025005600741c88393111e237446f88ed2652506446088e5018e114c1fc8f3891db009400e802f005623744768491071a0e4c47b82a7126217f409b8fc29233270c50182a713fa17f422188ab07f2273a474c4ad22b513de27b944511d24bfc4e148e989ee24641c78393094208241c895530e0613b4a9b944511d1246627b9537071a0e4c4ae8919054e26cc476899d11ed26cea2282a7071a0e4c2628a03133a27f248cd53726522464460495d92ba13da49ad367126924be4539367125d24661c78393094208241c895530e0613b448c852891d3148448c88e911e712f447944f78f8a276427b890f265226ca4d3c0c7219922ce1fc92bc8f8b15b42ad85690ac612fc25e84bb11c227844d3809b184903263e280c91166243c4dc89b393c60e341c989dd054e26744d94d93a29e11ac89e49b98ad2158c2ad856d2652276425f88e1130b04c48cf48b381921f146df8893116625b625489b891f712a425788e8916736fc3e280c911260e441c988c7116612a429089f9109226144b648b3872236fc06487c5112623ec9d7838d072612a425789e511d2114c0e489f11b2622cc78a842108323c9a78ac229127a1854af482fd214d364e1c683910726459479c8483262923ee254891291270e341c8839311f64ca4a0c8909122212ac22989010886224c48b890d03920fe439291652a863ce247dc38d07220e4c47d891d27de12ac4f689c7135e114c153844313a60fe48b28f39084e22aa47dc4ad095e23ec96489c312122726119831f0262364c93549ab871a0e4c098928491f7231c1c88393135614a442481c9069623ea4d5c93112eb0a9c1c68393095626744d54931a7de0e341c98443054e24c44ba89e9133b17f4ae54975871a0e4c1fc89cd08a617f47a3841b22e524c61c68391072622ac2fe95f51e72109c8b248ab871e0e441c9919909264612064c0c9095a22aa463c8c7133a106c78a48ab81921f1445584bd13b122ae1c68391072624c44f194191366275426089a7088622ac79289c8926324c44d940c98f8a032427b4931926222ac9b389dc917744d4236913c89ef26cc86680c71155032627b8dbf228a3cfc0e488bb069e0d240d88391072603244ba88490a510326255872d069213cc34887030dca433496d80c90b9e2692064c38d07220e4c0649315090640ec8b288250f0e165414590d1215d4c561c683910726466c20d9174a5b70e341c7846b08da124c8b150cd871a0e4c4f5c3091e4e11b479748bb83920d3c1c883931406506425589c313d626b42218453139e22ec1fc80c71e713cfe8cf82c1219a) (ReplayFast.packedGroup 6 0x132c4cd4795848a1bde18e82c88acb25ac45888e726d20c94a9444b383e6009499489ef048a0b240fb86f711d50cc60f9802526520cc4122824324ea07dc259896f13de23ac3cc85650def0c7426589fa896707cc012932906621bdc4c988cf099612cc4cd866529851bde1bf89110c2a1e644494565848a090c860832521490cc612293cc85cf1aac28c86e685bb1cac9804105a55604141bf42af9226253a0f9c24503e6573a0fbc24503e70c6c1644199a4e2233a0cbc961032623f2053c6152bd500961bf892305fa00944cf89ff117a18543928229033100964918025014e08a4112831b1119029e012871b12460bf412282430706029c34b86f30d3e0cfc4b78315112d029e491831b014d041630a8314814f009438d892305fa0e0c3ef837f014e065c082861505fa066618a8382820b23ac0828958832f0dfc1228241116a225430a832d121a244c45488972ab622e2053c0250e36248c17e8383014e1f9c1bf81970332223409f8d1f114a0c7445c84cd113a132c22188b083330e0c18a837f01c20e0c3f3837511d604fc0ff8d1f0a5a272c4f785c90886020c4d4419786fe0dd437b8615116a23ac070813f03fd029e3f187c1004a248c13682fd06fe091412181f3031a0cf405386f50c2a25bc44488eb0696065c0cc810512b20b9c14b8ffb122e3982082c24504820cb448989db097227ea053c2450486063419e81f703ea1f7c90b80250e36248c137826d06fe0dd414e829b106e166c05382dd0cbe195432c82af020a15941948e6526c6518c1984565929a244c4b84105848a390c80493630f2a0412157c34b061e2532082c329020a0aba198c039048d0b76454831513b5029e3ef921703ea0dfc14d80a7053a0914121818d067a0b7444188970696065c1949009122e399216ec24504820cb43ef921703ea0dfc14e83750e3607dc41b859b0486063419e831512b225bc475865705ba0d2c8048e65218e00e4041930a862b1f9442a87e70eca0dfc12195a90aca4be2012c92306fe09141218899132e18544968025031a0cf44b08193033623f44c7833105264cac2f988f2804b248c49689970e2e0dfc30a889901c224ac1ba8245048200944a7832d12260c544c5899b119e14c432a814124210096491892d132e1c5c1bf861511320384495837506360c74467899b027e195ca7a80250a5a261c4c98443099a25e2497c855276d24b644c82230636233a495c6970d3a1a7cab34923848a0b2248fc7df242e1f9c1ba80e1045218ec17081fe923b1c6cb0792c11121246617f830111dd23ce479899286631c5c1bf80bf027a2602004c33100120cca48bc0392bf1244e1228241062e2682488cb091326089c467490f80824f2a486c2450482090c19f833d0e0654aa484c5f3052515962f98277817e0a4a004c27700110c4e2b782450aba15ac1208565065a2424188831313ad24261228241065a15bc2ae856b0aca49c44d089d68117053c045490190aa477c120861322f218bc03d85b104e523ee19582db05ba4842259c993119e12cc4c548f981c6172247bc50925d123ce283929e91db141c97448e9845256e2461c3492599218695f851b0df64e421fcc69f09fe0fe4963473f8e7e242c48d88fd0bfa1e6e11496048e7f031c10e873f0c26038cb018f49133d1cfe4e892e1130d0fee1a5960e86ff0fec1bf88f90e7e4ca449c473f92460dfc47c83fb06d61e6439f886a8f33091417e82c88e7f0fec1bf88f906d624ac28284f9127224cc395928286ff0fec0b5891f124625043928245043e0d241b382cd0592047417e837f0fce1ddc93f84ef07f6248c49586170a0224e4499872b0d561b9a1fdc94b12460fec47c834f043e091439f950f0fce1ddc3cc82cd023a1e6c48f83451266140c8f3479b924649fc28b892a8f33252c1fd88f90e7e0d6448f87990f360c6c461479b9246087ca8787e70eee0d3c0c986308f33248c10f950f0fce1ddc12282cb023a598a39fc3fb11f2252c12282fd05920b2c1ac891f03260474491834f043e14549f943fb848a0fec17e8a4887f70fec4a546d58a0e41321fdc73f123e1a7c491834b12821c94122836507f60b3409888c3044a21843f0885f0daa1444495473f848a090c1af89908c2f143497443fb8bfa24aa1a2c1ad068905ae122824306ba49d20b0c7210b91021e31c83d50b3a160c01d838500ba08ec16984d50f361e648f787fd0ea61e8c39f8553294a1d0c0438399297e0aa430b83fb01c605ac0b0819718d12396309889291c302c43cf48dfa576437496248dd8b3215ec2de437d8e364bb41be48d581b21e7c02493a48c83575c73986411d6d231e01d87f6917f120c236916e916f11fc23e846922e922ce27e85150a123282451c221043e087452d4345848a090c35b8344913f087c10e889889cf13b427386ab0a55224e3929492911f141443548678c2a35ecad448278c2a209a3e3c7c70f1120fe2fe960a86b70d6c409482784a20a72411c36f032a51622b1c6fd0ac51f161ae88128ddf00ec410469b8d361a642a9456d8c264df22b4d1191e15158e38186e6892b53847a0916d08423cba012c5330049114e899914b2276105c8a94431879e113a1c9d52701110e4632a882310cd0e3e11295b8871b3ca47a184771e9d0a9e33a94708393038c45940c98636429a017c8170fba)) (q (ReplayFast.packedGroup 6 0xa400d89b706ca24147ff8d6482730d14004834706fe04e44dd8365122a265c063871b25a104e61bf861500120d1c01680230052090400d8139104624146b289a3043a524495585b10b6e1f9c4df8765063a50843f5482386fe1854004834726ce17f4b0988fc868b00241a3837f114222d430a87170bfa48dc31688ad10a60d1442f88971b42145c1b288908ad700241a383650ad6245239fc50b25d118c638b85fd276d0fe63928009068e0dfc06392d0865b199434742fb8212592494842e18d3a140c1be42df86fe1854004834713ee17f4b098992854303844a942378a06255a0ccc21d0a2e234a0cbc50d1195039e0cc819707f2039c004834702721cfc482419981ce00240cc836b121506661bf819701c20fe4073861500120d1c47b88fd0e4a584c9d9960f0fce205c95384211209065e073889102730d9400440e786fe0fe430a891d032e229444b8861117a1c5c0c9837f01ce14cc0048347048a090444f889907021f9c3ef8d1f242e4ed409c829d0ca60b8417d8894832f00241b383f9123a06c411b8961133e261c0cb85330e2e1a7c10e837f01c218541ba82a1119e0c6c48081990f9e1dfc37c82df272d0a86299837f01c218541ba82a1129e18c409f899b0efe0c7448042a18a660dfc0708375048a0904196830f131624040a0877e846f00240d883f9068e0dfc39f80e10c2a08dc12094910e4a584c9d9960f0b6215d406080c50fce1f7c3b292170f961fac91c829d00f601742eb859904e60c74187831b1116208c443896712aa4e5c15082a3243d208e1bf80e10c2a1c9400483472c1e1f7c90b829d0fce1d943f5805d2472205c9d980c50182584c10e82370a664b4c95394c70712208c0c9818f0f4e4f1a411c37f01c200241a3960f0fbe485c14e87e706ea07fc47a88c91046231247ac13f028216fa445c21d06fe038411b897313a2222c6988a0112be23d40c985330d4618c248ec3590011208e48f93b487f30fe44118915132e27bc47b89ff00120d1c47648f786d60022411c3f913de00241a388f7132d15ae28792e9132d0fe61fc89cb10c227fc48a837f0c3614cc2b589e7068a25bc34f8193132e22d448a821d06fe186c2998009068e0dd412282410e3624743f387df1a3e20dc09c8653123e0bec4ac456b916a245410e837f01c200241a383750aba15ac0ca869d132e1c6c48e88230fbe04e441b8653123e23bc4ac486186ce00221fcc56b005200241b5841306be22d44e589bb12de27fc4cb83fb0fce1f7443083f913cd060e444818280e301d4038497d818e47fa4bcc1ad0d6e0d64aac4975835a1adc9ce8463068125c6285923092db452420e915092d708bc93081e292d303ac018496586224cb24aec369034614749c4435d86ba24b4a35495b81ae03543674957832a49bca86951092a708ac927494da402155c945494b808e4eaca2949418d561b9249ec2392be124e62859052926b088c04185c1a5364df22dfd4f109a9151e2e085470b7d24ce01b944692631694b0d401d803a4032496c01d2b2d03e600e80f8907b007441e492b803a591a491c01d2cfd246600e9656922f0074b2a41a7803a069a489c01d264d170e00e85c292230074b15490d803a4b62406c01d101923ce00e916691df0074a4b4159803a0562475c01d2431239e00e955e917f007492d48b9803a532a458c01d23a122a600e938a82530074094489d803a4cca403c01d100d226e00e922691270074904488d803a476a444c01d23b11b3e00e91dc806300740184571803a15c2017c4ff0c2617f438b869d005e21c436748858842109c83e4199848a09040cc894e841f0914120831124e10836106820e827b1c5c09e488384520e0a1fdc71b07f51efe23f88be8f331c6c86a47958c2a226a22cc07708b11de620d965086a3161c1a84755845a5a020a8c0b12ce9040e0a881028dd30f948fa463186e653d22fdc34d0ef108861109278827708fc09d4565843618c2195c3db0ea90c5611e8d8686270dcc9b242db890e579a157c19d2b1507de075958c83e71984aab410585fe1efa012d2510a6d00260fb800911322284189810511610026004802513760c4c0fb89ef020b14149744025845207dc082400983e600944cb800904564ca44c9400986fe1854121898100120a4c2f983131326141494f400993020dfc0708025017e0a4407a875f0f960abc2fd82db001214b4297899305ba263a16dc56503ee07cc01282450742263c28e82dd218a14144c9400986fe185490b863b24721f2c44280e10aca07dc1ba832906561d1403182db0012253c41b83150e46264a157c37f0c2a038407a875f242e18ec91c856503ee0dd41228dad21924814194871d0e8a266c16d82ae8acb090c122802524ea159405f837f112e03840fb896f276625822b2c2450486009493a889703ee0dfc14985f312de1854b0989608967435c0848efa866308a43af91df242e1f9431d86f107050c561bf80e103e600941ba82450482147c374956526490c4e0f99329004907de19881f3004a4ca41bf84b30c2a07dc48887950f32159445c88ef13e60c54802831312b515963ca81f703e600949948245048649d444489192b721f8c3e088830aca0dfa444c1f703e6009499488830626255a441c88309962232441c37f0c2a0c5434490048f331e540fb8993119e) (ReplayFast.packedGroup 6 0x433e11e9638a19b08bcb0c48a9a54222a2864cc430c9e31127cbc51116e10aee01881a50575370e23e8dc293fb27f47cb50c5a7ae0a04aa84f919f22310a6e1c4831b85430617b92a11119122e23a848b22e942be5c38ba3069a2c5283ed25709d92436950890ca0a731ec5758305186d2afe1ec910295770c141808abe93ef2aec4fb503986ce275a15dc00905760d0a806c117042d37f615c833e99eb33d4211842519f533d66fe842719e9402609581849ffb0adc19e4ffb8e42234a7e6c73d03953f0eabe801f0e190d0625d84bd18690aee14082bb06813efea138db124c93ef61a48c16919310844644227844e2b427c1cf831c3610647114f83884e106c7564f49816e0a127a1c5051e853d1e08c895e9e87141c2848b5c984b19945ba44a78426129a208cc250e2102e605c84109e83087c1c14f3f825a04d40184f39a42e4a5a798c133025600c2794ce8d07ae3a1a2d3c06b0b4d3c9e49886de8f070e243c14f25841202f44464f2388c621da790c2cd26ee0af278cc081026d0c461588310990b15ac64284fd16ad15ae282856a93df27344f78f15808e3b62789c0451d8913c62788b6c9d9f22240188081030939967898421238d250629189410a5538ae286886a9bf316843394bf382722a625c2cb8515d22adc1808ace922b245416646498c920b225c2cdf905fe0c145f949a7a826269cac38ad0934f269ca05416982d205bc7154a89970a2a22730c0532c2d386624b871088bb533c22e93508b07160c2c3954d20d1370e4fe8fe09b7f02c422048e78266239a5bec30116f936b62448f9c9b3f19c44754d878e16084c2524d7b894219ca6b6d10d1d020f5488a4d6592221a2a6adc6b729f927e600f89f89a63253c92846df80e20f2a274c4e910c91b6e36d86de99df33bc70c83e12b5d347e2b0925086230c4496a4cef9e463cac1ed8e168917122c4604c538bc21ac42b84c258a7219b42b84be397c640dc1eb903e97c70f741e8904893bb277462e49f797c627dc62a4bf997be30d49c08ace97df126410b4be9844e2832016c5770d0200b25f2c16f02d238f25c2d24102d23832584c94f157b046492846df8dbe1c42544d2411c25292633f8f0c934f269c1818be09407280c245848d221d280e884848f225128062448fa493ff2ddc2838b6e93fb1214243848122f50f2649883c88cd719bc3358570913335b444c49fb9232069c27545eb8bd61c420adc2170a72056a4fcc02702b527de1818ad893eb384c78283d51e0d127603a849c93e739d41ef90f693c7278c344868322b127c65c282ff155d27be02089cc93db27b489c83d7226127b61e883dd228127a60088cbb07c236aa4f3d51520723a741e98ea493cb244434649e3a20219fc87e47358d0215dc39a49e193ae1c0c5ba49dd97d20c0c56f49db891245624e5c9cb1e392766273852293af1ca437249d594e2193c53949d38b3241da15dc2bb0ae12746488889a939f110422549cd8af24cda0bfd03107c2390a0bbc17f02ee085a4e5c6811e4127262d38260938f244c10b49c5821e00c23fcc8890ff1270e5228a6b0602295a4dfc0bd0061139648c84e493330b444cc49bd8226056a4ddc55f050926e66ad8246936f2f9455e8dc2936b30c41808bee93671b3c25041cd8baa07324d8c0b9016a1cca19ac33506720a4a271c13916090836271820c935f1b340fd49ad923213aa464c0a5119106a60d481a50061127624e932e933b013c0b9817912a6267406c81cf11f926ae05c8414935316249ea49a785fe0c145fc49a5a91256524d1c4070d665964220499fa6c24ad4937499d8046254c027812901b1266e37e8544932f1cac28c8544932b125c26c84db0e2201c49cf48f78a2a23da4c9c233029e06124c7c435250d262e039806f042d1b062bb86c093130ce410b4987a4e226169b584629303073c10b4973816e085a475c30f11d513a620984110bd613a24b7c3eb0949259e4b3816f02ce3d724b3ce4102d2389a29dc581049101c629d8070926314ec49849618a76433a2efc53b0bbd138629d84e092bf14ec7c149598a76439a4abc53b2455255629d956092a714ecab8494f8a7658c248fc53b237d247629d96348e6714ec399491b8a76535a48ac53b261d242e29d9374823314ec08c489d8a762272480c53b262123f629d92228b4f14ec2d348078a76201a44dc53b1135020629d80808e2314ec38842178a76085a47bc7152a8923d60c9869f2695234e10f83492cba49fa467c22f29a20612465c9110d1d0016007800501992326948803f27a123162ce8784917b1e244218e08916b0c6c57f48ad8b8e15c231bc6372839229621395b6914300e46cf489f8d921fda44cca19142a12c450e489785a6135244ac9990f0d22462499000862b0c9418a42a7854e2d3a445c16710f9221e02e89329047208c64284fb1915208e28384f1190d15ae28484f116a914d623283f98d4e1b9a1bfc3770a6a1cac3568930868b0e7c1ce80150aaa0f2216fc7090dfe1a3a153cc53167104e6a438a8906962a2a073c4bd097e2aba016c2a7278100a615e82bf2911008e004802300520d9c45e4029804600241b283670052246c4ff83f9138900a60048367133d008e35c80e70272110c1a2802300520b7c4f7402986fe1c64115850b0a7e20bc42a86310ad5008e004802d0046))) (q (q (ReplayFast.packedGroup 6 0x1efc0f5848b26564ca49b0448b87ea47340f5800909161cbc92d917a89170fd4305844b26ca07dc1da843513f6523219ed38106360c3c18e828b051e122c166833d15c94e0618d830f063a09bc136828b051e122c147828b059a437c19ec33d27021cac37386a70d564ebe2d587bea7034eac9bad38126e94eae09c84c51579437e9d583f497df08d43df8c850222325c86f93af041b083438484971a6108362ef86211a6208345f753af8022120c9788daea757112c1da8afea2f707ac088917b1b8e495a9d3c1bb1e954e961a885850af645fa9cecacf098a30d2758cc37175e31e45fa90d515d50cfe81a95b722790cf619f833d0df608042a24e6d929e495a731ce8b226e0f848a848b79d6239b47458e6311563aa23dfc8b70f7d2db6288851309f22db24edc9db22713ef67de8c36a71740bcadb9136a5474a8cadc538188fa11fc89e536f829e128c941c6fd26dd469e35d8afea2f74a0c29a4c85a912565464247bf8f7e45ec23591a6a6eb45542419136990b0cfc19e86472a352dae64284f90a262daa5b8cb7109f62daa9b2d36507e94dbe38187090821122e16089a509154d961db844aa6c3371c2d5535386ea59ba9a8c0c701e54a8e951862aa69f3b2c20d8fb0a69719fc772446188c234c428c8cbca68b52242945337aaba2452999c41b20a94c5638187090e1610424d5c5e3135526964d293d6a2bb02ec19d82849837106c21391a094a7294c1a48a2c92c330fc60d8b568fe307640e989608c031fc430047638ec63a742148e1692d745744b5527babe649ec7eb84771f81382648c84ec98e738242dd85991cb1208601d805d104126d64da8c72a49f01742cc9314a3fb2ca41808b4c99df1a0c3448f5299173d0c8fe8c8a920324049278ceea65f4f5c35b9594a53f224c3724beb97d630b41808c6080f3222403c52598cd64b127fdcc2d18c22d247fd8c10a2bb035c06a888924b125ce059897299df240494f41fb83f63fa429d4bd78cca1a4a181c30317ad279e4f38cef0852109c8ae532da65a38841ee8e16a65b0f7c1f18f2aa64f130c2608af6a543198c95051278872085a5fdcc4517f60bfc57c49d38b2e274a365d51f225e1b2c893530f986e2bac17f8bf48783055c1e04cbb9976335c3648cd48c9319246b44e998bae4c026dfc4271d31280e0558dbe878303ac1e04a0194063e745008faa965b29ac1828a0e964f2cb45938a8b06062d123f8c7f107313c961088f24961702d410b49bda61e26f42128427224d26f678784231e1526264de8988960b00ec0238e4089632c1458584b116214c96abf84bf097a2bda98ad24d0b75054e15e93d702a5243606b80d512194c464a980d8a61f443488484291e0904165708beb185a041463053018b0250048e152db929e117a53cd2db14f212b453e52ff85025662978cb33097a2af2927c2810ae135a61648d69059d2afe9278abf1ced4bb60968806a5d32c7c5c7834917394b6e25e84a914f53efe1438fbea5b30a34167500da1ee56dc80a4bf381da0202566cb330272132c55e413982722fcc56f834915992af659b900c8f8f446c33f911e861b0c343e391c28937126c55e43c5ac660f1296ac3e31d254b361f088a4a593014c40652c7893a110295bc2070426062295ac5d72d0d4976102925c877b0ef403c52a7a5023e74243910e878f19ac17c43c5a6d60f141e385a905f118d631a86c0a54319941e5529fa60615c294dc0152c994a2e2d194eea503120c2428faaa4fb26149eb527983be55a2937c9d724d31c0c2794c9b994a12e464d520ba70e482ca634a4994923c42930d28707e9496e1da844aa49f0f7c1e88e78a333255c15e85592b35416e77381bb1ed9412eadc83830e3f1c7c65144f19166141c278500da01a30341a68c5ca073416c448904a9b87466481c49fd9b8627f2610cc21188a0d245ae44f5986e30c427a8c2e89c72b5459b84ad098a138a2dfc4930b7d49061ac9530a4575754ae852278af61664a0f522388da121c7b3521fa43e46ac2378fe4a43f11b42438fd6a3ff177c9584c9d895e327256acad5095a12bc56e4ad59896131456a51b98b0a46d258dc6150c262c6a89dc609237144d6821846d20754466241846d2269403659b8b449e131cbc2ef48c1841244ea2b4c1a709d9156e018848d82264032245c55b118212342454417a23215a48ff84171e1148662b3840e8bd7536c2b39626841b08347a345e7882a179c2f5520989ae1182311c5550c45481667284271b3947fe88c8f04a3eb47d488583d12225279630589e4a3eb0f5c1ee91029d9b011c76651ef8dfe1102379c6f325e1477639489e4a3b731dc57495ef1869476621a940d29b14746396868aa38f1ca437351bf9b0e10428dcc60b22e5467e928887686730ce46f9cdf3057927861b389e09e2701047894ecd807e010c76651998e061bec3455189a8fa599ca134ff18d923fc28c2c34f180545ce3948d64a2df090c08d93d722cf09fc018515b9922310c1a78b5aa2972d64647834f1881371e2b38dc6a28b406c76c841b202d44ee10181e290ff0f6443f50d5844a43526fec5812cf9056633881588d631ac46fe49a38c3a268a899c4d70aae1054013855908c944c604c809321cf008c01845a784a2169a4a4c21d1291437610d934490af00ec42b498d8712263286ac615285d) (ReplayFast.packedGroup 6 0x640298c2a8a03558c59d44ff8a0213fc5a344a781021634253860d05160a3c94a92030032177c2c88c85260608241f284a08b23164416645df851e02042c69295059a129c30682eb0516118c2ef9489260614a410085450e5a4d9415945df810216349018019051e4a5416684a70b23371c18782bc894f0bac395828f0102163494a9203059a006425386e7061e4a22253c28f0102163494a82cd05d61464aca9203009a00cc3958609079e0a2c01185f305fa0fb4221914f094e164414780810b1a4a5416682eb0a325654040858d240600641479295059a0bac39585df1a2211bc6d344a781020a3c8a782eb07da163494a82cd0a325654901804d00661cac30483cf0516008c2f982fd094e16469c986b1041220ec4968b2f0b222b5490f861f2616488c82e846f1edd187e26284ad0c3e2852253c2eb0102453c22183e507da0f3c18d828f0102163494a82cd05d61464aca92030066006439585f305fa0c3c2ef82bd0e161c3c03584a715aa294c90f861f2b56488c6aa461f84521a1426284ad28862c022efc30f266e0af2175c44f063a0baa253c9150c96129a0cfc19f01790bae30f872f01021634306828f26660b3417586231b8e566cb3b828b0bc20f94628820b042208541a185df27ae35ea175c37905d6177a30fc02301021634304826f22e6187a63fc4bd095a31fa30fc31b051e187c4a8856304de098c30480810b1a4ccc16683e50b5e4f4230fc60901021b746b2861ea37f4e9457f461f81020f94225949d0c120a3c2c6831b059a46fc384861f27a3554424f8afea37f02041f286d90dba1824011858d237e2bfa999d49d01013596011858d089e0fb46b2514f8b1a008c3048729279e3592628d333089d2cfe2378487229d1406280851718a113fe27f8b3e9e133c2430653cd8cfe15dca3853a587ca4d629c0ca2d168a2dcc3cd8b62a6cb2db416d8fd51fc1321e27e8c869dbf008c1f28edf08953ef6a4681a31f794d866218c8d0f3631f2999c3e5139d0d469d28351208615dc81f50ab8b2a47a441990ab04ae41aa976c27f056e44c293dc23103c549d631c9267a7c20922930c0e102c124ae01193e312554926027831b026d245e48b935694a7294c2628a050692282a64ec4c51939476e2568a14a233149c3df42bb8012509c05d82ba8f571c743d546cf826a1b3c4fd5045a08a22240fb407980f200c2652c7e911d127fe4ff85090a2a3292807c11b201d364e38e862c96032c049db8aa6929f44646c945bb929e16ea8cdc4252b6d3d2611881e924923d228c2c5410bbe183213cc32504f100be33f802ea2f74f8caaa48bb861222ea8b8c03b008a389a328c67f0ca144fe4fd929aa24f035406b8030a0f3035406b9044a0db094403592eca08b08bc094818296d74aec35d94048ad715ac5b54fbda4ae52342b089ac9813082c10281e2854f0a9c7de918506460d341534bbf986631e41a78b4a9637184c30a8c0916360d3c5df4ffba1623cbc868916c925f24bc8214f7ba06219fc81a4f218886498276fc96908813ac61578f2092d303a44b449518dfe254271cc48d12ad38660dd8f6a9beb13042558c989b5f00441ef83dd19a13636a629126965f4c542514309861211ac241841b233527ee0eb81d1042d230e13783f49157411476f841b206d183ea45860f28fd16862d089588c1f4cacab445bb8b56136470c8e6c8917074409a833d042d020618e8080867b02f436740ed8b0a4f848e14081867a09b4147828b05220bf4040826304de0c3c18d83150582122c6e385bb132217cc227851b0b56183c2f980ed1d624f542b988ab0c9e45ec26290791d2252dc81a48ab975a31dc30a91da8b7704742dd462195ba2c441a78a968b7713bc2f98529291216ec307d17b2b0116ee7fd8eb1273a451c38d83830fc2217c3cc8c13165e293497e8b888917182c304936509164cb426084c324ce2a5a245c3152ad2113c28c8ac124ea1b7408e84ef001217cc7fd80ed291a325c98a803313f6122c4ac860f23b613145678ae711862a32245c06b0022122c71c8483098a56ac702448b80d600441d58e39090652dc66b4315859a269443b4081867a09b4147800905160a442f983cf04c609bc187831b07ea16ec16083151b8e02040e8812d026a1884225932b291616ac076c0ed226a51949d288bb091636348ba916d21b222ac8584d8d88da45c4106c67f2b5503b6184848308d6573482e919b0836508a040d569253614a429594890a86110c2a080ed1b1a0044040820d275622ea6c6cd8d010208349d5913e9b1b4eac2418dae862b0fd4147800905160a4418a81d1025a04d499489bf889618861dc843d086a26fa18ac3f50c12188436e86d92ad24a6c871831515fe1464221948d079a37d449843158c12182c147800905160eec208892d00d600441d58633090638146d78d8d1ae637ac2cc83149beb37d40084e39890624be9998ee88f8703a405e45bba36e0b3414f89a51c7248ac7bd927b00ba091c9d295ab0b3250ec3c38789296e47a442193630b7654a438e892f0f85122e836907520fe5134835433d84de098c136828b051e0a4418e830f06360cf40f58135058226442459360a6cb4ca42275361851e17cc9ba8ae5265245ee8bd84c309822c4456e834b159545ee75889fb06964e724fdcc15098a2b0a245c28f0522)) (q (ReplayFast.packedGroup 6 0x27268a38a8a938b1e5c92e80bc937f0a3c48c49b9842254ea2fdc5170bf526b62d3826091671a24a5a44e5916613924c3c17b009e05d4098931086630cc497c49599f1a1e824a8c71d0e2e2dda48cc4a7123124be25e84ad16c924ae2bd8dd70b79248e9a78fac9233009447dc5cf0d2123beab48bf3026d141602995de89f3141427c8511194122ae30486dd13c92256061807d12790ce69fd892a816f02dc19c46b587d64762338c5ef22b918d63968bd68c1f1ad497f45e189de21922dfc245138914de1b888fa88bb2e145fc435d8ab2117217dc58105f50076121801c82d705ac1ae44f18012248a272c4f116e113767de855924ad122e4f88ba0867b0824108833c8613075c0e081bf1d910bc601f89b885cf393472984891c89075e7cd90fb037a3c0a0cfc4832bc5056e39582e6812f26ac5858ac0804b129c04b90a7012e00949948097059e0094148932b0bb20a2ca4e812d026a08c401186231b8e360426e84e51ad20c8c0d093732606247c3818c53256209cc898819f042225a403d8573079e0fac4b7815b115e269c52189b703ae0c2489a824905e21e24421848b0d062b5493b82ff15f5075e4978309049248a47fd415b82b622bc0eb8309134d139614884dd012e0b3c012932b0bb2527416883cf0d761394133827107d222bc2f0860f0a6e161481d8fef0b7e40da307c537210a458c2df91748bc3056c29b82b30bc209243c687c90d060c2c236816f1d2d1786455903b0b7e3fba272c35105a20f3c35d84e504ca0fac457815b0a6e075a0adc15b0a6f0c2415944e59e4209ca26ec2cf004a110c30742f188da41fa0ebc1d704921e1c3c491e910860bc426a915f09171a0436042f1a10241ec340953483af40fc7f790370d0218d426a415ba08642148b1889504910096178809705160a441678023004a112c096813512d2067c01883b908821c3c4a881d709162bfa012c09705e20b2414593210c161824167949d025a008c012864b0f7e0b240118097059e04b417886090c160a2c9908025056a192c29b8ac1003e522c35381d70dba008c0ad8213165e2bfa0adc023026a04b44b491c9086e056a012cd6909ca0564012948a85e3025c14882f1238a0a2c6e382cf025a04d401184dd0c1a4f542f0819f26e600c46b481f70895137604b829105e2471414582cf293a04b409a80230b1213740cf803122624a3413944dd8aae025c178828b1b8e0b3c09a802323921374a448d6926be23ac204844a89bb52742ec87be85e30a441458dc71b020b3c04b802303a21484a448d6905e2371c31193d51e122464338907c85e3371c29094891ad23604164872f025a04d401182f111de27ea178c2f105da1374446480784a201ac40348ef92d2112a473c091006122ee37e93149163112c335c3e90881189e28691e283ef024c12d815503ed139633585711172171c12e83b70b5d0e36115954085d7031c97c4097812e0bac167949d012e0e34148828b05d60b3c164810f0c4e22ec27244dd85f23c9426e84092ae61c42272cdc71b021cbc31180230a56577c02588e70b9a099c45893d526d639b4272911891cf14ac3978bef07e922ee3118023013604cc3cb852b1176173413393d5135a261c88c48bb804626fc1fa4627812e0e3414582eb1b8e0b3c164810f057a5224313464584ce4a3413046278a4e0b24233c9a50f7d0e3604b82eb059e52741458467012e0bac1648a23134a22bc04b82eb05920a2c51189a50522272436e89f7134e2c9c2f2850d0719119e30586090046026c233861f829a16ee33588ee88cf025c17587970516492c95b82c91ad2269432287bf0a46256427384372ab9025e2538097059d118637e95a0812f129c31380970132577a04bc4a70c4e025c2f982c908c21c4c2dd846704e60a4412888bb0562110c4738abd2702187c9aa9361018e3c6c7818e15259e145c0b78ade91cf278c48a8b3502722c6c6668d9310b61fa4ac490ae9177189c04b86232536098237dd1290cfe44922f2ca43018e2c9a233c5bb08c21bec25380971b8e173495893d50bca119ca4e83e926b254949d744678dfa0b246b49489260608241f683e9094a119a2ddc54108c1138e133936a88c3129c164810f012e371c6c0862708c2151410084e304e6188ca4e929b1e420984a9c85bb157a4dd22ddd3ab13c5138e6e386230046173495891ff11620fb49ea89010bc213ac8cc867108cf119c3df4461812e371c2538d81293a118413983f51e42110ca028cbd0b761aea230c443012e371c2538d81256217944d4949d0592043c31385292aaa52248cc826726d6118415984e31175189e04b8dc70046129c119809b0312052c0c393bf1ad2239c8e0827f268a497a207c71d0c4d025e2538a2f24c6182428c8443081e008c1458291012e04cc479809b251d28be51784a705920b3c1458a23293a26944574a2f8e56272625382c9059e043c08e85f31446577ca4e929b134e290c59389b72512012c10e80c70dce36e427789c904e616c431588590eee1d949394097a4d6061c04b88f29447129c01182cf2bbe560c025892d0b8e0974139451fa80a09ca253c2eb094e08c41478291010252740f5851f1b8e0c3c7584915ab4e288c52a8349145d129e2538685a586020230fca2d150228fc9728a5e8bbf2c3c54a834f15b5129e18d84a68b23) (q (ReplayFast.packedGroup 6 0xc142a1943f17b62a3c0a68965133a0622809d0132a062cea809c34f2d093e66941849e9e03081410881849ce7003403e86769b17109cab64d8588b24aea3b5c58524590f9e03683e701390a5e809829721b2430c87a91730f0e1cec3b58f01114a0f3ca3d90e51b0a39cc6c590e107a609c48794d8ba2e61e1c39d876b1e02404c14b90d9218643d445283cf28f650f48724d85879e0f54a1e90e08ed70a5c86c9013218643d48b9878f0f461e1c39d828921361dac872841929be50541e786948ed7430c87a82892136175c809829721b216048b9878b0f7a0a34865876b21de373c2428f988ed7108c90a4297852e3c043b590e118d30f94971476b8ed641bc14b8f0110c643cc2cc9013218643d42c091730f12210c3c787530f0e19f41d393791c8e39cc6c288a0852f0a5c9bc8e72852f466486190f522e61e1c39d947b21ca0a5c84d828723110a5e6c5901322e61e1c39d9199007e1e3c3ad90c321ea1604a3d90e50dd243848ba90f327d63e648f4876b20de095c1c3805d021216549e393cb0f764cf414a8297238a064c10e80fd18d1430e86192131ce6466496151c58ed641bc33e83d92949466680983e507da43848ba90f2a187436486190f323321dac8379013218643cc1388e73008e45cc3c7875323730f7c3be50c3a2e61e24421878f0ea61dac8379013237239cc1368d83218546e62cc83e1114213141345173a02645cc780803f048d45ce8b990f32026218ca2990d8a33309bc861517399ce404a88cc00b28751dae88c826721e6404c8b9917521c2116495d89bf0ed643d28bad4170f0e19f4a0d914f09724f028b9c2631e02457614682c8917b15eca0b83db1179453e2bd83db226b017c738476b88b24a1c217876aa2434d1c31d511984ca39ca47fd06d2aa91dae95d83cf131e0f9487290d90ed623fa2dcd2912d0e1e242a685b88eb3028c8f287590f7a4f1c068834d2cf9437eb088ec107ba3a7a857c43507e93c4e48691cd05f1191685391ea8a3b128c004895b118107de0fb836b059d07de85391eb025a4ca42278f13226204d41b58009025a3c4c01893290252060c227851d0abe112c13981f70c893c4e1b590a703ba359428ec51d0252429c0c1836b00124ca422790af07d6437c2c788bb1e25437e09490a713c24ca457f50afa65204a40c190a713c2328e86f844e939f4f4c0f5418383060d8e4df92c283070dac99495050dd6060c14994cd19464a54b00855707ca273c029932923a60d8c0878ede95b3286456c8aab26d22c1a651c36b2a0a060c1498c090dd6533499489cf06d61bac1f292468307060c1b592e301aa035ca35812900124ca41f2954929862bfa0c1c36b0dd607640ee80d501ae00249bc818282530dac85386eb025207640ee80d501ae22c4a3580092652491c1f483f30306552457f412986d6429c09488b180121ca42e285cb253d04a61b590a70dd60a4ca669505265204a4604844b0cd6491a094c36b0012429c14988b101664ca4375844b01d60844a359247194604a2458c36b214e1bac923836b214e1bac14994cd2a0a4ca44584ca3a37a112a53ecca318aa29f49b48bcca14f0dac9948919089d170e00485c2a0ff406c20c9022a0fb29645cc8c43188224d45684dad9b5a3eaa82ec9bf089141262d586a70dc5357601f8d5d12513fce3098ff2a0770844963449b8936085a7c7cf8f0d121a0c8335037a4a21efa7a3c13500a918de1c58636825304a457f44d989b23d1a49ac0e10c2a24d2804c7170bfa4e1a7fdc3c526b13fce0718223060a56247f7d5e90fce1d9440b94e301e93f6690980808b87170c4eb4fbd8bae09f27c1c041293d3c4e2ec849e9d9b3b347894e699cd24b026f4d4990f29089e1138c3f044a2bca113c22d044d33c66f4945b19e13ca62c292669e4b00446728d352b82358a791c5850b0e443a784d1cf221211ac8904f03a7762d9276bc18704664b224e8c58913a250c2758c5a307d25902751c51b27213a5e9289257022a06126fac08f0f2d319663284bb1be939c601c93a0930b26144d243d187be0f42280c37306de2f7a27fc4ff0a010f461e88ea29cdb1e7c3d09390838b087406381c49c8f391c1eb83e31d4d2b8e5858ae31c9d399620d90829c8f464c1ec8ec09baf4b5cafd930c9b4f0024395929e8b4b393c0b38f6a887f169421f4d938e564a243724bed87c60f648c84ae387b2412255bcbed15c6051c55b4d819c2204247384673892e16a432186729af704a40c24d6585060a4a688c149201132f679182ca99430d0c9784c538d5a24c639586e4833f067c89a43cb92620f2a60dc3df07ba393a4ddc00924aa26ec94f4a539f06294a5fcc5f30b6227825f9c0a50805160e63d8c3706022fd20c5c5830315090612080770061137e0048893238d02e626f80b897df306c210916897d339141f1903e97af39947ec4b7196e23cac7a884231e952dc65b8917d084a46ba5b8c429084e45da493c5610ab217444934b65a57609ca597cb2f20ca15f48334b2f8af615dc2ba9068963700d46b54b0b87c60f5c7234b019fe63fdc2108ed695f7470cae191b8891b085c24680b694b73ca41f183d9228127c630a94908eab1d544f84a558eaa29541118a5a94ab1d544f88ad894a73a7474a84211c2d28be3c8824a94474d2c77449f184562fa24f2c1310a55) (ReplayFast.packedGroup 6 0xc240eb8f0b03763e92342d25d08810dfe4df82910d0a1ac46168c5f14c61c942f9837f2c1e1f9442a93b717491ac61b381f70262273a1bfc28b06ce002430589610d624e4ca44892d041626ac22488b908820dfc2274d0f8b02059ca5b4c2198421c9438d8c8e9843310438b8c4498233104646830117ed257e1678f3126b91ee68fb84d70ace343c23294d30231140e4af87b91fce140c7e28f6f18223dbc4af8d2d1b263f946108e3f04da09947d58f810d1256aa610cc211b273dbc4af85031f8a09c4133826f1c7e3e047d5805d02de252a4afc5031f8a0f7c1ee895e9a5b140c7e280471edd215e1f0857910ad1ee63dc82911da91ee66c98e3f1ede140c7e28587008e34b41458f8923861e1c33e873b137e140c7e2844904ce10bc3dc8f811f960f54a524d2d9b2638fc7b785031f8a34b47f283e12b6e106c21288771fa616847f04d9384e23f942818fc51ede161c7ec82911f563b544948789108609946c18f808f73140c7e2842f086a3f4c20d94148a07140c1f693db0a071ee49bc8e3e839b10840529291039a17542108d5d0a064aca3dccfe51aa63f9c3dc82fd1b0f0a3c16743db87b62f6a3dcc7b91f55354e7f28c211daa1ee47d5807b1aa63f2c0c3869107c61a240b783e515d1354e2ba80350d1205bc43e4c219fca4b643dcc2630f723dba42bd4e90016215a608c8a51da92f6e02f80391ce2470ca0d8787097258fa598c16f1ce1257e71f82711fc9239e23182d3052d1ee67c088e70f723b541348c691f8909a601c824d0f12210c2bd859907c209a426294b68f733e044738039049a1e1c39d87b91fce257c9668fc492bf0f94374947b1fa5239e2cc805d007209343c3867d00f63f2c47383db277a506a3dccf810af61ee244dd3d51582056c22747b98072470c3c787530f723f148dc80811f551ee601c91c30f1e1d4c3dc877d094e3eaa3dcc58d1a5a0f3c1f183d90f723f947e580150036168c9dd939f2862199444d91ff0ba31cb422745a18bc6135ca6d8f3b004e11944af85590dba4f522cfc5890b3e17442d08622847f08fc6d242f5a50e0bd22aec15505e508562ae831b042a0a344a0cdb9059115762ae8701040e45ec0ee85448e1f3e3406c455d851a15740ee8701052225022aec215002232e4035829128a61e1c33e855d0896113c21783cf294a354c20c84231bc610d46e9455d802232e4a29878f0f46161c023843107310856598826d18220f946c38bdb166201ac128870f042a013c94a855d1842314457f844b02a202c48224c218e02081c2a28e6d03ba306601392489823013c1cf4bdb96621c04385826f0d152cc65988b5587de5802598c06b04a2218c1394a4f9c0a1b2470046cb8d96440487d86c721fd152e1f1854f0a964e8a351c7170e4a0d4a152c6a3054a4cfa4fcc02320f1239e71f914f1f950676117802303ce07ac41d80ad033a01244734965845e04c41908185045e008c1af937724da035c444479580462274406455b834e1192122c245285202ec2ad46298352492a2e0c2c305e90e462888da0863f27e44b9415982b20e4418f834915a20c6cafb89610722056418f834915a2430c929901318420d1c16782c902562e642e086290b9a25922e0ca5901c2185410e8a4f185a1e542e04a4f897a30fc9df8d9292cb2e6430a86eb09de29642d886290b8e4a746d38c3e92c3056418f8349218626fc61684c124a518a6a1986291ad10c7e1c8901318420d1c562896124a6259418f926e92cb0e445628347202630844b09253063e0024279c60b0c1213ca4b0cc05149e57dc8098c21068e130460889bf12ca2f6c1808b31292a306422186eb2c4a2582598cc052bee0e445628a4f12ca2f6c18088e90fbe485c2608c110b620c6c04d827304a258a45c54965898230441c88ac5277e41ba3cad4252c1918a60a68009037216ec2c4946b04ce52121c8c391063a259226cd07d18590e464b2815921860d241c8862917150e468098c21068e49ba0acca29202630841a38dc321b22d5c87081590abe155c6d34159967657dc6e1925321b22d5c865901318420d1c87082dd16aa14bc59886a521ca2f6ca1f872b0e4a0dbc0ac85550ab2541427886eb09de1e542a1829323a6136435d839116a5056659d95f71b86494c86c8b572196404c610834721c20b745aa852f16621a948728bdb095a05645a950e58e4a0dbc1808657276223a2870cb3b2bee370c92990cb0452404c6108347001217cc30586092bd20c041828bdb0c3e2a3a6e1d01318420d1c0048dc30c16182425384f3922213ca6e1cb3b1b86404c61083471161370e8098c21068e002489d87cd28d6278427791d105fa21ac4b045c38b86370a314c225202630841a380090be6182c30495f723ba18542d8862905fe2f6cac1883ca1b312f492950cb8c2a2c62861d01318420d1c8658c2d218626fc6e150cba02630841a383cf219622c48098c21068e51aca6150cba02630841a380090c16182448890cb0d0a2dd2865d01318421ca48658c3b063a0cb2865c3472026308486184ab1859430e4df85c2a13720f491f506f897a25825fcc0bf26351e563ca831b063a2a3c4b2c4c524a51e5658c8a291676404c61080bf25f21d9442c896516b657dc3ca872517f24eda4b2cb3b017e28a497c91df0fca20bc11484ef0e4214fc4418b570602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x956035944f149e09a465d42079a96350469b8d5519660f842ea889e82cb004405f837704ee509c678800502ca09b400880bf06ee509c6788005040e49146a58e051b561b2495942078022001402080bf06ee509c678806b0b32500ca5a41659c023544043c3dd2b6d001613789410022021c2c3804702ca09bc13891c30f161ef43c7875b0f0e165410382c3023a0d1c7e285b1050e4adc3f6842704aa001465a890f286a0aae10e836c800b00442c3804723861e3c45284270f161ef43ad87870f6e47a42ca85f3000a358c79280f106d909562138587008e470c3c7875b1ac20bec487821d28690016035805d06f20b4c9b182550a9a153c30c96870556003c00282f10106524455a47ed8022120c67f436d884e212ca6e93c7121e59f428a871700564e148fc42fb8b0e011c8e1878f084e1d6c3c385951ac20bec9e39349121d081e0088fc502ca021c103828f07be3352103d5b7051e09c41378587058601ac1bc8cfb1b12335467a9205296e52c40ef82d302ba031c2f285cf1651021e1388165058a34d46aa82c31a660044035836d1966021c69e8d3519661c041bc870b07d24adc34783df170905963f6828f0022512c7e282712466081c109960704de0d1c2d881651a520a1c6844d298b0e24a43c587bd0f1e1d6c3c38595070a243c69492b529ba4f1c6fe86150e2e14546b9862f091e21643bb821b005534a67e5806a82cb161c0359205084e3354694805d072e05926b9c58712521e2c3de878f0eb61e1c2ca838500d6243c6b98fcb99aa34a402e8121267935ce95a94dd278e37f430a869f0e2e14543179235247934260088d09091e35ca792c011240a3c927e2c0bf042a512a7a0c7251e813eae34094709e3f3aec1f191ae9da73c7c7dc8ed303823f7a7c4c3e312653e066ac84949edf108442e4f4d89ae51f2054c32501523ef278fcf1f037e06ec7a64f1f9e3e06f48a94013818201f40094f6b9ed606fc0de8f1c9ed74e9c8a84eff83763d343648f4e9df3121c24091549dab450433f91429c5b16543db86391c5923161c388c49c7f185414e4259a8c2003412c4de3863a1a426a9c59707ae16f265bc27b12da1ba44b684291aa6121c65b918f252a44cc7b54d538dd2464a65bc6e91f9109ee13d8ee48bd744cc9018017003217aa05ac0b512d2104a13dc96d196e3b443748f330b024de413d805f1c4109ee3748f331aa60fdc9bc92952c0238842ab83cf0072470c3c385950cfa0eb480083b1085e153408584131df2027c989827a9aa712442498f4524ae156494a4cb78b0225b43748f3326f2388402f83d91da92fbe02f83d9075d25b65f78419084203647958cb70b02147c768960126f20f3c1f28f531c423ccc01c805f16623c341608eff0c720b1478e86c901da1314738451f890e3d4a06cc1e117de106406c804f1f2507865f7841901b245fc5f7841901b207842438fc083c32fbc20c80d912da32dc0ee93e303ba004409b815d133a261c74d910b00721dac341878f0f1a1d4c3e4887f0616457c168851e81b325b465b858101b24de476081e125c60f3c1f29135232507860ae816712b2354a06cc48718d217cc65b858112da378c06c93791c7503662f98cb70b0225b46f18fc917de017c06c80fb007208e41c482891f0e02a4a04922e81b325b41d28cb70be616046f180d9036207847db922f0d921e343ec846d06aa3f5c191925126b24f5c16640d992da46ec2aa83a50be632dc2c08de31f920f640288e3f09224d6401c91c301b21e1c00f867d200209847be4e3fa4a2487a6f1c0512c0208540ee9379074a0f949f18137130e38fc9288de31ed711b48c54de39ed6017c6f14f6ba4a211b47594de382ba0f3c738496d97de107465b841922ee378c8d893791d7200e47b5816f224a0b144b686c9058243b431c84c501d93dae5f7841d083245dc65b84211e9616047668c69226a463a766c3cf25c5378e5f7841d1fba121c8d84cb797de107482f8bef083240fc65b93791c9d32de5f784211dca01442f9807b196e580410a81dd074a0f949f19067026e261c6f18e3fa3ae4d5c295836728d5378e92b9058996f3dac243906697df38fc79e8429233a17cc5f78de31d9a5804029929526f20f3c1f291a30ab241447559183245e017c3c3867d08da465c64b85ab24ae146c2488cb70759378e71f8f3d0be62fbc9bc815d1c7e3cf42f98bef1d563b34b009295079e0f942b98de320a13b367e78487234523560a7895311a938fe71f91690906468a71fc05125c6480c9bc9051079e0f942b98eab1c7e3b3276ac1671ce13b368d1847f233938fe8c1805f1bca38fc7e781dd0f4255a45988987223538fe0b38de3a26a460a1aec56706b918a60048628847f0e2c11f41cd8b02073230fc03b2371083e107861e933b08544ce4d2d8e5634b21f3c04d07cd374e384903a94ab0bf40fb4981872a3b323aac0e92c4506960d28ffc822f295429e8754816f045c05b453783aa08544c0438d845a0e32194c3290a6d26261bb89888c034014825457f8afe1802480c00912010d762b7835c9b87161493a46518aee19426d3c1ad0d6e56626d2ced92b6e3c126c9c30f1ff534b6355959294cb0c744e7c36724dd26ae34e8a6492c30dcc38a86570df122b6236902c8d63173445643098e3a1c5c63d421b8436087410f8a0c83af) (ReplayFast.packedGroup 6 0x1ee20bbc00502ed168600285a09393001478c4795800a1e5218fc005063d167e002859e936300144d8449b800a126a4b9c00512e5271e0028f98932b00144e843cb800a0f2a4c3c005130d1236002848c91df00144774097800a025a4c5c00526211b3e00286ce9303001489f4957800a46124aac005266d254e00289fa928300149b74923800a38e248fc0051b19246e00292da8fe300143f8490f800a34c22f3c0050bcd1046002841091fb001479348b3800a3b3a36dc0050db51b7e00286de879300141e4489f800a265244ec005131501c6002807089c300142704887800a255a29cc0050a711fb600289548faf00144a947d5800a247a399c0050e651d1e002891a8233001408c4739800a227239ac00511f91c460028710842f001410b470b800a2c22383c005039e3cfc0ea80708e03398c9c546e380be1bba355c00512e60a1234ac22325d5187e114861301c63fbc474458d843a087c52c4579800a25cc767448f800a08bc4e343e1800a061c04a8ece875708cc3a34385a48256147984379863a0d6440943778dc61aac824434589060bee242850284ab03fc0dd81268487090c8b34003864a160436685d706aa1f543ec85950f1a09f400191c283fb010c3eb40819f763eb404093cf1f6d02067af8fbb1f5a02047dc82fb1c6209547da81fd1d964a440e68787068a3ec433e86e91f5e0db634a947483fb09547da8f5f05f638c401c80811f7216047dd8fad049a1e1c3c583450cfa1ef40fe85570a061b1c0e18fb10dd24804b1b8fae84ab3d7c17d8e3100723eec7d682551d9609341a292e284ab3eec7d68f5f05f638c40408fb925221e1c33e873b068a51ec12a8fb0868b1e24421878f0ea61e1c33e8f5f05f638c401c80811f7216047dd8fad07ca4fd47d742fb9f764de47d642d38cfe140a155c71725490aa696e80f484b352b43c342558dd217ac7d796791f6502060408fb71ebe095471894170f1e1e8c14889bf258600147658fad295658bc4918fb50b4221da12ac0811f6e3d7c2bd82911d9600fc136826523863e6c7b987891086484c6c18fac810309c412a8fad052226047af858701023e6c71891c30f1e1d4c133861f1ee509569dc8e3104ce3dcc02e82551ebe140c683826f1f3509562c683cf0739084e047818082cb0d8462940d981b24192035c08f012a06a2026c4f7089d0016002816526620954a16804d02ca0e7c002404d863600640028165073a1564029805104aa084c38593c317fa1294251834528ce119421784d1009a33fc2438cda809b00140b292c300a60134019806b04760aa41238cb31a0635446a0805d1a8a0962154c377000a05941ce80170aae0a1496180530552346c2438dea85531e1c39d8165014a51ec20285dd1ae109661c480a50e710956002816527b508562c094b682cb0f3c002806b04760fbc1f683e502ca0854147828d050e0b148db82ab196634f466f8d2f1a0601741c380a312663514a934215800a0fbc1f6942c82cb26fc12c800507ca0fb41f783cf00d61c2c10984a5000a0ddc15482ab042a0a4c9e19427252a0acc2b9855902ca092492b87870cfa22446f78cc904aa506a155c06b055638046688d0f1a490aae657806b0b32093498587870f1e19f43a982ab0972400466088871a2d0aae657824d0f0e19f40358599261615eca5b8cc1095a4002154c06b1a9635446598d3d0aea01741548d032822059c499887d0e9a19f425693c08553352c6a885751a6e34f4659870b042612943838701042a337c9e186e51aaa095401a86c91ad609de2578c9e84b300141f7831b256d095633f8d5519ae2f6c6ef421b8436552c4e441659b96376c2108cea8027023c04a80308023161c02091c30f1e109c3c587bd0eb61e1c2ca87bb0556243a002c00500260044a25821519ed0046002816500260eac6a58011017e010412a94530f0e1e3c3c585950eb61ef412c90db1c020a1c6b787bb05564f2a12ac011002600142478e0480270954009816504da09dc1478cd484ef004c12a826d196609dc00280111b5e229213bc2550026512c10a826d1955095612a827704aa34d400882591b3a09e61ee88a484b30a3c0b2425582ca0a3c0088259008201ac2cc8255116509660358599002236e465c944b008e093410a878719fe338c8f482d304b109560358041084e354412687891086360a103c5792671004e0088165000a01ac0098db92896085467b8cff19c60f8439a82c519c9004e00880050756059412a807b040e01ac1f0805d00760e1411d8287051e09e46a88d2f084e362c05194ab0dde3e0c3fa8013023e0b14681427987c222941628f9484ab02fc035805d00760e146a5825501e20a1c14789291ade436c70087870f1e1e2c0518595267a1d6c3de80d102420db212ac0bf050e0a3c6b790db0f750596008800502ca09540408291051634d46cd8d631b1e3394023824d0f0e165433e87b7137e3664051806b1aee0c9413c90d104fa365c2a882a90892094c21784351b2a0f4c4144277a8960854672425585fa2502103c00528590596002801100d605946dc8cb92896011c10a8cf719c633ec67f82930b3218e413a878319c10596002801106ee02fc13b942719e205941038e011aa24b7c66a4207802202fc6788041040e004405f8cf128a656dc3c589e90f7a09546f283e11989)) (q (ReplayFast.packedGroup 6 0xff45aa8cac87fb096423583d327d633e412583fd19fa15f4b0083cf07ca19fc6768d530cea14b2235c3d304960144431846b26f20e7c1e783e51962349c33f84871a0a346401c952288d711ac236824a88d70f4c9bc886308d619f4b0083cf07ca133cb298cd2899f0f4c235867d0a72580402892030ae60f941e78863049614b42678dd88a5b14cc298963c899f14c429696431a7e19fc916878f103e133c23f815d2b3a375229cc3d326f2218c2988ccb1be24f046e883e52c0111ae1e9937910c61e1c2358ccb1be2505c6a3446b9082206c3c383d326f2218c028824b2c02480c1e7857308d648b41e98051240615ccb0083e510c6092c6a68d3f0a5f19fc6a9446b8a6214b4669867f099e11fc0ae959d199d0f4e23583d30eae36f21f9c06900ce14da1e9c24b08d614e439b856f07fa11ac6e283f3049614cc297959d133a1ee43cf8cbf1a7636dc04f85d507a6101239bc7a9049515be235824b07e6077429cc4871a2911e621a8eb10172111c2a1807087e709642358ce887a71cdc3b5425987e6092c3ab82590906348cb008dbc84b315bc1f983fd04961e4c24182592c0204441e98db709ae517423c92091e76159c32186470a72536c9ab8541002e2b9464b852106d2275a1e9c53307a634ea12cc483090e14cc68a93cf0bd634149988d271a3a32c412c94168f271e4c3d4c4830f511e4eb0084870f251ea62368dba8f2735e4690475788fe092a2b7c3fd08d637141f983fd0496121cb008d2a87e70ff41f9856f08d637122b7c3cf07fa092c1f283ed1bba202470143f3879e092c1f983e507da0fbc236856f1ba2332c6f8867f2836351a2b7c53308fe1e4c2b7875728de201440e47938a66330c6698ccf2c8617ac3fd94a1198d1d5e23f84870afa14cc298852d006a15bca3791fb2552200c3279003099e01f41d68d1900a61d5a2b7c5330a6215bc3c3867d2c7a37342f58dd48eaf15f429985310a5a1084a3791fb0e76193c267815d0eae325c0d893e48adf15bc6fd94171a9115be2f58de7282e350a1f9c24b079e14cc298879307e60fa42358cbf1b66017c1d687ff0ff61ea4402946f1b6e121c236847f2cbe34546dd8dbd2b2a52342d58f4d1afa159c2ac856f1ace4f24a6d891724f2368a3c9c24b1b82092c241824b0afa0f3c4128cbf07d636cc3c99642904b092c41294171a7520961e785330f0e19f439d964328de36cc6db848708da11fc68a8dbb08f236f2404d6430aee1e4e33f85a18cfa21046a94479886a597c90c945c88d7120c12543fd937e0a4412592c307fa120c67443fd849611ac4df92c308f200fc145846d09060ff42d08dba88f3120c69d446b937e092c961847f090636f21fecd671b6e0ff441243ff8e5a0cb2135c99d1325092e1358e0b049611e21eac6b7257d0ece22381450a820f22125cd57049635d4135828b1c15092e1258ded076633641ff8dc908d637841ea8779945e1ffa235c3b319b21de41358e0b1a16438c21a8d5f003e520c1348e0687ff1de413592c31c15092e3bc826b1c16092c9618dc8849709ac705841b07fe20243c8828b1aae092c6ba43b388d60ecc680446b84d60a4470543b384d6382c1388e0708d637b49098dc91aae0f741d9446b84d6382c909846b1b9111e61488d0088d709ac705847d08d611e23bcc26b137e382a23ccdf70b4237fa1fec7372c9d0ece2c3877884d709ac6ab42798c660af2135c3b31a0209e46e488a504d609e41ef8dc8876709e46e4826b07661e1c33e873b07fa37b41ea8de1086a11e41e7844888f309e46e483b30f0e1cec1fe8ded0f1e1e8ca6f84231bfe1ee46e7887687ab14cc298805f07aa0eb21fec4192c890ece97d826a84f309ac01c858104f234043c988631c0e14cc33e947518d2378213cc279279e381a13cc26b0a66505c3c3867d0e7651d4a378de10dd237b2135ccd92c7633641358d01076609e46e443b384d6340401f85812772381c1fe8ded0dd237841d982651abd0ece2cb85330a6201948e194bb07650ff61358d010a660f4ea37964b101109ae13593791b9109ae1e98ded016209ac2118dff0f421ee428184791bed09ae1e98ded01621ad46f0826b2b6d0f4e299852f0baa10641fe9455101109ae299853107a6381c1358d5f00ca16741d994550ffd2dd691d935704661cb444f946c915726fc14082928ac722ac2b18b74998301cc12d848c9973405c2139022967f2cfc0404cab9df2020264fd40f08bd20ee1469672891f1254210842708da4592097c12f0262026c41d418584525822097c9f904da27e40978cc5089104be4fc8185091e04bc1178cb90a36327c655448f8046005400f814b12a61fe20c2c9f9011e27e4117844919823314011812f030a233c0a4804901aa00c2097c023025e05cc2474cc5845e008c108806701d235ea660c26d13f132ee0118095011e123a65cd33113f132d6011843d00da123a659d5c701110f4665983dd07a132ce65983d907ae3a6a659d2d522bd32be098818693f304c441dd669029620ec117836513f2078a655c7ed10ed1a3e41e86610d1d327e098899292df053c4b7920e96531d843b981c4961354640b5831095f71c5c9c74a4f9bd22a124fdc581255e470a16dc2db1faa140a126c24d15f527a61f18f5093a3505c01c8cf291ab3b9470c9030800b001446a47b9800a) (ReplayFast.packedGroup 6 0x25be4d88f308adf05cc2b7494d845221ca48fc1c1000921ce38d887321d517ee38b85fd0bf517be08585ef123d24f62148004915b22b481a491da2ae3c748a49151039a40c22dcc5810b7119ce38486730881241e04788b2920b185407091d525ba0a6a3fcc1870012229c02487f891971a24a9146e187c61b0236ec1b11ab91b66340952280d31d5c3d8829a804b009448186e100121b7452a82910c12182c03488cb2586167c59389a714860b3caef80c700964cb2034c60b0c12240c01286e100121b744658b84804b1b8436e86d9120e00942cf806904e6560c2d384f080d324143708907004a00249c1895f00d20b3a483c6dd0db20b7c48e49058c1624140a686e10012182492c8265251e113a482c6e1004a173c6144903937e1b84227815b258617644574677871a228c5a0400f83765a24007867684b3110c12c48f9a43608c4b39921d03c5218e5688af51422580c5764829808e45c2022c045008653b2170cad115f20b84578423795a22be411b8af083332eec5ea8a3f164606645c948198e421c6c6534815818e4d9c3c98193181d181e5d08a33173e2e8c5cc8b15170e1c740639578807b00f43038127018224f2402d069083a41523fdc96d235d1fa6374904e8d8f0bf4139455381361e5a181c3030aa51a866d893030d6116ce2d984948b6b16046ae45b38cfe25b49bf45a18b4244a424082a28b4316841e783ed07de0f948968e83204a0a8c0b389d1222d16862d093791d0516869e7912d00f64b0c89782a307c6059c0c3869115c22ba46bc91230bd64b8c3e384211e210a8e1518d871f510a8e7ae85a105464b6476442a39f4e15d415192811f3a4de471794170b6a1e1c39d947b1f4217ac6bc8fa28b434a049e78f9c87670f64448436d87d60eca151cfa51b5a1a847d48f5d0b423b247d285b3039a3e843748f9f25221e1c33e82a31f4e4de41b68e2e85471a847d48f5d0b423b247d285b3039a3e843748f9f070e4a443c391e90cfa160411c82672c3a4ee47b880191c5e095c2ce84d5054657f45f742a385a216542eb93c70f0a0c8c1518633057a3e2a350d2c30b673d742d98e2f0d423e741f68fa70af616d2350c3cf1eba1684764919b1f4916d61e783ed07ca3e9c5ed8f9e8b670f3c2d08ec91eba361c1f78fa9114a3e722d0ca0125c616cc7d088631f4e3e941f783e51c5e061c7cf85b50a061a4433f85a127821244a518fa9083a1b1c57f8d2d192116d64318fa707ca3e7c1f78e2f0b4259e49e08fa30922327a2d0c8631f4e0fbc2d08e2e8b674b8c3748f9f10c63e9c1e783ef1c5e017c4a6842f105216863ff8791282e3d722aec5a12cf10f3628b8fcd258100ee020803b008e383a17ac79d079a16a417a430395660c14181455397ba3032245c34b0e7d058612d855c817b122c54d8b7a811714546484031832a064c61e8c050562356a002c031000a12b45a940058062022c5a480bd167600c40028a8f011613345a4408b806205845ab808b09962a3a0b0cb3b0116451c0188721151e0c141c187e510aa1f9c40b8a2908862d4407184911206241c5ac81610c264e1c95e9495298e06142ea85b30b6a0e9c9e080a526b21fec8018b2b100a154c35087a8806300c4ab587e906422d6a3f4c0310a7a113c47d8b5a8f2b4b748bc416194522d6439288f916a100c65ad8b57063a2d6c01888fb169100c601884c3151d00c659d803101d30c8447d8448817b131c5ab408b967602f40458b5a817b2cec00284bd16ad00161198005029e241418d899323ae012c0b0830116561e749b586bb04ba367c9ac809b2b2a53644d880e9035625cc05e41618636475c03d8a2902c22d4422184c11691022e5148b590cca022c1d387e904662c64018861501c22d44224879508651fa60a78a2901160e9c5ab87e916a2598425d8b488fd308a439280e30c26531c905920d102a20642d887e911d2583c17e86cd184a2d723cac96f10320bf4652403188862d245148b5916321c9411489050062583c6f487e70eca0f8c3f5403184660c84688872d08860d1c0ac879500f6023c04a806b0ece00c44b482170b621a4c91f94691ba51e561198d11030e1e5c099879510231d24ae941618452038c47c917902c21bc43af8b5b10224c7c0454c1b98fe320c2548c8897d34a6c9ae4b75937e0a4a034c06700d22602517c35905720b324ebc5971d4125864c3917a922f245c1ef83dd1d7d245e8be83e31d3922fe60d8be887971c0c33283ca91134c9cadd4875802e007c4d8809c906f3b147b684211ec9054e35d8152904b41fc80b43f3933a0fcc9fe481f8072571240ec06f1981206e027810f100e56c221dc43b2af5202620f84291d59200e7ed8ae48f7332ecac8424b849625823d4c24b21c91e4e12593528653092c194477f849648423bdc24b26451dc612587708ed7092c9da475784961dfa0ffc24b03fd1d1612587448e6f092c3bd46f984961be235ac24b10e919d612588368c070da445f457d8b7e43022b7c06926b914e63488ae48a63008c29683eb009214c2299c0b10d6914c64448ff5025e32d4223452d87d64f7a1f9c3f326b9133e4b9829288d719945ba4461893e118425043fda1a61a4a1d9c43500da0eca0f2c51b034608c40f243d38c064f9212cc1450a821c42125c24b04b211ac1e9848719b90f4e1e9825908d6))) (q (q (ReplayFast.packedGroup 6 0x7865688af305fa53920bbc44310c505164df83670b85050e30a80e115a208a41b78af70e42235c46d89a7157223a49b485c9030a1ea43f387df0146176c01a92170c76094c04483930e9a050c86781fe8173444c33f9116815f061c9dc8690815310d422380b9028a150c2a08071079102762fe8afa80930ce41388291013a4de47fa80af009209b4805911b2256442c85281e128a600143c3878b0b2a1ef414693d921f9027605483cf26f215ec2d880491fea4f8c9fd809d07e6027c05780ab015a05dc15191f50086541c1ee8787220a427c2ca85dd0fe60c8c148910d051a099487b844f20e21e9413585990f0642fc46f827881534de47fa80ab015a02a44ce8177254d02a613293791fea4e0c4df852d015e027c136828d043609f487c8d0d015245ec94040a9a20a443483891030b32019429d87870b2a19f48f490ab01521fcc1d884d5052a0c9c189427dab6e403484f910d215a0564191827d0b2a1e1c673429d8cb64a4a0ccc0e104521c94b078de90fbe16c490b882704e500ce0b780f6806318543af8765242e216471f825104e616c431740198096014c0278f470031006e114822315b5006600c811d0036005c00a80331e62086c01889a7148602f459385e50606038428980f503262ca2018c031056a0a72018c2fd0062099c9b580150036005c79880330032047419782c9043616c41a38367033213c447a84b9194e2a0406383cc89e32e7c279883e897323d418288190a26286c5008ac883330d9c1a3821b03322b541828de9140e2a149708ab08333086c0cc860709e620545a2419993ce1f9c3bb8de903310cbe13382fd05f34dac159429d85fa00c4133936b002a006c00b8f3100660064029804f053e0b0c14e82f9042213fc1978c81191a12e457a432f809e014c00c8031002a006c00b8f31006613fc0ac84f1052609d4002821b15aa4aac3ef87cb065e307c1828ac489ff13fc4df8bfc89ff014c027801705264c64a13957d260a06e433588650e22150422544f1937e167c9ba429d843616c437e87030cde13c404582750516509c14281b9079e0a7427f86070bc22f5c864833e8bc324543d58abc89ff086c27f8139060a2cda27fcbd72556001419f87df13aa485c3e59239065e2e2a14ecb3517ae001419f90c9191e39a460e403386b200c413385b10032013c019813305fa086c4b18a43017a26dc2f280e101ea1d7c3b2921710b248e431581cb84ea2422045c29316ea50c2019c03104ce006417e801b002e00547988963134d00c617e804b053a17ec0a681cb0bc20a7417e804b04e6094400c8053009e047400d8017002a3cfc10d800509fe25e40ac8033184200c414594272b020cfc864871f09de022c340891c89ff005400d80170396006479f85e1053a0bf402580530d0e0564019852909fe1c02019c04b04e60974029804f0066006c00b86b90d1e4c64ade85d313f6390c813817f118d1a1e0e58019053a0bf4a9c82b289ff001428a808b09fe0c1457c45fb839600640999324839704cc2f082fd009609cc14e825d0032014c00d81cb0d1e163c44989311945072e2f0829d05fa012c13982510032014c0278f470395025e04b947d0525072e17e8813043604740e58abd122a04e459a871d060a181c2798615199a18ec2fe87b3181e2d1c3bb81930389072e0e584f30d0e44e42128f1c89e7144c2888b468397086c08e81cb0c0e20fc2fd8b47144a254427945fb8bf6317453080c7139520fe62d85fb1685072e4f387e70fbe1ddc90b883f11ea072c93f80c714a120fe41f890f15320c145bb483f8396071c93f80c703ea38fc51845e1853a0bf4025827304a20064029804f023a006c00b8015068e0a3c14383671e623cfc1ac82c304361e7457f80310bc220fc4d689e70fce1f7c3bb92170396071c93f80c703ea28c471f8a5093cf0e049558818935b23d44878b77095a2da2487c71b07021f843f2885f10aa36843188b1291eb2dcc1828a94907f086c3038815168e28945a28b4301c21c5441f48158bf62b7c62d8c4d14c2050440a45fb8bf6297462c8c0b018e1c5432788f48bf717ec9b38a4a8bc3086c12884ef0bc22dc44c783f713ce1a1c303890f2626110c6038b3d189217ec62346878a2626b43438305150a281454a84f3153126b62888b768063308400280310e3e022c182851515f100c68648ad1180a3114018869f21b91c7e1c087e70fbe1ddc90b81c724fe07d460e8e3f171505360a6928e8abf0e04955871e853b006414e801b002e00547988f3f0553290c05e89a7136e2c9c0cb89f6853b0bf40258273002a09842b082510032013c00d8017055235a41a3801b002e00547988f3f148602f44d389b7164e1854070829d0a2625f43d942a984c2157c1ac82a88abf1cac35689ac8553157c2aa860d052609d47988f3f148602f44d389b7043648e407085e50551137e532836709bd268e1438f48921f30cc52b8c370b9717f438b8ccc89e717f466643cb8a263e5a0bdc5cb0d21006617e801b003213cc5324019802a006c00b8f3f05fa014c00c86910b9e112422782df0e5a4e6c1ff81f302f60f2c48789a30a5240da514cc0315860bfc5ec4a0183262522347d5831259137e01284de85ef1c0c16182f682f71cb4347417582ea05ec10b403b8076519472280351db927464f5803f033d) (ReplayFast.packedGroup 6 0x23c314817d04ca008c0b983c7074609c434886b902f204c41648d690c9226942b0863312821a6c227872b09e6253c4f5819f13a205643fc8397098203b48bf83d722c51fe64e180c723fa2ce23f7c46305911fae388843f09d51f468ed8a1c8c8b1c9432247b999723b62380c70115d51eb60ff87b31c7d1ea6262915a8f4b12bc2628a7a8f370d9414945db81c2220c0c285db0fbd1e0601c8ff91141132e50f8a7f09962a0a3b3cc9910d6312a022c0451ec11d8e30a871d0c5d044681b87bf022227f23a7cfe923851cf628695a28e4309c455f471f8e32142c8f0470793c20d9c2b146e18cfe1b82380cacf1cd22b0a103c599040d1b7e38084a70dbd1c0601192470e020dac8e347018d521a9c84d46f38262229a36fd24723d50cb6394832106591b5622180e88d8f0d3c00246b382624332357c1312cd502ce05980bb08811a6e9f487970dbd1a3e117926d0ff11a1e4df859e8cdf54341fd466b83fe1f4232dc4ef25cd1916070803125f1181e01895be8bff038410e92c1069e17ee3f381990eca4d322f0c5552529176e90b8bf90535133e4df809102f205cc79887d7099d156e61a834f169905de097817687e334e44d343e7925e2dbc2548b6687331abc359909a85f71a248874119842e04642ad4047a6f20f9c8c0804707e60bea023c2710bb63d548349181008e46d41ee8399084a46cc1b691950b2e09b49bf930a873346041ee9069008e062c1f883988bb73d548c091a504e246d4a5483f18fde210c13290971b060fc21f3c3e720d10fc6136912e87cf026c1f3827123690f9e1f3918104da16c41f5937f0f0246521f3c26d225e0f3c1f383f126fe46548da85c31aa6210433e91e904ca425c800889109aa124447391ac8b871604aee45b591ea2d0a2b9cb63095a2d7a2b2c5a3286109ee13d8f508a5b145c4be44e384de138a279c6e512061b9a1e5cf430796322a04ec21d018e027226ec63b26760a6a1a0c13112d501364fc812f013630c4026834088e704c427b404d825e04c402644698262233a0e5c6150f62215491c81cb2b5106a61ac82b1248256140b0804f035217fc45441d58ec613ca0e7c26301aa076c0048707063a11a406a81db009e073c971937908960024098812d1e7e25a41de8afe839f11a406a81db0012073c0ea812d0e72230c227446988d20774136826f03aa151437e939901aa076c00481310e0e14b41fa8bfc88d307740ea854503b60a24148826d04de1bf4389939901aa0024098804f017e0bf42b28449079e0f94aa482c11e7e4a5420984dd00ae15cc2398ad5056611a482b85b488d309243c6884f08d221e47388185098a4d52234c641116e170c2348eb48b8725b420e86cd0ca23aba239c47313a6170c49588ac8b873b547bd867f17b63a42239d159229a11cc8a845b5900a418a2bbc67f1e5115960278443073d14b60ed8009009e1c1caa444ff88963f6c22744f39c3e36fc75d44f1869e3252209c3f52936104a26fc7d51bea0982116c22d0456297a1a0c34121d112e62688bf2893718e411d43118f7e398416d425384a60c4224cc4210b69111e18d87b8877b055c1de42138296084a1aec5771f5508ee11d88c4822b19a41ae408d822a02321e4c72510310ce6023881e865f3b7c2274327a53623ba189c6430935023624c8d1f01190b86170828d0522455a170cf1d051e3d4214ac631027a214405f9217263909f6148952c84f317f4288826b8de657aa129c66f161108de2cb9340844f001428a8c8683c34b041a7873d0ac9050e0a18af915a208dc1a58ac515460d1c12981e1044e2bcc57a88d711b648c432d8a1084a7050c57c81e10a0e2bca11bc1e11422050c57c8ad10daa2bca0f1c85923e107860a18af902ee001456892c10fc2217c3f388170eca0d3cb168a1104a608dc0f08af50e2e235c46d81e315da218c309879b22f2531ca4880c50bf21d0c2cb887d0e9e1a0434d86d284a7050c57c81770a2a001211bc14315f205dc0028ad125821f9c3bb834f0a2a094c578823705c211ec8f3425382862be40bb80050a2a2b4496087df242e0d3c5088af50e2e094c562869f11a6121c1be425395ea0d64129948882ef2b440bb8a1083c707842218ae082ef2bd4551823103c22b840a18af906ca078c562869f06961eb413a8b75017e05da0f1c36515462bd446c81a11e2e183c358826b055e2dd40f1827504fe1ce479f9369113a1b1a135c8d90342183c78b86b106ca2bd4551861501aa0a24b0f81a513221a5c89891270562227455c82730f520c7457b41e183c20bf45688a1104522bd40a18af90e2e2a8c30a826b1bd218bc3b3834706960d3c42c885100f62b140028765242e068497c863b24724cd405f825104ea09cc958829284d7078417e8af50b6216dc57b863509562bba0f0caf514222b440a18af90e2e23a43f387e50eca215455187eb07c647e20a2d2ef03de267a0a1c8d903c20d9c0a1814514ca182c2b185c509bd050e50881e103ee2bd4993826b02b21f140a18aa284d74c941b3932706fe07840fb800505ba2bc427e819514222bd45688725255a515c3ef80bf242e0a4c129c27524722a8a0f0cad115ea0bf40f09329000a3d043f387651422094c05f92f91545094e1b38a11094e0bf45688af5052609d49b48aa283c32b4417e8af310d613bc0f086450009)) (q (ReplayFast.packedGroup 6 0x2942ba83e5205200b401bc0ef205d00b67bd80a526f2390c0168081006e222a016c3a51ef640d405293791c8607743d0917b015a02ac0ba9015005a15742489257205903be23f9034814b0e8408380f921fa129c8ab80a52272109cac081c6814b004408393791d1a00d407c90fd094e455c6d4808109ea45244b68389014a1754818823922b21bb4464930125661e1c3c780f101de1cec07e875b080610049f281950c2607fc0f144f58a1a020427a91588a1b020408380bf01f243f4253915722a23dac0f5893c89eb17ac23d914c820f041c78e4493888623e21d0c0f9074111c60e788e0820f03e487e8107227211c404081cf183259d2238c48722b1041e08383ad890a020207cc01105fa0b3a008c107002203e48a8836313b5041e148810722a211fc8ac43a184da43f2155c1670101071eadb903081f3129c07c82c8820f4564008903122ae041c2419138820f1604124878f0ea6077402793791d1a0e7c01c83cf22f631a40ae8743228103e614f903101f245642c28dcf05120a448a490a922ae17744b693f904921e1c3c585950e761ef441987f327ce5054302861b07420aac3e740f99e3a0044818803f22b216148e187870e76527489c8477229a05b4aca914909a2106c9f3828b2151004678e811d2062455c94887870f1619f43de81c7002242a405d810722722294ac089ed00120db403680f908e1041e9bc86e902163a348a0842f00be296c1d68bef22b2124c2a6886d229a17ac8a84011a5221e2c3de878f0ea61e1c01f811d002244e49bc86e91d1a45041c3805f10fe456499e90fd280e45442f5914d0582041c86341c7a5221e2c3de878f0eb61e1c39d8581007e45244b681cd014a1754a3c93e528de3dbc3028403043a065430981c7270a47c204ac0950466241a07ec05b01fa1cc2245c0c71ce511a62bf854d1399111e62f8c71088e2d2c4b286df1826122c63c44478e4e29a4063850d088e568a1c2d57514d2031c0d8838506922efc609825301b60614223c0e117550e16aba8a69018e4b445d543698d3e23da14ec22901c2162a034c37500d108be153896304b6008c1c240db81b60a745c282fd045e47f4098836886ff02fc0e5422f888e06c41bf80db053a2e144e182fd17d61fe4ada95752982207c2bc8645045d111e1b380da86ff036c14e8b8509de0dfc30191fc86ff144c5f540db8b06270c14e822f01c2036c8fe92c10fce1d941a7822905fa03dc03d81992b6908be5be8bac81b70a745c28469170a0bf411781310426008c06d84f5088d036e5c2812f136a036c1bf44f58292449a14ecb97053a30ca1bfc9c3045602fc38f8bea853b2e1417e8615053a0134097813106fe13d41b4c3690d1d13d64e18c3509ea1a2494e437f970a270c115861512ba160c49c8bea853b2e144e18b3906fe300c1ac829d0b064d9c5f545018d3a065416a437f8a02270c5ef8c350cae1c7430a88631672064c16a869f186e0d9c1bf89c30c2a30d438e8bdf0cae14044318b3903260b543528c2f05ba12f44da42d581c21ad43bf87b505aa18ea14ecc35004630cc38e89c305fa15e41a08b39172e0a741bfc5f325fa0dfa14ecb9712ee25ec375816509de0a722bcc02300d615e492a429d853a26d2234c2fd025e1bcc234865b1369218e10e8229167121864d58a6c907f514c1238ce7007e3caa2fdc459250d170e25382728b1717ecb0741ed8b0a170a057c3210d22173c348858b03da02ba413c19303fd207e6018c1506022f6240cc46f1f8e121c8c6446f88de11b42814815868a201674f84871c651ffe1a28f928fab4dac231935b24a11e9e897910f0832447a28bc34f0a2d1de68308ee3084e40f2240c48108fe140a3a3c5c50d211c862439068896312c49c68c9a8cdb1084754420996d6127c35d84a10cda08243ea470790c21c1a054d3cf015110968308ee7084a4102333c667273518ce4b69512891f27ac24795ca844f2db4113433786760cdc164460d82de0c2a2e9c0a30f4e53722cfc3451ec2121c82145178a2e09aa2c4c42120a913ce827906108423b8a20bc72123e9075e7759073084e41c2094c1d70252106c241911e83af008448189a88253120c78840a981523c141ef8e1281530084094841b084e02a448189a907be39ea054c3cf004244740548d6c82530f3c0108129223a02a455f4129a21e39dc01a83cf0042240c2c4859f051e0a2c9ea860d2b3627cc8a2909f157e174c79191c3089e11243c3854312ae150421e85951c5a199c92190bf0646248a010c9bd137e26f420b85e305161124217843500424ac4227872b086e008c4ca87470d5a1624319801704ce0a3c09482cf0c920b2492c95b0804300843ff81d7084a3b647838f0d1c2652f4a2941d79e16444489290a3203e39f43bc9474804326f482e89bd082e09c42f189bf089e10d48fa828f0d2201ec0eb804b10ea13cc20a8021011e4cac09b41d783d6075c5138b39169a498458b44f389e64d723ffc4171cee442c22488050ffe1e44a0b9016900b10bc21a9475220518ce147889a8af30adc35695d3002501e60118015003e0084047925d00f113ce0bc804b02fa008c4d8843911650f1e1b383c704e2023cb00858f0dd605cc0bc804b02fa04c4011898b052625cc2bc85bf01f2082c8c489d90e5626ea1e3c28f0c161824148828b0096) (q (ReplayFast.packedGroup 6 0x5f4025806b0e6634442c5844880d705f41058095035601ac92f812f078e14a2035c10d04161bfc224806b088221d4009406b809601b40d3823302e605f4224806b086a150439586fd0e26082c0c6899d023a04bcb00822702322194002807902b216349f883808233188c6e3869b0232128a0cec69b0b4616a434940e98a3625d203cc079188606742568c3a80f301e4616868b027501e609d83a906421cb403c80af8b8a198c3494079973204ec1d48c410c2a03a452c86851842067461d831917c2197c1b9812f000a16340578321046631141e7869b09be01e420b8501187a0c8416f87550ce20f821d4c19d187612dc0a1419d827606740bb83a9098a310a1d4c13b0752174c61643a982760674152c4c302ed067609d819d0e561a141528c3d0a32497c26c89bf1a590a96002819d0b1a04ec27e8685188611ac1528443075111ae2628142833b04ec26e872d0cca11ac29f819d185914fe294925f0a7d11ae332813b033a30b4235853f8986050a26ec13b188613140a187450753130461642a598820ea461c413b973230fc09d84bf02850a8607084dc82770574620861514b2038461f8723045625fc4c1813b00f6113c1e782a10ada14fcad1929d22d620ac2ba92170f9648e431d859900ba0a92150c1310d5e061c1908f908277310452c8c3f054213bc36f844f0ada04ec35944dd8326063c26e42a58bae028c01a808907261d343a885950f0a1d641528fbc8adb00142848c3e87531c74217831b075221642b68c2d0136112c36a91d718750ea652c80e310621d9440b853f22f230fc03d91d718760ea461686d58daa12b4621474581361b4e119831b241d1a2e36a81430ba612bc61d45d38cca067639685cf0d1504ee146819c8183143c949882d10be1dcc41587cb106a1c641b893ad272e064c9ee869f0fa60304369863902761bcc2e987448e53005400f929b046613d22e9c0df0ba51a161b385e38bc6129ca3588b12985178e394926f24d21cdc4df86e707fe009407482330d220b7c3a381f30a5a09c434d85e30d09071e39281c6901b144c4be43e19e020f82403c02d2bc905fe0bf871e8e0f0d643834369869a0da2401c4a7052506a618781a889f313e4411447987d211e20cec1310339008e1b580228ffb429c8f94047808e3b0a3fcc4a712051f464df943c8f9f00e444a47b58512268a1f0c21307c106fe0df8efe879b0d3c1e647ad90062bfa3d2c5fd15b51e4e1f18a5285b30dd416b82d90f591dfe5b584a08673228c19c4677a51622fa19cc38d067219da012c4a7004912e611984b903111d3e231925705991ce66778a488df71bec344868323611cde4df844e8e6321ec0fa95a28e4f08d40d782168e3f00b481347079b62183c1d04701aa3a0fbc31946f386ea038439b46ed93ae3ae217dc67f05f51b7e04d844e8a4314a493d8520867308a451541c78c2a176a022c82906720112011c023038d02560118094899f008c26740138046004a1ccc0230731046601181188353008c0d446cf804625ba350c0230d411ad601191268683008c1a043e180460f82358c0231e7d01ae011806a816b008c05a46a580461ac2347c02312bd19c60118f308cb7008c4e3460580463b5a19ec023067916ee01185ba8ad3008c2b4460380461b3a2c5c02312d1161601188ba8b07008c7044579804626ca208c023082115c6011895a8ac7008c496452d804620f20d3c023034d143601189128a0b008c48844f58046203225cc02311e5111e01195488807008c4754401804622e21f6c0230e710eb60118892874b008c44643a1804615c21c4c74f1bf90e160b38e0e865b087c4f34307809e577a142ca9115fa39a45634277860e09dc58841e786e2209a0f1c7a50fa1021e1968e85010e0d8c7474087865a3a1404396010102121c7484087865a3a141f28e871c86021c70a828503ce0292043c0871d0a3b347218285014a3a44243867f0102078c73a82631caa1664495408785223a3c14280a51c860f740438e8907120e12043c08701490e266e783ac870b3a2c21195b6810f1064043432d89063a42142ce91279e120c742421d8c9651720f8c6712311079e01f858123861e24421852f1d21078e7218e9109063a1414881e31d1e1e2442185812c020fb41f280a51d0e1a246a941e38a76091c747803f052238520e3c34103ed05d61b282310346146c0ba935f03cd05d61b281e903ce4c5c4038f12828f051c57381f103c6071c1ff84af18cd051e0f8812f169629a4619814718f22efc96081750fcd051e0f8812f169629a410e81e328da146462f8c6d018e06541968c6706322fc40a38793175507c663881f103c6111c61941e383c60a145a58c33070a317a142cc7703c604bc25e8c7083e312fc57341e3aa5e2b9a0e3c31b15ce0c742628c7682eb14b462f4009801226fc25385f30c2a3334b058a57141e07c405390d52bd2291459688130e0e29341a58a6c801326fc25380090e4a1c5c38e8c370ac630d2083c285004e55a461540fd8a0a0b3a07cd569050903be3808a8c815b077402440aba7ee353a01bc2d1280900b60168363206500b601696010102121c81a402d87da0f94814802d108a02949bc8e43279a40d2016c03726f20fb41f29029005a3b6c0528e430ffa47b49e09679092240b42f5902b193e108425c402d87da) (ReplayFast.packedGroup 6 0x504575812f046630dc39282eb045e34441bf801310220dc21bfc14115d6101463a82eb02e50dc65d782a70539023e00a801f011e13d2117c40518ea05045758c3706e20bac0a38725025e29b406d8baf053a0d1c1174371986e29b40a388e90fce1d94175840518ea0504575812f169e05f4631935100f6061a18bc0c726a2061406e80df000e0e4a175cbaf186e29b40a382fd11d21f9c3b2840518ea0504575812f169e0bac63141418282105c0ae905306f24c3a0a0c41702ba051c60b8141169e30dc829930f295e1f7c90b8317095e31aa0a0cc17080a31d420b82fd02ba414c1ff8c6b028230dc987837114da088c0a3836502ea2ebc63780e103361d5c8ef837e882f106418e8416883329b40a38c3711d21f9c3f2876508322ebc1bfc37f25f110665368147186e23a43ef92170fce088c1b28359169e305c5d780e11c7e079c128813f02822fd49b58c6a882f131463d440b861e4daa18bca6d028e0c5c9b582512c522eba202c53d089d079641d81e487c3051c533923917510f1e21b8f3b0a32112a1d6c05d1f110e2e11c85970aea505c45e84550f0d0db636480a486d7261c4ac42fb875a17c41d042f58f4a2b7a0fec3a505e5070e0818136837b52342d5866926ad06deb32852883672214732908a82f30dac2f14173811a061a0b6cef11de610647764129a5020122093c4ef079613e40d19388820341dc8a78fec815b383c2108e4881471f9c3ef8817242e4b5c8009296809b2a7c0268b1481430fd41e881468083408c1ca80410f7227bc2a6857e80cb0ce4657811680c710d44c786bb07d24a340b682f480c34f3c78281290042548423c8f0700c209c4031826703ad018e1b98ed91e0a161c032922d1ce21e1c33e84af2001018613889f48083010478a4049800609c41b9400387520dcc1e3910d202e152411c800303620124782803f01420a8c0dd81bd036e43dc143909f0146018485f80ff25221e1c3c7878b0e761d6c3de80ad220a5484a3c946f10ba018c4c680651b6902b6884836d22060e1c3a0806507c101861d48373202e000c0d880491e0a028415181bd00c2441c884816d0752405c1b98549078e443400181b100923c14030910701420a8c0dd90f7050e427c2eb968d24860c8c948878b0f7a1e3c3ad87870e7647a49eb82d1036e00fc882952128f251bc42e806309aa36d2030c3a906e6405c2a483c7221a000c0d880491e0a028415181bb036606dc885810100c1018e05187870f1e165439d875b29ba51bc066861b0f2a18ea030c38b21ee0a1c84f85d7202e00fc11c8d9104ca24a4838968f0f0e16643c2933d0c7a0184031866a81430ea41b99017078e443400181b100923c14056910900420282056d01700923c140568287213e049c883965b06ce14ac04d817c824f0f1c886910b024e405c2a489290f0e18dc88741278b320f82056d0170a920f1c88680491e0a0a4c132907112521e1c33e873b015a2fa4b2d83cf07d6441c4489102815b05e40b984cf0bde51ec88240a1838243dc143909f0bae1454959400387520dcc1e3910d202e442c0508f05000602b402482a303b203540e980430e6a14c4ae191f50d6a440c3c780fb0b2e1db409384c51255000e14690f70512427c1e3910d202e152488591090d9a000c85f826520e2070c29980b122060bec15181fd08ea541c19191070f0e26649eb42fb821e44c41f941c3a1ee443488486cd202e44140e1884d0f22339a050c3a906e602fc17d91090042101414390f707520dcc1e3910d0d9a405c01f8549221624a4a85878f0f1a1e2c3ad87d90f7a03444d780a10c4a17241ab4405817e0bec0109017007e0f1c88693c5213d0bee80b803f078e442c202836d23ea440c2cb82fb26151016886849922090f861329070878f405c2a4910b04721cdc148828b1e0a427c01f80a3137e0a3c87b94a70f0e1e3c33e873b0eb60f1c068802120ba1fe4222842f1b8e0f8428d82af025e11949c18265220e2b04838838b220a16642ee840508ae1e121f0c2cf0e6e02345f443c785223c1439b910b03760a8c132905d00d641c4217935d0b32015c03691f5075e440a1d4d37906e70dcc73b83a906c63a021d4ce4106e639dc1d48e13078e39fc741867f051a021c3648f290a9e4b8c1e7892a87530f1c73f858106e639dc94887870f121cec4218e83075239ec33f947b1aa60f9473c43c786e64f3c73b43a986e639dc3748e7925221e2442185810a5e3a0a1c0c42117e50dce2418e82841751bc74a41ab890612520d3c1a71c3e386c20e8e22834f20243368f1e833b25b413d87fb083e46820c4c61d0be105f618d808c82331c944a440958f2618ca046c1332c0201ac8eb823324ba06240a684f5012a51b492f84490dfe046478487ed011a1d5208cc0db02320f4404687be823350cc088409580d608cc09984f5012a05343cb81892c02475c2a08449023205f44cb948d033a0f4406d88ae833b10ec47e849d0db61ab4324417d889204640358233026613d4097872923ae14a45b2814d0eaa1c34139411980d608cc09984f5012a04bc39491d728661a1c9dd8e97023214a43aa84090e0a15a208cc12f0e52475c9dd8233026613d40a6811906ce541208cd4331bf2280c05986db0525025692e91d704661cb40ce869105be4e6c33084490882102c296406b8466))))) (q (q (q (ReplayFast.packedGroup 6 0x142c50d85fd141a037c416885f0f32048c50540e386ca050c50d8025143e17f40aa872d028a144407481230cca282c751869f0722285c438886901c6066c3ee87cb08a20ccc9b687690a3a09d41fb8571026a0cf20aaca1d1436050c2fe871701d2048c36b8a0b10d221bc25e88551432130450784431426184c20786790ed505160a2811f1435051650a8123141603a45068a1b02aa284c3098145259505561188a1b028614441c888710fba59c450b851b0346110c5079309072e0d9489b414585fa28540a288fb142a12ac50741458246282c34f80e9141a0dbc50d8717143a193c32a86d110d219d425a8613141e110c509412381d2286c50386150246050c0a29237142d05160d0835f266a146c3da9488824703a450688ed143103a650d80e9023f17f40a140e981d228642838117143655dc50340e9941a0d2c5058347143608c40a185fd140e03a408f937726560abc09a8a170b16219c509411f8286068499a8a1b01ae047c2c580b51426219c1ea8a16823f0a240d240e994360d1c1a58a0b140e18540a185fd04620dbc38b890b023e035c06a8571074a28540748a090cbe285c34e877a823f08c41a58a0b1216286c30a81430bfa0d1c1b787170d724cac50b869d10ce284c08f815702aa28540ad8a08823f08c49bb86b12b0a09fc62b844326ba1e6c31189a904c2170a071ca1b0e2e051450640df9436286408b897081bb073c0ed82c881834b840a1407d81c6184c392822906de1f9c3ef87e50eca205c42a917908664e1c03e85970bf217d49a085bd0d32210433a867d0cb20ec2015c02b023e0882015d293105a1dcc11580c1024600aa003c73101ba037c003812108620e4a12cc3b529a9092e063873c835f44849cb416580920dca0adc65f0ef5009e1a385e2804b0094395802702b606bc12582c50dca1aa40b293292ad20dac98c424b8636056e0d780270a864ca40ad960100a6110c1938027035e056c94a855526f24f3c13996010a864efc26f415b84960d9c01281af004e1464395932902b651ac0be95690bcd092e0b28025035e1cac994824b2ad205f49df83670c921b92125c165004a06bc01385190a8613bc99487a1011e273c1259521010105960128164849700641b395de811f023c3384025835e009c4df817d004908b67068e37084238f2102d3c12002424a0f7c96d20c904060168087014a1e0408041afa652009c28c81ef040a0d9c2538c530e561b9435386a92a0a0b342a181af05264f8c1878886835f041c0d791d305d2085a102c31b03df0d9c1674191ab2a1e743f689b908bd056e01383c728d60962013c3670dd60d9c2f1872b123218240ad81910fa21054013853524be11845fe41918c160d9c48c84490322100439581ef088208142a241ef86ce246422481910ac60efc0ad872b0c160d9c48c84490322100448d831083230d9c39583f882b70d9c0ad413b8ef210a4a7d41198de6216a076d4412b723232040c143000a049403c8159098a32345388c23023101fe62c807f0276020462e8c55045a25c441788550c622e82040c07f18aa297c62c813b0ffa2d140cb8ba080ff06446068c5914be310c1258b45013a317428c80c700fe0d1c16e89bf258609f461a407f84962d1462185130322303462c8a5f013a317428c81ef27521dd48ef807f010204949318adc81030d9c040407f968a310c2898c5d14be031c9318add2ad21e7c78d82c31dfa3d3c77193510c7201fc076424b94be04bc56e822318b24ca462e8c430322092c60641ef98b2297c6218191181a07bc0c98b4526523174125cba10c6204f442980bf10be4cac1a38390832331640c88c5d188606b435b8a5f1742185407093670c622d144289217053609d41af834283231adc395851906c21b9a019c9b70c2a290c070837500661d7c3b2921710b238fc317867505ae19ec5f340339486088c070803281ef1854070837505b20b52062cb27043626dc30a8a4301c20dd417e85ff15ba2ad446888cd0846195c12581910ef6477c3d885f501ea03dc06282a0884726dc30a8a4306ea2b7455a865705a9102e05f81b516ea09d4034429193ba2aec60041e9936e02f430a8a4301c20dd406d8291265208c44d3840b053607a413a82230452587c4ee8add156a0bd434b87150cae1dea205c61501c21ecc90b876510a21a549be8631162107a64d381a106b226dc05e86151486038417e829b1c7e09d412881a503d202fc205813d13b907a60f482930d0e09cc9c187350d1d102e05f86b50e6a19121cac19915b90a46593821b01b60d644db80bd0c2a290c07089a70bca03d43af8761242e202c14d827505220a4c2f9842c8523290c05e89b7134e1794593936706b20bf49fe86450522314c4ee412980860fbc2cf40438092010c1f786890ffd010e1f780430a060b2c9428cbd0236192c132840b2a65010e1e7804307de1ffcad58265211d02461ca87b9104a108c6e7901e809301ec0248395137e0f3c094848308fa44bc4579025225210ec048807b00920e5436787a72b6d10ee03d80492b3a2294788412d8e1e04b435a441f85461a0c281441990ca05649ba401d83e20072127cff1049d105e71f863b2a9d0dfe182814286e300d402e924d0dc10bae9cb802b053e563a0b9c32102e508be0c3813309e905ceb1081728283051c536840518ea) (ReplayFast.packedGroup 6 0x30419986b90e6e0c84015829304fe0b3c19986b9005604ac00980e786421e5c0bd87470e0d0306035800704962e8a05ec509024a1cc2035cb9d000f05cc03580e704d6001c05e84bd01822c7c49b893b1476068c18c8725025e4ba41298b81060223a43f387770eca13045db8513062e063c09081c4825f05cc0358007097a28ec0608b1f0452157c3f3880d176d039e0358173000e02f425e80c1163e28ec114831b25820d3c3f0885f01ce0b5428a8369178e05e44bc835917020c0487d40e780d605cc00380bd097a28ec0608b1f25821f9c3bb82290fbe1f2c1a7831b09de0bac0bc8359242e1f8c3e086b9034614944bc96671b4e2e0414f82750602130417183e102ca1e0480a40c1819202f603581a302e6039c555406b80d6068c0b98aaf025e09e2035c319054a01ac25680bd025e0c6c119809b241e2c7451c92e1176502f60d18319004e030405e844302ee187c55240bd8346009c152864f02e60bf405e8175155213ec4a6834b06b503060d18027004a030418c406b834613042568aa1174e0c6c8eb806b13250a9601282a509820502152c02503462ac4119831b0136483c2568bc48347068c152802502e613145ea42a582e60a920d1c173054a0c64172817303464b842628bba83470d342628319044a05740b98b23179208c41b281a30a3659cc995931701aa41b40e78bbb07da09cc0ba85fd0b6202f4951434d86320b940ae8173098a2c8c1a680bd11d2130c3f28bad10aa110c5de900917750d360b9830f069a2f0c1af835b86b605e21afc66f2ce10d36187953d0f3a05e414f834b26e20fea172c173098a28fa152c4c5000d09e60128173063228fc5918bd525c22eea003cbcd000e0b92135c2e5179d05ce0b9833d080905ce13c833d174a09ac0b98279054905ce0b9826b84f22eda0b9c34d063205cc13c800525821f7c3e5834f0e5a0c7434281f302f602bc1d0826b25e605e4307835906f20a041008b7f213a08bc17f80c084d70c74057817b074209e419e8ba5069a0c640b9834f25a62ec416f92c10fce1f7411482751afe4ae45da8399080e1c440c486650be609ac2779524869b28dc13cc17304f228ec18c833d146a17f410f8a21025e009c288822504d60d2c518831d03423c5c307852d0c6a12dc51c421f8bfa087c28b4279867a113c18c817325c208a419e834d162e04bc5508279069605e418e81a11e2e183c2968635095e2e9a1a6c173069a0c64970822904f20d2c0bc84c3071a2a121a6c319045204bc13c834b02f20c740d08f170c1e14b431a84c309562a9a0b9c685067a2f3c0a0817309862ac219ec5cf1bc5092e25e824a86330c645e98025179612f43428bd086330c64556833d098a2f4219ec31d06322ab447d84c3028d0c661a68b830d720c641728bcb277e0cf40a34319869a2e0c35c831906d50d361af836f069a2ee21b7c35f01361ae41728bd117960c6c8eb84ad17810d7e0a3833d05a21c6c35c8a3d06420d7c590834f06de08cca3684ef071a05e40c98d1103e60af4ac78948871b08cc117c3211a222044009822e86df1ae41b5c35f16423ffc5e5435f92ca04bc0158bca869b28f427b8473023a2c8406383cc867b13045e8402b805605e45d1833d164a0b9425d814108e612fc558433d94820d2497a402b85ca05e41af802b147a24fc4a1865d164100ae1c6817906d60cf44908925162a0d34015850f25ee2a7c415882d06421f2c3b982ea867b141c19e436b94663ffc510435f85ca0d7c25f802708e612ec51a435f82f2141c19e80c905d10cf61a5904c85d312fc54f42e5897a0cf20bcc179172612f45c782e5162604bc54e8b9114622e1c2668b8917163fcc2218b8c85cb28c45c882e5172a0d7c5c342e582f22e4c01284bd171d05e61728b8f02f22e541b58a9d01920dba0bcc2e902f22c4a1b7cb131ffe2e1a1b5c2e5097e2e3a172c025172a0dac589831d025e2a745188b8704522e445c585fd04f20d1c1b78b7905fe04fc1c795e90fc61bd43e082e5053e0b221b7c31d0ccd0dae5c38b9114620d7e9708b8a85d32e1c518802505d22e3a19ec33317a9092e2f18006802f005c00f827f0c51001e073815d06be00945e88945128e0cf45918bbb0a121c8c0638627000e092a1b0c31b0e6e083c9628267065e163a1afc4bd147d0cce199833d8192039a199c333097a2c8a199cfff062312f45d040c19562030454242e98bc60d1c97a42dd84362a2c5278a9485b32b7454b8b111cd22b2a16bc58509490b5696087e70fba1ddc1a785150d3a21cc8f3847b09a50abe165829f059e50e41ac80ee818b17f40a04033806603120cac671030d01a65a28ba118b2313c52f819501c2185403442a185da0b2214dcb0f098a329a13ec3db2b6e458a115d1b507b64652110d03d0dc6411a0edc17d089d07269dd92a10d1906960dd83d328dd02ae317862b0c2202aa0cdc3cf2c01056ea7b8b0c82af2b5c56d81c915a5055606385130eee1d9440780f5085607d424281c4828b13045674123a1ce116c2bc402b83261c5c287802a823f53e4a7f936901cd03a64e2867081c73b9c79a95172a45037e16285c0804f286c0138a1f140e037c5028a0d069e047c9724027804a28640a180df140a283407180270c2d038e25e8a1c81bf050c0718a1901be287c52a888f1419037e0a180e31432)) (q (ReplayFast.packedGroup 6 0x86004830f05824f5c43b4009804204b40338009012e00840968009011e029c0508231026a04c408781b100ce4cacaca806b017235a42b09433022a022c1e789bf013e02ec24789a705e2369205cc0210462019c0b981a104fe16fc038857880d72ff42e385cd16ea0c7c03540a78462043c0bd874705be585439681d10e0e221a050c021046204c4033804304e61a4440d940526560fd4aca820917f9023e0048021025a019c047809783ba0a24233408f825a00240478737004204c40878067052602e457f8ae50b8e173403590c505060fa432d408f804204c40fb8067008609cc348881b014d0026010812d0262001c033881301ce199c0ba823103221aec0048267011e07744cd890c811f07dc09c804328ca091c3c787530526509c58182b32a4205b43be8a52801308c40ba81910d7604d40988067008609cc04782511036096c0498f2105161434781809700120282073c12d004204c439b80b9011e138c57f408f826a019c021808f04e502e647d844e814f043c39b872f0b1e0a4c05b80a7066e169c38340a79f86221a047c58f05de0bb420185bb01aa3592035c0b70e0e37ca010c0b9025a01ac033804300421e5c05380e7004a08cc8eb8729011e118c07c80b1011a171c2e685830a521efa07cc233011e04cc07c827f0d42023207cc0250c9235a42b085592866022c15d89bf0b0614a420c40e7825a01ac05c802100ce010c3cb80e70512269407c82b929120d0c9c987030a4a48ec08840f98e6e029c03380430f2e35a4a1983cf11c2139c4ec856b0dd64bc408640e78e6e04b403580b90042029c03380430f2e099c14980e705724cd413f86a5032a11341e08c6481cf010c39b879700ce35a49eb94270ac215642c18523083102f63a194b720f5029e021810f0b9e0b7c07385d1110d00860968067060e029c05e80b9025a01ac03380f9057205cc145828104fe1a940f488892a420084a6d88ae82e700940458623052503e60338d690ac2159c07c808a814f04b40338307014d04be0218a4313ee26dc07087230c0d029e39b80bd017204b403580670526029c15c82810d4a2b9205ec0b9025a01ac087806702f6178c2e282df017a4e6c3968505110e24041409489040214a4b0a40bd825a019c183806b0e6e02e42e280670bc605ec14980b7218a1c1c05e894e8173010c139806b06a209243c78753280a0944003869107a20fd405080db0c2a0dcc01c84170f5e485c3e087df025e0574a47874311d202e461a412f81b6086cadc845c814f043cab48df280d701ac0968067056a204c13385b1025e009433380a7027326fc3119430814f010c0a68025014e2af41838025166a2454003829304ea1eaa097c81304ce1cdc09794852a0251ac3ea92f1129d04be27182671026029c05e868515fd02f609c8b33159a13242e782a6814f1f544a7406b825a001c0358043029a09cc17782ed00ce0ad440d88130086053410d80250d2209cc128812f0be626fc05e9581014d04be12e858f052616ec93285ed0bd21c442a0841880d7001c39b8339025e05742c78691008609cc176825b04ba0b440338813056a16ec0ca8283052602fc058817300d6541417d417386a209243c687c9008656044f1830b21f24032097c2350e6e163c348804304e60bb412d812d00ce204c2dd812f0b7e013c1499427083205cc3d6956e82e708d410b872709b6469a097c7d71ac904b603382ce80d7010c59a8abd00d62452086c4532715019e1618066812f0f4468587c32c65019e146806681270bbc201406b81c203d438e803080cf0afc1a2806b137e01ac1e78043008a0a7c0c591c30f1e1d4c0c38067244a23ec45080890002423c133809306b20d941b382d9083e122c39c40938086061c912814280d70a3c1a28043030e019c912814306b2024c04b826700d5025e021827307a2342c04a409386ce0aba033c8150087019c04d804303b6019e0218b5500ce024c021804b025a019c0978443012e09c44df900b04921e24421826d00f6059404983cf04ca010c0258173021a0d94286879b003a05e4319410d826e325cab48327021a150c274409d80f204846108a71191a456c14e4097813a019e021935d00da019c2b783f3025e112494d836504624cac4a98545012e47ba097c12f07de113a097c73704ca09b41388043009601ec80582490f12210c22783cf01260594096812f02e605dc1b2850d0f36007438081799cd605b60d9816c82ef070c154417384da0fc4159412f889e027613688fa808709b41388043013904861bf8078813b4cc404e40c19506087c51640a7828e0c240538ccd14ad02f61538abd122a2cd449a8138806726dc148830314861c5c34f829d00650276167835905960994035d27d10ed013613a9239000d00ae62883f48027009439b8fdb076a09649a181bd0dfa19cc26b8376800f001c0158ba1098a001c009802b17422a7c2608b97013612b43698b9a80570cf40038b970986001c03c8013004a2e8c5cf8a330a7a013454f809d046608bc0bc4013800e01ac188800700261a145d1401380d6004c35c83590055004e03580c10d7200ac1998007002625941744013800e01ac0608013146602fc38c8b15024202f454f4121818201ac19980130d7200ac1448007190a20e4090401380d6004c00382e8824312a45cd401380d6) (ReplayFast.packedGroup 6 0x3dfa009d37f008e506c8ca400980aa004c17e84a705820c7418d830f002a0a244d2801705b6002497180d50306269402880bf000e00742bc81e315aa03841e48184803b07640e980d5000e01c487382b702261fc41da82b303c609dc56a8229052a327459f834b1591005e00a828900aa004c18789a50012129c9e781ed04921e1c2ca82c102a246ecb3a93e30ab2027c15e80290646005c2948227003a42d47c2847b2175015e033937a803b3ef43f98fd1090e469200ac013061e0c6c18e82c1094e001c02a8803016e00543e69011003a0b6c08d9595265e13ac08584370872110c11a872f0626138200ec80304ea129c00493cf05fa010c16d8cab2b2a4cbc275801d0dd202c200ec21b028e05040378057052a289a00ac013061e015440180b7094e00249e781ed04921e1c33e831b063a098c003801500fe00940c1946b2a0a08d400e844b016616bc0518463218a0e6c22340a3893e22d200ec0b700e20074231916f07760e6c862401d8a46276400e942680ff001c009831d06360c3c2538009279e07b412487870cfa015440180b7002a0b0403f8c09118249ec1f2844b011e128445a408f88c617ac33991bc80ff004c1878055100602dc1608521000e098c18e831b094e00249e781ed04921e1c33e878d0fb200541e782fd043614ac1f284430a82042c4aa80c927ae118c1918491011e033406085df098a01fc64980a30141030610d80e5004e1314060807e81cb1a8c30a82950bb60d4a066c7a90285032642484ed0bda041a00ec2b91092042c1dc83b7003a0e6c932401585820bf402a80b90a4200540f2844e81730094227401584360154004839f073a15642c893cf00861484295801508c611142a0889f111202c40a381410c2a17f4af4939c81631304261862114b5005600493cf0a420cec1cf801509da042c21786e90872111440c89890922487c1eb93ec81430f241c1409781c20394066408fa79e010c08080738556021a037c14700f24da45314069856e090a033c4b111320a545ff40579da606fc3648502802700241b18009279e010c13980130752025c0f6806900ae206c8dd815d03361554a5c8e7080af00249e7804304e601a404b81ed021e014c00983a900aa0a4c05b806704fe4cd4873805700de05740cd8e7080df4f3c021827300e601bc6f1800701fa26040c187b50d96132ca7c81c729fd01a600493cf012e378c08780530026010c13980550562096c17782ed0afa01a483680b11f1a053407392f1079614ac87d4069813e4f3c6f181ed075200e4123878f0ea6010c1398251000e0dd414980ef04ea509c03280b902ba066c657948f0112038402d82990f66485c0ff87df0c02007c4f1937f0e721f1c0da842105e1007e03f8068802700249e7804304e6001c02a808f059e043c050801f002641b40a880c9004a03e430291d7238206dc92f40f9804a26dc521821b01f20a42064d3cf008609cc8368151051202fc0298007025e1e5cacc8705065d004e0048055011e0b3c050801f021e014c9e7804304e6001c149827504fe16fc40e82190026060c0648291136e290c07cc295134d004e9e7804304e601bc02b87290432007c19193cf008609cca0281ed04921e343ec805304a2001c11a815d033639c406d8087089603e435c950500260d5419783f7021b29e460d815501c21ecc14c40f98086049c4f286fb0dda24ac75c401fa79e010c1398d690ac2159c2ac8261003e46ec98c40a180124f3c02a808f059e043c029804304e60ac412d82ef05da15f4050814d11fe03be021814d052625cc11880fc8143014c9e7804304e6096c2be82d103da09243c687c9014241b43eb80b1046a057418589e325e2039ea82832e8143014c9e7804304e6096c2be829312e6028406480b9a37e2b92050c053279e010c139825b0afa0a4c141942705a207b4124878d0f9208d40ae830b13c64bc4a828360812f0154167408f8012022e9e7869080cf35a46f9856127fd01561478009279e0afc02182c3068e0d641b38365000e1a440c3806700aa00ca033c08f00110156146808b0012001c050809700124f3c15f804304e60bbc15a82c306b2054c22182db00124f3c15f869106ca010c161818706ce027410d835904e607b412487870e7609441a3829f0a52019c268841f26fe1ce402a838105ea4c4c092857281430afc02182c3030e001c14691b706ca0d9c1ac828700124f3c13981ed04921e3c3ad8251053e02840778147028205a45f28a890c2a17f4b4787bb035e4f2a050c28d00124f3c15f804304e60bb416181870d22001c1b28367014256542318d9326b21ba421e809d0172069c1f1819c8173136c2228216814300249e7804304e60bb40c386910efe2c0a047c2a3090e1682045c0090116023c04bd3a508c5023e1b382c306ca14ac16d408b857e010c161818700124f3c29c406b8c2a105a033c36504360d9c1ac834705b201fc4f387df242e019c14d85b51cd2309a033c6151c7e18ec0fa8a8303c228b202ac9e7060a1f7c79c8284809b051c021802194d6066461a40098012129c02182c1008a09bc126878723d20c3c131818b00ce0a7c01087ff211e205418a92272b5651cc3c094b12a52567c02640218012129c137858f061e010c160806707a2008451782b7233e21dc18a8289218a09fc02a83c321cd))) (q (q (ReplayFast.packedGroup 6 0x8542628dc280bb129c004800f007a12cc00e82c50b02017489e8f2f07b6458c7c0929921610176253800f007a002425980392b861e24421878d109e0074162863900ba1b24328405d8dc241d2022c3cf08920f4421a8094807b098c03c82fd003a0c6c0a1831d044a03b402e87e510aa0b1400780392b861e24421878b0f7a1e1c39d91e90b0200f4022917f10021c94055404580ba1604004804500fe0a5c797827d25323564858405d8106133453840458b02002403f8297210a3cbc1ed916d25320174a3b403d814a41d4370833e803b003c1378263068a010c4028043008a570c3c48843003a059c3ff858107c652dc847401d9f82140c3708f74802f2564166400f801e005c00ac00901ba2582007c01504c64f3c18d84a705fa0024021800f010e007472d8e6f1d7e38842c0853b0f0e19f400b80531d821b246e1803d08da12b42608eb3200217ac64b8cb70dba3aaa01ec0431d821b2429d878b0f7a1e343ec878f0eb600fc2c080091cde4a6475c8429038221b401e80cf01a20d5c2a693692231007602184a7001e098c00e95171cba005c023819b0419007602184a7002a003c673878910861e2c3de87870af6098c187831b063a0bf40048071002e0474042807d084258041e783e518e617dc00e867f1cbe3abc75385eb0c8208ea03ec07900fa4c9401283c8810b010c04380090112360421480851d7902260218087007e00f4312807c80ff353c36485510aed01f603c8143044a03b43f1876f02e207e409f85c9148d01c60218015001e021c0048e11010a389201ec043049e26bc75e400f802a098c9e784a7001200e401e80a5048e1e1c3c7867d0eda003c8788f51212601fc7f192952c0215641f29191079e224410291a909221d3a007c039279e005401e82470f1e1d4c3c38595014a0c6c18e80090b02003c038807d12da32dc08485eb070e017c9e482cd00a64a54b008557079e022443c80c30f9e08fc07d91ab216e04dc05a86c90176060c301827680fb005418d831d05fa01e40a1822501da13143f28c8d005229c2038c039048e1e2c3de93cf094e09ec7a98d4f08da17547a285eb1e79003e01c93cf002a00f412387870cfa16540528263001201f40078109085225b465b93c9212242e4085805f07b21674a1b400fa79e00f400a80a50072129c123807d0b021e2c3de826306360c7400480430eb2003c02986eb014642f48c4807081474f3c6a786c90baa11fc8ce8277217202ec374810b28fa0f04091400fa79e005401e80a50072091c2c0878f00fa1d6c0f580a302ce003a051d3cf123e3f7203ecf4b08fe3d4a038d1b1039a468a01ec03904c64f3c253857b282e1e1c3c787890cfa1d4c4218017007a58041e793f507ca08ac1069086807b005c03e94170f12210c3c787530f0e19f42ca857b0072005413180092c020f3c038810908420f949fa803d2792028c84480858d920212051c6e1230e462485940858c7215da038c67d0af600e41f293f500e101fe0b3825480fb505c3c488430f0e19f42bd8263279e0c6c253807d002e58040a183e5045612bc9e086e1210d01f6a0b878910861e1c33e826306360c7417e8239002e580403c8143079e0f9411280ed095e4f040389325098a009422185b9138229c463e807d192101c679b86e11ddd01766eb946e807b450c1069076802f00241668015851a129c9e782c5008646dc126878910860054038803d00ba010c9e7807103da005c214842100fe3af475785eb08de3ada03fc487045a1ba433f8d531c6901c60218047090e38f201ec015279e0b14021803d00bb38ec2438ec0807b00549e784a7058a010c8db824d0f1e1d6c3c387b723d20d1c131831b05fa002400b803d052e397c28180ff0b32120403c8143044a0dec0af87e700ba154431f837d25650176004829700860ab43c1807f1d5e095c3748ea6807b0b1402191b7002a098c18d831d090e010c71493270419005e0218e25090e383200ad3cf094e0b1402191b7049a1e24421878f0ea6005c02e82c504c6129c00a4017807a4f3c25382c5008646dc126878f0ea607b41318009002e09ec65b8109074e017c03885031c8e24ca038c78700e2121c7be40718c7208ec2eb8287090e3e1a00bc03d279e129c1628043236e09343c488430f1e1d4c3c3867d03da098c00b842100e2140c1d6908d27ea1ba4844407180120424210863900e21b8404284870dd23de2042c4871eed005e162826301460b14131801680e30e1c1c5403da79e129c162803d016201767f184872369005600a9097075a140a00ac487002900f69e784a7058a010c8db824d0f1e1d4c0f6826306360c7400480b100e20a5c84a8f530a0601740b380ff1266130404288f1007901c605893cf094e0b1402191b7049a07b4131831b05fa01c4243878b0f7a1e1c39d867d279e3df423f8fdd00f2050c11280b31f9e3dbc472946e81674f3c2f586e91fae0ecc7e440b1858a0c6c058850302ce050a03fc09703ce01fa058c2c5008646dc24393cf094e09343c488430f1e1d4c3c3867d03da0b141a38263061e0c6c18e83e327ea1b847bb83e50209028e28183ad1de9005e243801680ff0d9400240718a3e3b42037d40507ea036a033c3e51b09015603c8143044a37a40418a6e8053072c003401d808623746a98e58802f1b8476340158dc2) (ReplayFast.packedGroup 6 0x3c1648347059616c4000837306ca0d9c0038019089e1124046803703aa294c2228046806f086c007804300020dcc0048079028602746f482ff13422fda00ac00f008600041b980091cae399c44b8e92801b003c006800f008609cc0008009002a00dc41f87870f1e1cec3d18039079e17ec021842f086a294ca6f8e9d0416385a01cc015001e010c0308272806f003c02182730012019c00ac043002a519441f83d107ea00dc3c787a3007200f4a6f403980860f44007800106e63a4c4658e9a802b010c00a800f04e60024164805306ca0d9cb0080390a56150c221804f064d00e60078043002a1a4413981ed04921e1c3db800905920d941ac8367000e58041e7834700a600041b9803f009a013c04e80331b020b446898c9700723872027c14d0466480c2aa84de809b002400782c906ce0d941e5403f801e010c00083731c3e3af475c8ea1007e1b6201cc4291d6900de007804300020dcc75f88cb1d49007609984b880030004009c00f001b00243264001801e0024164828d00020074009800d006e0fa42248435035500de007801d006e000401c818b23861e343e4800904ce0162000c00f006e007401c818b23861e3c026878910861d4c00482c9068e010c48b937f009e120c0b791b500020c342a3930b0b26584a027c01d001e010c004803726fe245c01c818b23861e3c026878910861d4c164834700ba45f2009c013006e010c00e95090072003c0c591c30f1e1d4c026826702de32ca026d10d090644ba009c039006e013400e900b23861e3c3a9804f0f12210c007805f0906004a030c0091b09017e8be918106ba458200ec00f0012010c9e7827300ce007401b800f279e4dfc01c824d0f12210c3c7875300120b241a381ed009a013c02ec5472616164c0b780012c260c32006c00d008b003c004915c801b00dc01c800f0012011400682670316470c3c7878d0f461f2402c94df006e002400780390316470c3c687c907be016688690d72106017c8c0400d806e00e400780090086402c48b91c32b6e1e1c3c78789221a435c796917d02de2cc434487b70ea61d6c42180010016003402c805b0a8e4c2c186854b01e2034415681e70b262164ad4404f90fe4642026c039001e091c3c488430f1e1d4c3c3867d006e44ac2bd805c808b01341f280070012003c1648367068e4f3c348803726fe00e40218273048e1e3c3ad8251008a025c646960b0e2e013a02ed12b27ea4452026c009001e0b241a393cf0d2200dc9bf804304e6001c6c28bed0099011601b89e90012003c164834700860b847878ca901c500de0078009006e0b2201ec0b900e100de146805d06ce0d641b28347007a00e4ae1878d0f92003c0048043050e01140388037114a0424030826707ea4a342d68459280a220416895210b661832030c03d0072570c3c687c90f1e1d4c3c38581001e010c139807f07d2175c05e816f2206443c24d81d6806f003c1b3805d068e0d941ac8287008a01c447d80070072570c3c4884300c2099c39c80370a8e17f4027406186ce01740388365002a00f401c95c30f1a1f24007804304e601ac030801913d60fa464b95c902ba252a022c007007a003cadb808300fa09441338691008901f601c95c30f1a1f24007804304e601fc2d8807c810756dc01c95c30f1a1f243c787530b02003c6d2806b1e5e3bdc683826719de05bc74c805900024ecc1864071818a051a02ec28d079e0d9400a8347007a00e4ae1878d0f92003c021800700ba16c4133844f011a0154054807102de0b74063802680ff0024858906b2132017c84f407d8072570c3c7875b012e0dd43c587bd0f0e47a42ca8581278e4f2c425838913be1a7c0c9861523e21c5c07888510ee2485c3e58e3f272a0ca42cd936280e30f7c035c0091e5e3bb47828efb00bf1a0c0b7944880bb0f3c0078009008609cc6c283d0808f10e44e4403d807a007400780090592003c02193cf000e09cc12880392b861e3c3a987870cfa0d1c1b2835906ce0a343488037008e011465b842100ba017c3a19313240e05741d780c70c3216d44718b42808f00e40078147009a01ac3a58762806f1e343e4878f0ea63c3439c887f02de3ccc01b830a807b00740078009007a0b240078043279e09cc00382510072570c3c48843068e0d941ac8367051a1a44022805d0a8e1ce402384210a564c4c2218a75018e2d8202ed3cf001e1a44021827304a217f40278739008e10842959313088629dc0cc8c48809f003c0218a8303323172023c73908521bea022c0392b861e2c3de878f0ea6160403c8005065a1f7c90b87cb00d6212c0fd92f3183900f6b008014803b066c00ac00f00120b2a007c4a7002a003c00e8483008d00760078015094e09bc1318483212e09a48da400f894e003c02180151d3a098c841826f22fa00e480591c30f12210c3709180802b0074004804501ba013c01e8043002a0c6c64b95cc808b09bc01e80150086011421384831c49011601e80430a761e3c3d1800f29be120c86f403d803a0b140218015010e003c74f80091cce18e4364826f0aee3a6a00ac01d0636002400a804f01ba1c3a00ac26f04c6005401e842709063d4c1348ef4807b005401c95c30f1e1e8c1ef94de802b09bc01e8015003900f61318043094e003c01e8045001212cc00e82c500ba02948bf90810d92)) (q (ReplayFast.packedGroup 6 0x1c18e8263058a0b0417e800f0512073caa58015002f00040e780bf05fa11c43cf945f166a2af40ac8915027a03640e3867f181e0a5c1929006802b000438f84832069003e00083cf004a001c597829304ea004c00a81b12656462400784c5002e3b8458092950b3215642de85ab1082211c33e87db00023b841e7802508860f9400d801906ae3254541861f194d006e0009038803317f43628a811926316430d85da802f01e453893691919003e0009067001e07bc4ea90c926d2323a00ac2932312001c01280152a960a4c13a80430886005c01c8163003e02843ef87e5242e006498684f080332dcc0148a2c802f0004511867f0b1241a200ac001001e07bc02c4013800200f401680a50e3e3fb47bd803b040d003616282fd001a004c18e831b004e56b400381c7028e056c2638b0680270b1417e8025002602fc0e7831d0636017c0034013801a0b14160831b00020a4c0a191892c023b82006c00d039e2582006c00d058a0bf41498275063a0c6c026400d858a00940068987063a001c0e7821b017e0bf4023400d804a0b1416082fd052609d413180070636003400080131ca2021c3648e528027000400783cf00263b9c7fb837120d1004e000800f079e2cbc0008143231200f42fe8b010d92493c01a8ee8801f0004832836d20cd00360138b0f26d22b7a004c009001e005405f8007063a0bf4006844f0026006a006c009002a27e4003831d04c6003408b844b002e060c1fa83b51169005e06a80d706ca27e402b83c1076a15e480786b4801b002400780150512001c187831d05fa00042d280bf06ca27e4249801b001a059c7b695471eca15d41f2841d1ec63da400b89a5003215747b3401b804a01e411280a10fce1d9497c84c514e10056187831d20221e6c4fc801b007e0054227401b8f3600940229324802b0d944608c0920221e6c00389f9007e045c02b844b076a46f41fa84a10e1217ac628400f801227e4003830f063a0bf400a80bf00360d94017800f008d00be0138229028a2b7200dc00905fa0c741878015003600940c183f524b622d200dc0bf000e0c741b289f905fa006c08b8046803702fc003831d06ca27e417e80012ce6050c01384930886011c0f7822900362b7456f8ad3005e2b5a022c0010306533477040158f3609d44fc8027002a00fe1b288c1181208c424682cc807b000438f9033084e3b6a01bc141098a156a007c02515c90036000803e8013003c18d800705fa0024146800d00e6113c0128043002700042d28013007d00369f180bf061e0c7410d82fd008a00940234009801e0c6c003830f063a0bf4004829304ea00340398293089e009402180010b4a004c72880ad007a3564585401380020f8c0b3803d1ed900360008007004e050c030805d004a031c0098eda8013003c18d831d068e00242618001001a394401b806a801b003400c806b807a3182004c009004e050c0638a8d152a2a5c2db82dc809b009c00ac11f15b1004e0008375004e017431085df11aa416c312861526d248e456f8ab50f621afc32b86f8801f003c18d800704c60054009828900020134a82859f00cf4f8c0288151065d013610d831d061e4f8c0228073079e000410d804d159a369c29384e51c99011601380e1017e0bf402380f523be0b343e6946b2a0a20bc3f2928909de1c4430087132b65004e000800f16ea09d400a831b05fa018400983851d89004e000800f05fa0c6c00a8b7504ea0184039844b085e0c7413185a5008a1ae40338e511c4e15d40dd91fb000a3924214947d1c9a135c0098e5280cf00042d2842f079e059c7b68f570aea47ec7b290af0dd23d8ca5280190a0619f442086c0808b08d413182fd0e5e00045ba827500c201cc225842f236e001c10d8acd00ae22ac1e083b507ea019c0228e511c4e392405681a480cf07c421b9189087209141cd841080c3001c013814315b201740cb8e2b15b501760138a8b26d22a5200ac00f0636001c13182fd00ba005202fc21b008d017600080bf004a0f3c003831d04360bf4023803f00e6009418e804c80b301e48a581c714e5013600082fd02ce3d5c00081671eda169400c8503157a456c36086c90646211c6538a830fb60392023c0270286038407a91df0fca028456f829515b500560008b7504ea0094221810b002a383c76d8ee7008a177c013814326d20bd200ac001002a01cc0228e511c4e02b40dd8004808b00040398167106e010e03c914b000a071c1a78a72807300047288087015a456a007c31b050e0a34021800e806f000401b400f80020c7415f800906ce0d1c1e782fd008a00e44ff800f0002112c1f283b5086a1d9c77091ca80730d9c1a38039008b009c0a180c715162a6439f8a928087000414680090b3e0a1c15f831b05fa00041e783e50886005401c800f801e00fe71384871ca5003e0008b2f0b4a059c006800f1eb6140c7b1823d0bae18e41c382368073000400c80379c9e19fc7294019800216940b382d2802b009c0a180c715162a5430f8a9080270004713847b1c95003e0009007090e3d62006c0010e423db2004c0011d8a121c7744001808a004c021800d279e5194133818b23861e1c8f4801900020fa400a400180320f3c0078009001a0b2c16493cf0002010cadb81d514a6077cae684d70a5200942914019801a4f3c13380430012) (q (ReplayFast.packedGroup 6 0x1c1c00ad27d00c1004e4d28060800b010c01d802d05920b3c364848900d21fdc02285d5005611dc10e803c8003002c9e780110b9e004c1b2835906ce00040038267058600bc00b879d01be0bcc37e87090406084438580608003004c095801102ba0b0c1b38365051a0a1c00593cf137e062c1a385cf0b6249743cb85cd04ce001c938801500c200143978001077a19c40748019092e10fc2704019829e0b5c20681bc8003062c1e79257291a191c321852b0796006c02f87eb0001001609591d7003a482400d8c11000a27c403c4015879e05940258063104200c2009c00b279e0032008c26f0015003e16286908017002c4df80368017005400780d50032001c4df8009001607dc009801100f609948988103003d003e02489bf0026005400c80070012002c0fb801100f60fac007801e809326fc00982930886042c00a8019000e002400581f7002201ec1f78265003e013c17c4019937e00240248018802b26fc00a400180020882034c0010121019e0008ae280cb000433b406380021ee2030c001033d017e00082e680bb0004403405b800222fa02cc00117c5015e000896680a300047c7404f80023b82026c00129dd012e0009016808f000481040458002407a021c001202901060008e44807f000476e403d8002407201dc001204500e60008e0e806b0004724403180023faa016c001204900ae000901a805300048214023800240d200fc9b714860a4400f80bf01e6269c3b288590c61007e52189b716ea09d40119239022e08a411187b308864cac03c881702ad0056008809904ca0024005801503860124003801f004a0aa2011c9b7120a290a00ac00100220fbc132800900260b1c00a8289130a48aa00fc9b714862c9c14885ff26ce01e200ac001058e0fbc5ba92ed24fa48aa008c0010032002413980070016004c1e7801504ea0a24008801f07ea01bc94683a71bae008c35880bb1dc200a427f937a8053110c0908c7c804700044b3901100c63b840a1401f80460b3c1398251000e007c12d93a50d6209fc1418aff04620a84355401f936e290c1488717199a17f44d340118002002400a8289003209cc003800b00260f3c07e803b00de0b3c008801f0f8a509c7708158803f002413983cf00de004c00f401180020044043871f206600f476d802910ae11a43448394803f00047c788131579005600c800904e6002c00983cf16ea0054037801f20da035c06a8093058d007e00081a9017e00241398251000e007c8bd8966805305bc043401f8436009c07080f50ebe485c31d8e3f0de216d456d8ac906924b4200ac00100262dd400c800904e60944003800b00a20054011906d01aa259c16380270286024c4db85cb052100560098b750012002c00a40198002002481090230aea09cc003800b00260f3c00c827505123b6400f81b10052405c94687b9090a3e0c151809f0d6100a60009021204615d41f2800106e63b6401a9021203200a4a7f8aff29f212449b4832a8053000499585d90051007e00080090026002c00c82891db209d48108373000e0f3c07e90170f72010442b936900f10066000902304e609440038b75017e0064011906d12ce009c0a1833105e900665ba8015a2f60b3a005c0010012026c00583cf002a09cc037814d251a154c06580132142065400c88e109fe1fbc4ec80d3183500660098b750506163c10740158012032c04d80132142006400a800104e600b47c780672cea4feca82870d2b0a2af200ac0090026000459782c916ea09d404d90a101960064032827304a2014c003925d0aa600b40ae83e5003e0ac46d880690296097c00a844b0f9a05ac9a1808f13b20fdc08683e6803f00047c7925d2142509c55e95050055002e0048013003e000402483f5030e001c1b9815d079e4054810902304e6402c80b9405160a024491094ab08d21bbc0a680e10fea1854312800b00b60194018875d01ea102c98340299f1e00a200fc0390012012400983410f2e006400f82890002405403387052a0a328200fc00902ba01241f2801e80330534394801880730024024818680270a1c14680130012012401c803f009609946f180070f360d641b38347038600ca01fc013001204a201cc09b00270d9c009403780121a42017c001202e120c812402980020dcc81090190aba407200fc00106e6408476c902516364062009c013001223ea00dc0010276109200bc34700650056000852b0796418c82f901f0d02005a009c365000200247c78b2f06b20a3414380130586005400d801f0f3a2bfa00fd29b0031006e0008009165e3e3c146828706b2004c161801504e655a494d80190f3a3c8402983a505ee3c84029828d06b20f940008c97253655a422183270826150c2b4822709e6020200cc273280a09842f083f4802b0004139815d026604ac00a89ff0032116412085fb0b5a01dc4e2840907ee14943f48880803314ac00bc0011c9a3b8c82f94b3208d0056099827323ae013c7904013819600044b382cb053e0b62007d35915fd0036000859e801309b4004800d001e057400981cf22f5004e18e82c505fa0a4c13a84c5097e29f2007c009058a00540068007063a098c1608025001e004c14481cf2a96005a009c15d0526004c00c813500024624444839f1dc100662618025006d004e000817f0025003e0128009001a) (ReplayFast.packedGroup 5 0x1000a00240098001000a001c005800901164f3c0018147004a050438b834700a20042004c005005e0024001800b000a000406d800d046205d40c88060801b00040018009001e002c012800501b605041648813053e0a9c0118683186a30547348b4c80130034007800b000a199c00480a70ded0026004821b0012000c002800b0cce00041ff8ab70e5a02bc0bd81f3001a003c0a3802502821c5c003861506ea0b246b4939b10221c1c3298e6d031a0cd40d685f30ef618b408c8860801f0004001800b000e00240028359002a00bc1618347028e18541ba800f01b605843ce935d002e0144a19925700c1005e0108146801f051c01281410e2e199c007939b145216c4329869f0ee1005600292a7068e00040018147000e0024002801500ae005a00ac0190002000c06d800504ca4dac00a4019801600141ff8cbc802b001465e4003802a000c000800500275804167400380020014003800b002a00649e7802500120d1c1ac83650036014c161801300f609949c1800303fa00ca00dc019279e009400d801300ae0a7c02882d880370d1c00c93cf004a01ec132802b000500669e7866702f60e8c00c40158016001c00480050002007c016805b009a00541678027037200742b293bb2cda03ac03a8435003614dc4a98f490f35006e00d93fb009d009e00f800500020024003800b005a016c16482cf0b62019400a804d004a1cb433383ff03e605ec0e48d69014e59b4383821b086a06349fd8031006e00d41ef816f007e00a401385df018e2a6454386c30d7a03da01ac0350082106c01c403797f61b1c03c4031810e017402a402d84e20164036935d059d007e0058025000e00240028001068e0a34143828f06b20d9400f805b009a00540168033078a10d4027801a805b0ffc3a481f32cda14b421a8188803f0d1c012807b04e209940018059003e00ae019936b1605007e39683fc803b50cc27181e91ad1006e012809c803309cca028066802f283c0cc8ace802b0dcc1ef804a80130004004844e802709cc6c28066802330d414e8a6a80130024000817c8013001416780050012061c1388de2801300240054003808e0f74001400b8002113a004c359000a00040048265059649f4998887680130014119821300020eac0c08927029254ca002c4a704de0022000c00104e2002a000c0110016000400c93cf000a204c00a82c8800b00141448011001600049e7801305910016008800b0b9e000400b89bf279e00142e685c705920a4c05b8fbf009e269a00cc267001500161e7804b160a001200bc00b0b8e1734133800100220b2400593cf0f2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33191 : (runProg 6 (evenMask 217) (s33191,get4 s33191 0) p33191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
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
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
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
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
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
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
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
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R Z7194 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),Z4730,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,Z5652,Z1894,Z1894⟩,⟨(R Z2776 u22 22),Z6702,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z154,Z3886,Z7359,Z154⟩,⟨(R u86 Z1058 86),(R (R Z4901 u72 72) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R (R Z5804 u102 102) u120 120),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3086,Z6827,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4152,(R Z7642 u122 122),(R u1 Z415 1)⟩,⟨Z1401,(R Z5044 u120 120),Z1401,Z1401⟩,⟨Z2357,(R Z6099 u122 122),Z2357,Z2357⟩,⟨(R u127 Z3252 127),(R Z6970 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z612,(R (R Z4518 u96 96) u102 102),(R Z7768 u122 122),Z612⟩,⟨(R Z1630 u24 24),(R Z5439 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2548 49),Z6414,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,(R Z7067 u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R Z7235 u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R (R Z4753 u72 72) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1934,(R Z5679 u102 102),Z1934,Z1934⟩,⟨(R (R Z2855 u87 87) u120 120),Z6728,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4014 u72 72) u102 102),Z7426,(R u1 Z195 1)⟩,⟨Z1247,(R Z4956 u87 87),Z1247,Z1247⟩,⟨(R Z2237 u108 108),Z5865,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3136 63),Z6852,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z4325 u87 87) u96 96),Z7674,(R u42 Z466 42)⟩,⟨(R u84 Z1440 84),(R (R Z5099 u87 87) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6147,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R Z6991 u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4552 u96 96),Z7815,(R u79 Z647 79)⟩,⟨(R Z1761 u102 102),(R (R Z5462 u87 87) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2622 113),Z6494,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,Z7110,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R Z7255 u82 82),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4812 u72 72) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R (R (R Z5722 u96 96) u102 102) u120 120),Z2029,Z2029⟩,⟨(R u49 Z2932 49),(R Z6752 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z4052,Z7575,Z249⟩,⟨(R u90 Z1317 90),(R Z4991 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z5994,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3188,(R Z6882 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4358 u87 87) u120 120),Z7702,(R u15 Z519 15)⟩,⟨Z1496,(R Z5144 u96 96),Z1496,Z1496⟩,⟨(R u104 Z2494 104),(R Z6202 u82 82),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3325,(R Z7015 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z691,(R Z4615 u102 102),Z691,Z691⟩,⟨Z1809,(R (R Z5496 u87 87) u120 120),Z1809,Z1809⟩,⟨(R Z2673 u20 20),Z6559,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3575,Z7134,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R Z7288 u82 82),(R u1 Z100 1)⟩,⟨(R Z969 u87 87),(R (R Z4858 u72 72) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2131 u106 106),(R Z5759 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),Z6782,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4098,(R Z7604 u122 122),(R u15 Z308 15)⟩,⟨Z1361,(R Z5012 u102 102),Z1361,Z1361⟩,⟨Z2338,Z6042,Z2338,Z2338⟩,⟨Z3223,(R Z6909 u82 82),Z3223,Z3223⟩⟩,⟨⟨Z573,(R Z4470 u96 96),Z7739,Z573⟩,⟨(R u86 Z1535 86),(R Z5169 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6298,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,(R Z7043 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z717,Z4688,Z717,Z717⟩,⟨Z1834,(R (R Z5599 u96 96) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2731 113),(R Z6599 u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R Z7169 u122 122),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R Z7216 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R Z4738 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R Z5659 u96 96),Z1912,Z1912⟩,⟨(R u86 Z2788 86),(R Z6710 u122 122),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z165 u20 20),(R Z3963 u120 120),(R Z7369 u122 122),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4909,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2153 42),(R Z5812 u102 102),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u44 Z3091 44),Z6831,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z429,(R Z4156 u102 102),Z7648,Z429⟩,⟨(R (R Z1416 u20 20) u26 26),Z5052,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u42 Z2361 42),Z6110,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3257 127),Z6974,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4524 u96 96),Z7783,(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5444 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2568 113),Z6442,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,(R Z7081 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7239 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z766 15),(R (R Z4759 u72 72) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1944,(R Z5706 u120 120),Z1944,Z1944⟩,⟨(R Z2881 u24 24),Z6732,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4026 u72 72),Z7441,(R u1 Z213 1)⟩,⟨(R Z1257 u26 26),(R Z4961 u87 87),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5915,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3152 127),Z6859,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z486,(R Z4330 u87 87),(R Z7684 u122 122),Z486⟩,⟨Z1464,Z5117,Z1464,Z1464⟩,⟨(R (R Z2399 u102 102) u106 106),Z6162,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),Z6997,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4578 u120 120),Z7840,(R u79 Z658 79)⟩,⟨Z1770,(R Z5469 u87 87),Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z6521,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,Z7116,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R Z7262 u82 82),(R u65 Z62 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4836 u72 72),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5731 u96 96),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u113 Z2956 113),(R Z6756 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z265,Z4074,Z7586,Z265⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u122 122),(R Z4999 u120 120),(R (R u90 (R Z1336 u82 82) 90) u122 122),(R (R u90 (R Z1336 u82 82) 90) u122 122)⟩,⟨(R u44 Z2260 44),Z6006,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3195,Z6889,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z539 79),(R Z4364 u87 87),Z7709,(R u79 Z539 79)⟩,⟨Z1503,(R Z5148 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R Z6219 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3335,(R Z7026 u122 122),Z3335,Z3335⟩⟩,⟨⟨Z695,Z4628,Z695,Z695⟩,⟨Z1814,(R Z5501 u87 87),Z1814,Z1814⟩,⟨Z2687,(R Z6567 u122 122),Z2687,Z2687⟩,⟨Z3585,Z7142,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R (R Z7292 u82 82) u122 122),(R u65 Z116 65)⟩,⟨(R u84 Z1004 84),(R (R Z4865 u72 72) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 (R u42 Z2137 42) 44),Z5777,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3056 127),Z6810,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4108,Z7620,(R u79 Z341 79)⟩,⟨Z1370,Z5019,Z1370,Z1370⟩,⟨Z2344,Z6063,Z2344,Z2344⟩,⟨Z3227,(R (R Z6916 u82 82) u122 122),Z3227,Z3227⟩⟩,⟨⟨(R u44 Z581 44),Z4492,Z7745,(R u44 Z581 44)⟩,⟨(R u90 Z1545 90),Z5182,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2535 113),Z6314,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3403,(R Z7049 u82 82),Z3403,Z3403⟩⟩,⟨⟨Z721,(R Z4700 u120 120),Z721,Z721⟩,⟨(R u104 Z1850 104),(R Z5607 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2739 113),Z6622,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3619,(R Z7173 u82 82),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3680,(R Z7223 u82 82),(R u1 Z16 1)⟩,⟨(R u79 Z751 79),(R (R Z4742 u72 72) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1919 u102 102),(R Z5663 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2808 63),Z6718,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z176,(R Z3978 u72 72),Z7392,Z176⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4913,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2189,(R Z5816 u102 102),Z2189,Z2189⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z6838 u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4172,Z7656,(R u65 Z441 65)⟩,⟨(R u90 Z1423 90),Z5056,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u42 Z2365 42),Z6126,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3263 127),(R Z6981 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4536 u96 96),Z7794,(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5451 u87 87) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6453,Z2594,Z2594⟩,⟨Z3496,Z7099,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7245 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z788 79),(R (R Z4801 u72 72) u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2001 u40 40),(R Z5713 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6737,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4034 u72 72),(R Z7452 u122 122),(R u65 Z227 65)⟩,⟨(R u90 Z1262 90),(R Z4965 u87 87),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2248 44),Z5959,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3163 127),Z6870,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4348 u87 87),Z7688,(R u90 Z497 90)⟩,⟨Z1470,(R Z5129 u102 102),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,Z7001,Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4592 u102 102),(R Z7850 u122 122),Z671⟩,⟨Z1789,(R (R Z5473 u87 87) u102 102),Z1789,Z1789⟩,⟨Z2647,Z6534,Z2647,Z2647⟩,⟨Z3540,Z7120,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R Z7269 u82 82),(R u65 Z68 65)⟩,⟨Z917,(R (R Z4846 u72 72) u120 120),Z917,Z917⟩,⟨Z2083,(R Z5746 u96 96),Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z6762 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4079 u96 96),Z7591,(R Z272 u22 22)⟩,⟨Z1341,(R (R Z5003 u96 96) u102 102),Z1341,Z1341⟩,⟨Z2295,Z6018,Z2295,Z2295⟩,⟨Z3199,Z6898,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),(R Z4428 u96 96),Z7727,(R u79 Z550 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5157 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),(R Z6226 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3353,Z7034,Z3353,Z3353⟩⟩,⟨⟨Z704,Z4646,Z704,Z704⟩,⟨(R u44 Z1820 44),(R (R Z5506 u87 87) u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2694 u120 120),Z6579,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3595,Z7150,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,Z7333,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4874 u72 72) u102 102),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u42 Z2141 42),(R Z5783 u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3063 127),Z6816,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,Z4115,Z7630,Z364⟩,⟨Z1383,(R Z5024 u102 102),Z1383,Z1383⟩,⟨(R u42 Z2349 42),Z6070,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3234 63),Z6924,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z586,Z4506,Z7756,Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5189,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6342,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,Z7056,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z728 15),(R Z4712 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1860,(R Z5614 u120 120),Z1860,Z1860⟩,⟨Z2750,Z6663,Z2750,Z2750⟩,⟨Z3635,(R Z7179 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R Z7229 u82 82),(R u65 Z21 65)⟩,⟨Z758,(R Z4747 u72 72),Z758,Z758⟩,⟨Z1930,(R Z5672 u102 102),Z1930,Z1930⟩,⟨(R u63 Z2824 63),Z6722,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4006 u72 72) u96 96),Z7413,(R u84 Z183 84)⟩,⟨(R Z1150 u24 24),Z4920,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2230,Z5858,Z2230,Z2230⟩,⟨(R u63 Z3125 63),Z6844,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,Z7663,(R u65 Z450 65)⟩,⟨Z1430,(R (R Z5093 u87 87) u102 102),Z1430,Z1430⟩,⟨Z2377,Z6135,Z2377,Z2377⟩,⟨(R u63 Z3267 63),Z6986,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4544 u96 96) u120 120),Z7806,(R u15 Z632 15)⟩,⟨Z1735,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2598 49),Z6470,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3503,(R Z7106 u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R Z7249 u82 82),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4807 u72 72) u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2007 104),(R (R Z5717 u96 96) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2921 49),Z6742,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4042 u72 72),Z7483,(R u65 Z238 65)⟩,⟨(R u90 Z1268 90),(R Z4982 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2252 44),Z5982,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3177,Z6878,Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4354 u87 87),Z7694,Z512⟩,⟨Z1490,(R Z5138 u96 96),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6194 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,Z7010,Z3321,Z3321⟩⟩,⟨⟨Z685,(R Z4608 u102 102),Z685,Z685⟩,⟨Z1798,(R (R (R Z5478 u87 87) u102 102) u120 120),Z1798,Z1798⟩,⟨(R Z2669 u20 20),Z6546,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3555,Z7126,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R Z7280 u82 82),(R u1 Z89 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4850 u72 72) u96 96) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2099,(R (R Z5750 u96 96) u120 120),Z2099,Z2099⟩,⟨(R u63 Z3030 63),Z6770,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4086 u102 102),(R Z7596 u122 122),(R (R Z295 u72 72) u102 102)⟩,⟨Z1351,(R Z5008 u96 96),Z1351,Z1351⟩,⟨Z2327,(R Z6027 u122 122),Z2327,Z2327⟩,⟨Z3211,(R Z6905 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),(R Z4458 u120 120),(R Z7731 u122 122),(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5162 u102 102) u120 120),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2527 113),Z6254,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z7038 u82 82),Z3375,Z3375⟩⟩,⟨⟨Z712,Z4680,Z712,Z712⟩,⟨(R u44 Z1827 44),Z5588,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2713 49),Z6591,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3602,Z7161,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z139,Z3882,(R Z7352 u122 122),Z139⟩,⟨(R Z1044 u22 22),(R Z4890 u72 72),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2145 42),(R Z5787 u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u44 Z3079 44),Z6820,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4130 u87 87),Z7635,(R (R Z379 u24 24) u40 40)⟩,⟨Z1392,(R Z5028 u102 102),Z1392,Z1392⟩,⟨(R u42 Z2353 42),Z6091,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3247 63),Z6943,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z602,(R Z4514 u96 96),Z7764,Z602⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5431 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),Z6409,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z7060,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z735 15),Z4720,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1873,(R Z5623 u102 102),Z1873,Z1873⟩,⟨Z2764,Z6690,Z2764,Z2764⟩,⟨Z3644,(R Z7190 u82 82),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3663,(R Z7199 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),Z4732,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,(R Z5653 u96 96),Z1896,Z1896⟩,⟨(R Z2777 u22 22),Z6703,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z159,(R Z3895 u72 72),Z7360,Z159⟩,⟨(R u86 Z1059 86),(R Z4903 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z5805 u102 102),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u44 Z3087 44),(R Z6828 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4153 u102 102),Z7643,(R u1 Z420 1)⟩,⟨Z1404,Z5045,Z1404,Z1404⟩,⟨Z2358,(R Z6102 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3253 127),Z6971,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4519 u96 96) u102 102),Z7773,(R Z613 u108 108)⟩,⟨(R Z1631 u24 24),(R (R Z5440 u87 87) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),Z6418,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z7069,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R Z7236 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4756 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1941,Z5700,Z1941,Z1941⟩,⟨Z2860,Z6729,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4016 u72 72) u102 102),Z7430,(R u1 Z200 1)⟩,⟨Z1248,(R (R Z4957 u87 87) u102 102),Z1248,Z1248⟩,⟨(R Z2238 u108 108),(R Z5869 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3137 63),Z6853,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z470,(R (R Z4326 u87 87) u96 96),(R Z7677 u122 122),Z470⟩,⟨Z1447,(R Z5100 u87 87),Z1447,Z1447⟩,⟨(R (R Z2396 u102 102) u106 106),Z6155,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),Z6992,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4554 u102 102),(R Z7816 u122 122),(R u79 Z648 79)⟩,⟨(R Z1762 u106 106),(R (R Z5463 u87 87) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2623 113),Z6495,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,Z7112,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R (R Z7256 u82 82) u122 122),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4827 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2061 104),(R (R Z5723 u96 96) u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2952 113),(R Z6753 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z251,(R Z4062 u87 87),(R Z7577 u122 122),Z251⟩,⟨(R u90 Z1320 90),Z4992,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 (R u42 Z2257 42) 44),Z5995,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨Z3190,(R Z6883 u122 122),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4359 u87 87) u120 120),(R Z7704 u122 122),(R u15 Z524 15)⟩,⟨Z1497,(R (R Z5145 u96 96) u120 120),Z1497,Z1497⟩,⟨(R u104 Z2495 104),(R Z6203 u82 82),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3326,Z7023,Z3326,Z3326⟩⟩,⟨⟨Z692,(R Z4616 u102 102),Z692,Z692⟩,⟨Z1811,(R Z5497 u87 87),Z1811,Z1811⟩,⟨Z2681,Z6562,Z2681,Z2681⟩,⟨Z3577,Z7135,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R (R Z7289 u82 82) u122 122),(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4859 u72 72) u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2133 u106 106),(R Z5760 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),Z6789,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4100,Z7609,(R u15 Z309 15)⟩,⟨Z1363,Z5015,Z1363,Z1363⟩,⟨Z2340,Z6050,Z2340,Z2340⟩,⟨(R Z3224 u122 122),(R Z6913 u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4472 u96 96),(R Z7740 u122 122),(R u44 Z574 44)⟩,⟨Z1536,Z5170,Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6302,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3395,(R Z7044 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z718,Z4692,Z718,Z718⟩,⟨(R u44 Z1838 44),(R Z5604 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2732 113),Z6614,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,Z7170,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R Z7217 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R Z4739 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,(R (R Z5660 u96 96) u120 120),Z1913,Z1913⟩,⟨(R u86 Z2797 86),(R Z6711 u122 122),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z166 u20 20),Z3971,Z7375,(R Z166 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4910 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2154 42),(R Z5813 u102 102),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6835,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4158,Z7649,(R u65 Z434 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5053,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2362,Z6117,Z2362,Z2362⟩,⟨(R u127 Z3259 127),Z6978,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4530 u96 96),Z7784,(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5445 u87 87) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R Z6445 u122 122),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,Z7095,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7240 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z767 15),(R Z4764 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1946 u40 40),Z5707,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6733,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4028 u72 72),Z7444,(R u65 Z221 65)⟩,⟨(R Z1259 u26 26),(R Z4962 u87 87),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u42 Z2244 42) 44),Z5954,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u127 Z3153 127),Z6860,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4334 u87 87) u102 102),Z7685,(R u90 Z488 90)⟩,⟨Z1465,(R Z5118 u102 102),Z1465,Z1465⟩,⟨(R (R Z2400 u102 102) u106 106),Z6163,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3293 127),Z6998,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4580 u120 120),(R Z7841 u122 122),(R u79 Z659 79)⟩,⟨Z1786,(R (R Z5470 u87 87) u120 120),Z1786,Z1786⟩,⟨(R u113 Z2635 113),Z6522,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R Z7117 u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R Z7263 u82 82),(R u65 Z63 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4838 u72 72) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5741 u96 96),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u113 Z2958 113),(R Z6758 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4076,(R Z7587 u122 122),(R Z268 u22 22)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z5000,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩,⟨(R u44 Z2261 44),Z6007,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3196,Z6890,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z543 79),(R Z4366 u87 87),Z7710,(R u79 Z543 79)⟩,⟨Z1504,(R Z5154 u120 120),Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R Z6222 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3341,Z7031,Z3341,Z3341⟩⟩,⟨⟨Z696,(R Z4638 u120 120),Z696,Z696⟩,⟨Z1815,(R (R Z5503 u87 87) u120 120),Z1815,Z1815⟩,⟨(R u84 Z2688 84),Z6570,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3589,(R Z7144 u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,Z7297,(R u65 Z117 65)⟩,⟨(R u84 Z1006 84),(R Z4866 u72 72),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z5778,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3057 127),Z6812,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4110 u120 120),(R Z7622 u122 122),(R u79 Z344 79)⟩,⟨Z1371,Z5020,Z1371,Z1371⟩,⟨Z2345,Z6066,Z2345,Z2345⟩,⟨(R Z3228 u122 122),Z6920,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z582,Z4498,Z7746,Z582⟩,⟨(R u86 Z1546 86),Z5183,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2536 113),Z6318,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,(R Z7050 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z722,Z4704,Z722,Z722⟩,⟨(R u104 Z1851 104),(R Z5608 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2743 113),(R Z6626 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3620,(R Z7176 u82 82),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R (R Z7226 u82 82) u122 122),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),(R Z4743 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1920 u102 102),(R Z5669 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z6719,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z177 84),(R Z3980 u72 72),Z7395,(R u84 Z177 84)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4917,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u44 Z2191 44),(R Z5835 u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3122 u108 108),Z6839,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,Z7657,(R u65 Z446 65)⟩,⟨(R u90 Z1424 90),(R Z5090 u87 87),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u42 Z2366 42),Z6130,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3264,Z6982,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R Z4538 u96 96),(R Z7795 u122 122),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5452 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),Z6454,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z7101,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7246 u82 82),Z35⟩,⟨(R u79 Z791 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2002 u40 40),(R (R Z5714 u96 96) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2912,Z6738,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z232 65),(R Z4036 u72 72),(R Z7460 u122 122),(R u65 Z232 65)⟩,⟨(R u90 Z1264 90),Z4979,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2249 44),(R Z5962 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3164 127),Z6871,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4350 u87 87),Z7689,(R u90 Z499 90)⟩,⟨Z1471,Z5134,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z7006,Z3318,Z3318⟩⟩,⟨⟨Z676,(R Z4600 u102 102),(R Z7851 u122 122),Z676⟩,⟨Z1791,(R (R Z5475 u87 87) u102 102),Z1791,Z1791⟩,⟨Z2652,Z6535,Z2652,Z2652⟩,⟨Z3542,Z7122,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R Z7270 u82 82),(R u65 Z70 65)⟩,⟨Z934,(R Z4847 u72 72),Z934,Z934⟩,⟨(R u42 Z2084 42),(R (R Z5747 u96 96) u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3018,(R (R Z6763 u82 82) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R Z273 u22 22),(R Z4080 u96 96),Z7593,(R Z273 u22 22)⟩,⟨Z1343,(R Z5004 u96 96),Z1343,Z1343⟩,⟨Z2318,Z6019,Z2318,Z2318⟩,⟨Z3200,Z6899,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z551 79),(R Z4436 u102 102),Z7728,(R u79 Z551 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5159 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),(R Z6228 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z7035 u122 122),Z3357,Z3357⟩⟩,⟨⟨Z706,Z4648,Z706,Z706⟩,⟨Z1821,(R (R Z5507 u87 87) u120 120),Z1821,Z1821⟩,⟨Z2700,Z6586,Z2700,Z2700⟩,⟨Z3596,(R Z7151 u122 122),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,Z7341,(R u65 Z128 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4875 u72 72) u102 102),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u42 Z2142 42),Z5784,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3068,(R Z6817 u122 122),Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4116,(R Z7631 u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1388,(R Z5025 u102 102),Z1388,Z1388⟩,⟨Z2350,Z6078,Z2350,Z2350⟩,⟨(R u63 Z3238 63),Z6930,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z593,Z4510,Z7757,Z593⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5190 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z6346 u122 122),Z2541,Z2541⟩,⟨Z3452,Z7057,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),Z4714,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z1863 104),Z5615,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2753,Z6666,Z2753,Z2753⟩,⟨Z3639,(R Z7180 u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R Z7230 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R (R Z4748 u72 72) u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1931,(R Z5676 u102 102),Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z6723,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4008 u72 72) u96 96),(R Z7422 u122 122),(R u84 Z187 84)⟩,⟨(R Z1153 u24 24),(R Z4953 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2231,Z5859,Z2231,Z2231⟩,⟨(R u63 Z3126 63),Z6845,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4186,Z7664,(R u65 Z452 65)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5094 u87 87),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2378,Z6138,Z2378,Z2378⟩,⟨(R u63 Z3268 63),Z6988,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4546 u96 96),(R Z7807 u122 122),(R u15 Z634 15)⟩,⟨Z1754,(R (R Z5458 u87 87) u96 96),Z1754,Z1754⟩,⟨(R u49 Z2609 49),Z6482,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3505,Z7107,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R Z7251 u82 82),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4809 u72 72) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2009 104),(R (R Z5719 u96 96) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2927 49),Z6745,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4044 u72 72),(R Z7485 u122 122),(R u65 Z239 65)⟩,⟨Z1280,Z4987,Z1280,Z1280⟩,⟨(R u44 (R u42 Z2253 42) 44),Z5986,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3182,Z6879,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z513 15),(R Z4355 u87 87),Z7695,(R u15 Z513 15)⟩,⟨Z1491,(R (R Z5139 u96 96) u102 102),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6195 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3322,Z7012,Z3322,Z3322⟩⟩,⟨⟨Z688,(R (R Z4610 u102 102) u120 120),Z688,Z688⟩,⟨Z1799,(R (R Z5479 u87 87) u102 102),Z1799,Z1799⟩,⟨(R Z2670 u20 20),Z6547,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3557,(R Z7127 u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3832,(R Z7281 u82 82),(R u1 Z90 1)⟩,⟨(R u84 Z951 84),(R (R Z4855 u72 72) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2122,(R (R Z5751 u96 96) u120 120),Z2122,Z2122⟩,⟨(R u63 Z3031 63),Z6776,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z300,(R Z4087 u102 102),Z7597,Z300⟩,⟨Z1355,(R (R Z5009 u96 96) u120 120),Z1355,Z1355⟩,⟨Z2328,Z6030,Z2328,Z2328⟩,⟨Z3213,(R Z6906 u82 82),Z3213,Z3213⟩⟩,⟨⟨Z562,Z4462,Z7733,Z562⟩,⟨(R u90 Z1532 90),(R Z5163 u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2528 113),Z6270,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R Z7040 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z714,(R Z4682 u120 120),Z714,Z714⟩,⟨Z1828,(R Z5589 u102 102),Z1828,Z1828⟩,⟨(R u49 Z2718 49),Z6594,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3604,(R Z7162 u122 122),Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z7353,Z141⟩,⟨(R Z1046 u22 22),(R Z4892 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2146 42),Z5788,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3080,Z6821,Z3080,Z3080⟩⟩,⟨⟨Z406,Z4144,Z7639,Z406⟩,⟨Z1393,Z5034,Z1393,Z1393⟩,⟨(R u42 Z2354 42),Z6094,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3248 127),Z6961,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z603,(R Z4515 u96 96),(R Z7765 u122 122),Z603⟩,⟨(R Z1627 u24 24),(R (R Z5432 u87 87) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2545 49),Z6410,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,Z7062,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z738 15),(R Z4722 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1874,(R Z5624 u102 102),Z1874,Z1874⟩,⟨Z2765,Z6691,Z2765,Z2765⟩,⟨Z3645,(R Z7191 u82 82),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R Z7200 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R Z4733 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,(R (R Z5654 u96 96) u102 102),Z1897,Z1897⟩,⟨(R Z2778 u22 22),(R Z6706 u122 122),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z162 u20 20),(R Z3931 u96 96),(R Z7361 u122 122),(R Z162 u20 20)⟩,⟨(R Z1075 u87 87),(R Z4906 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z5807 u102 102),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u44 Z3088 44),Z6829,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4154 u102 102),Z7644,(R u1 Z423 1)⟩,⟨Z1413,Z5046,Z1413,Z1413⟩,⟨(R u42 Z2359 42),(R Z6103 u82 82),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3254 127),Z6972,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4520 u96 96) u102 102),Z7774,(R Z614 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5441 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6426,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,Z7078,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7237 u82 82) u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z764 15),(R (R Z4757 u72 72) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1942,Z5704,Z1942,Z1942⟩,⟨Z2870,(R Z6730 u122 122),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z201 1),(R Z4018 u72 72),Z7431,(R u1 Z201 1)⟩,⟨Z1254,(R Z4958 u87 87),Z1254,Z1254⟩,⟨(R Z2240 u108 108),Z5871,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z6854,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4327 u87 87) u96 96),Z7682,(R u42 Z472 42)⟩,⟨Z1452,(R Z5101 u87 87),Z1452,Z1452⟩,⟨(R Z2397 u106 106),Z6158,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3273 63),Z6993,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4556 u102 102),(R Z7817 u122 122),(R u79 Z656 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5464 u87 87) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2632 113),Z6498,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3522,Z7114,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z7257 u82 82),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4828 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z5724 u96 96) u102 102),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u113 Z2953 113),(R Z6754 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z258,Z4070,Z7584,Z258⟩,⟨(R u90 Z1326 90),(R Z4993 u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5998,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3192,(R Z6884 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z525 15),(R Z4361 u87 87),Z7706,(R u15 Z525 15)⟩,⟨Z1499,(R Z5146 u96 96),Z1499,Z1499⟩,⟨(R Z2503 u108 108),(R Z6210 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3327,Z7024,Z3327,Z3327⟩⟩,⟨⟨Z693,(R Z4618 u102 102),Z693,Z693⟩,⟨Z1812,(R Z5498 u87 87),Z1812,Z1812⟩,⟨(R u84 Z2682 84),Z6563,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3578,(R Z7136 u122 122),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R Z7290 u82 82),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4863 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2134 u106 106),Z5775,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),Z6807,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4104,(R Z7611 u122 122),(R u15 Z314 15)⟩,⟨Z1364,Z5017,Z1364,Z1364⟩,⟨Z2342,Z6054,Z2342,Z2342⟩,⟨(R Z3225 u122 122),(R Z6914 u82 82),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z579,(R Z4480 u102 102),Z7742,Z579⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5179,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2533 113),Z6310,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3397,(R Z7045 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z719,Z4696,Z719,Z719⟩,⟨(R u104 Z1845 104),(R (R Z5605 u96 96) u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2733 113),Z6618,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3617,(R Z7171 u122 122),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R Z7219 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R (R Z4740 u72 72) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,(R Z5661 u96 96),Z1917,Z1917⟩,⟨(R (R Z2800 u102 102) u120 120),Z6713,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z167 u20 20),(R Z3974 u72 72),(R Z7376 u122 122),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4911,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2155 42),(R (R Z5814 u102 102) u120 120),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3119 u122 122),Z6836,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4160,Z7650,(R u65 Z437 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5054 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2363,Z6118,Z2363,Z2363⟩,⟨(R u127 Z3260 127),Z6979,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,(R Z4532 u96 96),(R Z7786 u122 122),Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5446 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6446 u122 122),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,Z7097,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7242 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z768 15),(R Z4766 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1950 u40 40),(R (R Z5708 u96 96) u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6735,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4030 u72 72),Z7445,(R u65 Z225 65)⟩,⟨(R Z1260 u26 26),(R (R Z4963 u87 87) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5955,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3154 127),Z6861,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4336 u87 87) u102 102),(R Z7686 u122 122),(R u90 Z491 90)⟩,⟨Z1467,Z5125,Z1467,Z1467⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6166 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3296 127),Z6999,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4584,(R Z7842 u122 122),(R u79 Z660 79)⟩,⟨Z1787,(R Z5471 u87 87),Z1787,Z1787⟩,⟨(R u113 Z2636 113),Z6527,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,Z7118,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3817,(R (R Z7264 u82 82) u122 122),(R u65 Z65 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4839 u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5742 u96 96),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u42 Z2968 42),(R Z6760 u82 82),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4077 u96 96),Z7588,(R Z270 u22 22)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z5001,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R u44 Z2262 44),Z6014,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3197,Z6891,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z544 79),Z4422,Z7720,(R u79 Z544 79)⟩,⟨Z1510,Z5155,Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R Z6223 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,Z7032,Z3351,Z3351⟩⟩,⟨⟨Z697,(R Z4640 u120 120),Z697,Z697⟩,⟨Z1817,(R Z5504 u87 87),Z1817,Z1817⟩,⟨(R u84 Z2689 84),Z6571,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3591,Z7146,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7322,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4867 u72 72),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z5780 u120 120),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u127 Z3061 127),Z6814,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4112 u120 120),Z7627,(R (R Z349 u72 72) u87 87)⟩,⟨Z1381,(R Z5021 u102 102),Z1381,Z1381⟩,⟨Z2347,Z6067,Z2347,Z2347⟩,⟨(R Z3229 u122 122),Z6922,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u44 Z583 44),Z4500,(R Z7747 u122 122),(R u44 Z583 44)⟩,⟨Z1553,Z5186,Z1553,Z1553⟩,⟨(R u113 Z2537 113),Z6326,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3418,(R Z7051 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z723,Z4708,Z723,Z723⟩,⟨(R u104 Z1856 104),Z5611,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2744 113),(R Z6627 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3632,(R Z7177 u82 82),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R Z7227 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z754 79),(R Z4745 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),Z5670,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6720,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u84 Z181 84),(R Z3998 u72 72),(R Z7396 u122 122),(R u84 Z181 84)⟩,⟨Z1141,(R Z4918 u120 120),Z1141,Z1141⟩,⟨(R u44 Z2197 44),Z5837,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z6840,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4178 u120 120),Z7658,(R u65 Z447 65)⟩,⟨(R u84 Z1428 84),(R (R Z5091 u87 87) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u42 Z2367 42),Z6131,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3265 63),Z6983,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4540 u96 96),(R Z7796 u122 122),(R u15 Z622 15)⟩,⟨Z1712,(R Z5453 u87 87),Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6458,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,Z7103,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R (R Z7247 u82 82) u122 122),(R u1 Z36 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4803 u72 72) u87 87),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u104 Z2004 104),(R Z5715 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2917 49),Z6739,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4038 u72 72) u120 120),Z7475,(R u65 Z233 65)⟩,⟨(R u90 Z1265 90),(R Z4980 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2250 44),Z5970,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3165 127),Z6872,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4352 u87 87),Z7691,(R u90 Z502 90)⟩,⟨Z1479,(R Z5135 u120 120),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6186 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3319,Z7007,Z3319,Z3319⟩⟩,⟨⟨Z679,(R Z4604 u102 102),(R Z7852 u122 122),Z679⟩,⟨Z1796,(R (R Z5476 u87 87) u102 102),Z1796,Z1796⟩,⟨Z2658,Z6538,Z2658,Z2658⟩,⟨Z3543,Z7124,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3829,(R (R Z7271 u82 82) u122 122),(R Z87 u82 82)⟩,⟨(R Z938 u20 20),(R Z4848 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u42 Z2086 42),(R Z5748 u96 96),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3024 63),Z6768,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4084,Z7594,(R u86 Z281 86)⟩,⟨Z1349,(R Z5006 u96 96),Z1349,Z1349⟩,⟨Z2319,Z6022,Z2319,Z2319⟩,⟨Z3201,(R Z6900 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z555 79),Z4438,(R Z7729 u122 122),(R u79 Z555 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5160 u102 102),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z6230 u82 82) u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R Z7036 u122 122),Z3359,Z3359⟩⟩,⟨⟨Z708,Z4676,Z708,Z708⟩,⟨Z1822,(R Z5508 u87 87),Z1822,Z1822⟩,⟨(R u49 Z2706 49),Z6587,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3598,Z7159,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,Z7343,(R u65 Z129 65)⟩,⟨Z1023,(R (R Z4880 u72 72) u120 120),Z1023,Z1023⟩,⟨(R u42 Z2143 42),Z5785,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3071,Z6818,Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4118,(R Z7632 u122 122),(R (R Z377 u24 24) u40 40)⟩,⟨Z1389,(R (R Z5026 u102 102) u120 120),Z1389,Z1389⟩,⟨Z2351,Z6086,Z2351,Z2351⟩,⟨(R u63 Z3241 63),(R Z6931 u122 122),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z594,Z4512,(R Z7758 u122 122),Z594⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5191 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z6347 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,Z7058,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z732 15),Z4716,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1868 u108 108),Z5616,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,(R Z6670 u122 122),Z2755,Z2755⟩,⟨Z3641,(R Z7185 u82 82),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3727,(R Z7232 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4749 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1932,(R (R Z5677 u102 102) u120 120),Z1932,Z1932⟩,⟨(R u127 Z2846 127),Z6725,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4010 u72 72),Z7423,(R Z189 u72 72)⟩,⟨(R Z1154 u24 24),(R Z4954 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,(R Z5860 u120 120),Z2235,Z2235⟩,⟨(R u63 Z3127 63),Z6846,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4188,Z7665,Z459⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5096 u87 87),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2384,Z6139,Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z6989,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4548 u96 96),Z7812,(R u79 Z645 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5460 u87 87) u96 96),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2610 49),Z6486,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3506,Z7108,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R Z7253 u82 82),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2010 104),(R (R Z5720 u96 96) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2929 49),Z6746,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z244,(R Z4046 u72 72),(R Z7487 u122 122),Z244⟩,⟨Z1287,(R Z4988 u120 120),Z1287,Z1287⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5990,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3184,(R Z6880 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z517 15),(R Z4356 u87 87),(R Z7696 u122 122),(R u15 Z517 15)⟩,⟨Z1494,(R Z5140 u96 96),Z1494,Z1494⟩,⟨Z2454,(R Z6198 u82 82),Z2454,Z2454⟩,⟨Z3323,Z7013,Z3323,Z3323⟩⟩,⟨⟨Z689,(R (R Z4612 u102 102) u120 120),Z689,Z689⟩,⟨Z1800,(R Z5486 u87 87),Z1800,Z1800⟩,⟨(R Z2671 u20 20),Z6555,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3559,Z7131,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R (R Z7282 u82 82) u122 122),(R u1 Z91 1)⟩,⟨(R u84 Z952 84),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2125,(R Z5752 u96 96),Z2125,Z2125⟩,⟨(R u63 Z3036 63),Z6777,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4088 u102 102),Z7599,(R u15 Z302 15)⟩,⟨Z1356,(R Z5010 u96 96),Z1356,Z1356⟩,⟨Z2329,Z6031,Z2329,Z2329⟩,⟨Z3217,(R Z6907 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z565,Z4464,Z7737,Z565⟩,⟨(R u90 Z1533 90),(R Z5164 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2529 113),(R Z6290 u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z7041 u82 82),Z3380,Z3380⟩⟩,⟨⟨Z715,(R Z4684 u120 120),Z715,Z715⟩,⟨(R u44 Z1832 44),Z5596,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2719 49),Z6595,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z7167,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z146,Z3884,Z7354,Z146⟩,⟨(R Z1048 u22 22),(R Z4899 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R Z5794 u102 102),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z3082,Z6825,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z408 1),(R Z4146 u96 96),Z7640,(R u1 Z408 1)⟩,⟨Z1394,Z5035,Z1394,Z1394⟩,⟨(R u42 Z2355 42),Z6095,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3249 127),Z6967,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z605,(R Z4516 u96 96),Z7766,Z605⟩,⟨(R Z1628 u24 24),(R Z5433 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2546 49),Z6411,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,Z7065,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z739 15),(R Z4724 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1892,Z5648,Z1892,Z1892⟩,⟨Z2767,Z6694,Z2767,Z2767⟩,⟨Z3649,(R Z7192 u82 82),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3668,(R (R Z7201 u82 82) u122 122),(R u1 Z6 1)⟩,⟨(R u79 Z745 79),(R (R Z4736 u72 72) u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,(R Z5655 u96 96),Z1911,Z1911⟩,⟨(R Z2779 u22 22),(R Z6707 u122 122),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z164 u20 20),Z3943,Z7368,(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4908,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z5810 u102 102),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3089,Z6830,Z3089,Z3089⟩⟩,⟨⟨(R u1 Z426 1),(R Z4155 u102 102),Z7646,(R u1 Z426 1)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5051 u120 120),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u42 Z2360 42),Z6106,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3256 127),Z6973,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4522 u96 96),(R Z7775 u122 122),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5443 u87 87) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6438,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,Z7079,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7238 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z765 15),(R Z4758 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1943,(R Z5705 u120 120),Z1943,Z1943⟩,⟨(R Z2880 u40 40),(R Z6731 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4020 u72 72),Z7432,(R u1 Z211 1)⟩,⟨(R Z1256 u26 26),(R Z4960 u87 87),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2241,(R Z5872 u120 120),Z2241,Z2241⟩,⟨(R u127 Z3151 127),(R Z6855 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4328 u87 87) u96 96),Z7683,(R Z480 u26 26)⟩,⟨Z1455,(R Z5116 u96 96),Z1455,Z1455⟩,⟨(R Z2398 u102 102),Z6159,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3274 63),Z6995,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4568,(R Z7839 u122 122),(R u79 Z657 79)⟩,⟨Z1765,(R Z5467 u87 87),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6510,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,Z7115,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R Z7261 u82 82),(R u1 Z45 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4829 u72 72) u102 102),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R (R Z5729 u96 96) u120 120),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u113 Z2955 113),(R Z6755 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,Z4072,Z7585,Z262⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4994,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨(R u44 Z2259 44),Z5999,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3194,Z6885,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),(R Z4363 u87 87),Z7708,(R u15 Z531 15)⟩,⟨Z1500,(R Z5147 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R Z6211 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z7025,Z3328,Z3328⟩⟩,⟨⟨Z694,(R Z4620 u102 102),Z694,Z694⟩,⟨Z1813,(R Z5499 u87 87),Z1813,Z1813⟩,⟨(R u84 Z2683 84),(R Z6566 u122 122),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3582,Z7139,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R (R Z7291 u82 82) u122 122),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4864 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2135,(R Z5776 u120 120),Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6808,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4106,Z7619,(R u15 Z320 15)⟩,⟨Z1366,(R Z5018 u120 120),Z1366,Z1366⟩,⟨Z2343,Z6062,Z2343,Z2343⟩,⟨(R Z3226 u122 122),(R Z6915 u82 82),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u44 Z580 44),Z4482,Z7744,(R u44 Z580 44)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5181,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2534 113),Z6311,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,(R Z7047 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z720,(R Z4698 u120 120),Z720,Z720⟩,⟨Z1848,(R Z5606 u96 96),Z1848,Z1848⟩,⟨(R u113 Z2738 113),Z6619,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R Z7172 u122 122),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R Z7221 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R Z4741 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1918 u102 102),(R Z5662 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R Z6714 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u84 Z175 84),(R Z3976 u72 72),(R Z7387 u122 122),(R u84 Z175 84)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4912 u102 102),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2156 42),(R (R Z5815 u102 102) u120 120),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6837,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4168,(R Z7651 u122 122),(R u65 Z440 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5055 u120 120),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2364,Z6119,Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z6980,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4534 u96 96),Z7791,(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5450 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6450,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3495,Z7098,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7244 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z785 79),(R Z4767 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,(R Z5712 u96 96),Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),Z6736,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4032 u72 72),Z7447,(R u65 Z226 65)⟩,⟨Z1261,(R Z4964 u87 87),Z1261,Z1261⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5958,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3162 127),(R Z6862 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z496,(R Z4340 u87 87),(R Z7687 u122 122),Z496⟩,⟨Z1468,Z5128,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7000 u122 122),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z669,Z4588,Z7849,Z669⟩,⟨Z1788,(R Z5472 u87 87),Z1788,Z1788⟩,⟨Z2645,(R Z6530 u122 122),Z2645,Z2645⟩,⟨Z3539,Z7119,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R Z7268 u82 82),(R u65 Z66 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4840 u72 72) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z5745 u96 96),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R u42 Z2977 42),(R Z6761 u82 82),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4078 u96 96),Z7589,(R Z271 u22 22)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u122 122),(R Z5002 u96 96),(R (R u90 (R Z1340 u82 82) 90) u122 122),(R (R u90 (R Z1340 u82 82) 90) u122 122)⟩,⟨(R u44 Z2267 44),Z6015,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3198,Z6893,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z545 79),(R Z4426 u96 96),(R Z7722 u122 122),(R u79 Z545 79)⟩,⟨Z1516,Z5156,Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R Z6224 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z7033 u122 122),Z3352,Z3352⟩⟩,⟨⟨Z702,Z4644,Z702,Z702⟩,⟨Z1818,(R Z5505 u87 87),Z1818,Z1818⟩,⟨(R u84 Z2693 84),Z6578,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3594,Z7149,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R Z7331 u122 122),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z4873 u72 72) u102 102) u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5782,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u127 Z3062 127),Z6815,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,Z4114,(R Z7629 u122 122),Z354⟩,⟨Z1382,(R Z5023 u102 102),Z1382,Z1382⟩,⟨Z2348,Z6069,Z2348,Z2348⟩,⟨(R u63 Z3232 63),Z6923,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4502 u120 120),Z7755,(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5188,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),Z6338,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,(R (R Z7052 u82 82) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z726 15),(R Z4710 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1857 104),Z5613,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2745 113),Z6662,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3633,(R Z7178 u82 82),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R Z7228 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4746 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1929,Z5671,Z1929,Z1929⟩,⟨(R u63 Z2820 63),Z6721,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z182,(R Z4002 u72 72),(R Z7397 u122 122),Z182⟩,⟨Z1142,Z4919,Z1142,Z1142⟩,⟨Z2229,(R Z5857 u120 120),Z2229,Z2229⟩,⟨Z3124,Z6842,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z449 65),(R Z4180 u120 120),(R Z7659 u122 122),(R u65 Z449 65)⟩,⟨(R u84 Z1429 84),(R Z5092 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2368,Z6134,Z2368,Z2368⟩,⟨(R u63 Z3266 63),Z6984,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4542 u96 96) u120 120),Z7805,(R u15 Z630 15)⟩,⟨(R u42 Z1723 42),(R (R Z5454 u87 87) u96 96),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2597 49),Z6462,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3501,Z7104,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R Z7248 u82 82),(R u1 Z37 1)⟩,⟨Z811,(R (R (R Z4804 u72 72) u87 87) u102 102),Z811,Z811⟩,⟨(R u104 Z2006 104),(R Z5716 u96 96),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),Z6740,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4040 u72 72) u120 120),Z7476,(R u65 Z237 65)⟩,⟨(R u90 Z1267 90),Z4981,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2251 44),Z5978,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3166 127),(R Z6873 u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4353 u87 87),Z7693,(R Z507 u106 106)⟩,⟨Z1482,Z5136,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6190 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7008 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z682,(R Z4606 u102 102),Z682,Z682⟩,⟨Z1797,(R (R Z5477 u87 87) u102 102),Z1797,Z1797⟩,⟨Z2664,Z6539,Z2664,Z2664⟩,⟨Z3553,Z7125,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3830,(R Z7279 u82 82),Z88⟩,⟨(R Z940 u20 20),(R (R Z4849 u72 72) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2089 42),(R Z5749 u96 96),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3025 63),Z6769,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4085 u102 102),Z7595,(R u86 Z290 86)⟩,⟨Z1350,(R Z5007 u96 96),Z1350,Z1350⟩,⟨Z2326,(R Z6026 u122 122),Z2326,Z2326⟩,⟨Z3203,(R Z6901 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z556 79),Z4454,Z7730,(R u79 Z556 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5161 u102 102),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2526 113),(R (R Z6231 u82 82) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,(R Z7037 u82 82),Z3372,Z3372⟩⟩,⟨⟨Z710,Z4678,Z710,Z710⟩,⟨(R u44 Z1826 44),(R Z5587 u96 96),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2707 49),Z6590,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3601,Z7160,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,Z7344,(R u65 Z130 65)⟩,⟨Z1038,(R Z4882 u72 72),Z1038,Z1038⟩,⟨(R u42 Z2144 42),(R Z5786 u120 120),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3073,Z6819,Z3073,Z3073⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4120,Z7633,(R (R Z378 u24 24) u40 40)⟩,⟨Z1390,(R Z5027 u102 102),Z1390,Z1390⟩,⟨Z2352,Z6090,Z2352,Z2352⟩,⟨(R u63 Z3244 63),Z6936,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z599,(R Z4513 u96 96),Z7763,Z599⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5192,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z6402,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z7059,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z734 15),Z4718,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1871,(R (R Z5622 u102 102) u120 120),Z1871,Z1871⟩,⟨Z2756,(R Z6671 u122 122),Z2756,Z2756⟩,⟨Z3642,(R Z7186 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3730,(R Z7234 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4750 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1933,(R Z5678 u102 102),Z1933,Z1933⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z194,(R Z4012 u72 72),Z7424,Z194⟩,⟨Z1235,(R (R Z4955 u87 87) u96 96),Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z5862,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6847 u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z460,(R Z4322 u87 87),(R Z7666 u122 122),Z460⟩,⟨(R u90 Z1436 90),(R Z5098 u87 87),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2390,Z6146,Z2390,Z2390⟩,⟨(R u63 Z3270 63),Z6990,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4550 u96 96),Z7813,(R u79 Z646 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2621 113),(R Z6490 u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z7109,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R Z7254 u82 82),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4811 u72 72) u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2015,(R (R Z5721 u96 96) u102 102),Z2015,Z2015⟩,⟨(R u49 Z2930 49),(R Z6747 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z247,(R Z4048 u72 72),Z7568,Z247⟩,⟨(R u90 Z1315 90),Z4990,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5991,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3186,Z6881,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4357 u87 87) u120 120),Z7697,(R u15 Z518 15)⟩,⟨Z1495,(R Z5143 u96 96),Z1495,Z1495⟩,⟨(R Z2478 u40 40),(R Z6199 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,Z7014,Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z4614 u102 102),Z690,Z690⟩,⟨Z1808,(R Z5487 u87 87),Z1808,Z1808⟩,⟨(R Z2672 u20 20),Z6558,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3572,Z7133,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R Z7287 u82 82),(R u1 Z92 1)⟩,⟨(R u84 Z953 84),(R (R Z4857 u72 72) u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2130 u106 106),(R (R Z5758 u102 102) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6778 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4092,Z7601,(R u15 Z305 15)⟩,⟨Z1357,(R Z5011 u96 96),Z1357,Z1357⟩,⟨Z2330,(R Z6034 u82 82),Z2330,Z2330⟩,⟨Z3219,(R Z6908 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u44 Z569 44),Z4466,Z7738,(R u44 Z569 44)⟩,⟨(R u86 Z1534 86),Z5166,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),(R Z6291 u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z7042 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z716,Z4686,Z716,Z716⟩,⟨(R u44 Z1833 44),(R Z5598 u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2727 113),(R Z6598 u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,Z7168,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z152,Z3885,Z7356,Z152⟩,⟨(R u86 Z1057 86),(R Z4900 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u44 (R u42 Z2148 42) 44),(R Z5803 u102 102),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨(R u44 Z3085 44),Z6826,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4148 u96 96),Z7641,(R u1 Z414 1)⟩,⟨Z1400,Z5043,Z1400,Z1400⟩,⟨Z2356,(R Z6098 u122 122),Z2356,Z2356⟩,⟨(R u127 Z3250 127),Z6968,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z608,(R (R Z4517 u96 96) u102 102),(R Z7767 u122 122),Z608⟩,⟨Z1629,(R (R Z5434 u87 87) u102 102),Z1629,Z1629⟩,⟨(R u49 Z2547 49),Z6412,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3463,Z7066,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z741 15),(R Z4726 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,(R Z5650 u120 120),Z1893,Z1893⟩,⟨(R Z2775 u22 22),(R Z6699 u122 122),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3651,(R Z7193 u82 82),Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33191 ok33191)
