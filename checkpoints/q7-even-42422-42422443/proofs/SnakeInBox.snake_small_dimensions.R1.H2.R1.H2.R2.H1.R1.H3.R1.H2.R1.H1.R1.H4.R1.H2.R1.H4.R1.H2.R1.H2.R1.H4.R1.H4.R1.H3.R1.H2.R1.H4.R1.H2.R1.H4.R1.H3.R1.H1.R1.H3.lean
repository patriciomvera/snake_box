import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s26520 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 8043645190834743672856) (lf 1400875) (lf 1400875)) (node (lf 16174932173) (lf 846753702135431180) (lf 16174932173) (lf 16174932173)) (node (lf 16712114405) (lf 9002812825677532119052) (lf 16712114405) (lf 16712114405))) (node (node (lf 11476770955) (lf 878301993096364056) (lf 11476770955) (lf 11476770955)) (node (lf 16443220149) (lf 131953073193006) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 12818645028) (lf 1794139) (lf 1794139)) (node (lf 141304224719037) (lf 107759119400980) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5570453523) (lf 918841538044854318) (lf 5570453523) (lf 5570453523)) (node (lf 139101174472861) (lf 138555109113976) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 108858631249990) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 1099008059235991590) (lf 3383707) (lf 3383707))) (node (node (lf 10537361549) (lf 5756068777307456864272) (lf 10537361549) (lf 10537361549)) (node (lf 118211393151111) (lf 9298140910026889052236) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135039063399416036) (lf 891806189405683720) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 1062960569982451786) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3342709) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 9298086838244058185752) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174882961) (lf 12818087956) (lf 16174882961) (lf 16174882961)) (node (lf 16712130791) (lf 7748542315054057996300) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000833945388945089052676) (lf 10469269532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 2039991) (lf 13423263798) (lf 2039991) (lf 2039991)) (node (lf 14698520733) (lf 115461539381286) (lf 14698520733) (lf 14698520733)) (node (lf 909407) (lf 134148203528228) (lf 909407) (lf 909407))) (node (node (lf 1677910023) (lf 981891933365026870) (lf 1677910023) (lf 1677910023)) (node (lf 1564847) (lf 8855301945472603127860) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 1062972121699680338) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 882803390479368242) (lf 3490065) (lf 3490065))) (node (node (lf 1564833) (lf 123154966773776) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385788735498) (lf 8855446081551400173658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 945859281344233480) (lf 16040943823) (lf 16040943823)) (lf 3211591))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 112160655638556) (lf 1466419) (lf 1466419)) (node (lf 14698602707) (lf 122608834625556) (lf 14698602707) (lf 14698602707)) (node (lf 17249018101) (lf 115454224138260) (lf 17249018101) (lf 17249018101))) (node (node (lf 5301723147) (lf 11677319203) (lf 5301723147) (lf 5301723147)) (node (lf 32439015923739) (lf 131954281152576) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 882810542271004722) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 1062952873400696868) (lf 1958079) (lf 1958079))) (node (node (lf 1253401) (lf 131954818703472) (lf 1253401) (lf 1253401)) (node (lf 680003) (lf 918844287629230138) (lf 680003) (lf 680003)) (node (lf 1621361843598311524) (lf 882782497342062600) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490079) (lf 7748515319844572790844) (lf 3490079) (lf 3490079))) (node (node (lf 4362346521) (lf 85772107743256) (lf 4362346521) (lf 4362346521)) (node (lf 13758980293) (lf 12818087944) (lf 13758980293) (lf 13758980293)) (node (lf 1974509) (lf 1098993765584617480) (lf 1974509) (lf 1974509)) (lf 3539279))) (node (node (node (lf 13745036271623) (lf 927848735286345744) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929061901273685835922) (lf 1008916278163537948) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7986667543) (lf 93464864047140) (lf 7986667543) (lf 7986667543)) (node (lf 2072701) (lf 882803388063301652) (lf 2072701) (lf 2072701))) (node (node (lf 1224988445433233416) (lf 1638467) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9224227823600260169882) (lf 138552156323916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843843) (lf 909834889686761540) (lf 843843) (lf 843843)) (node (lf 17249018097) (lf 846774590507466790) (lf 17249018097) (lf 17249018097))) (node (node (lf 14698111123) (lf 1135020368882270286) (lf 14698111123) (lf 14698111123)) (node (lf 8412634141899923931268) (lf 981897981886939214) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16846250155) (lf 93461307228168) (lf 16846250155) (lf 16846250155)) (node (lf 3309867) (lf 7453376426261984362564) (lf 3309867) (lf 3309867))) (node (node (lf 352291) (lf 136349643374616) (lf 352291) (lf 352291)) (node (lf 130305886822541) (lf 129755190755336) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846315699) (lf 801717702841630732) (lf 16846315699) (lf 16846315699)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 10994736881380117200906) (lf 1008916277895102488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893181585) (lf 1004410478438940684) (lf 13893181585) (lf 13893181585)) (node (lf 16443547829) (lf 7748479264659274694668) (lf 16443547829) (lf 16443547829))) (node (node (lf 11476885643) (lf 918841536568459288) (lf 11476885643) (lf 11476885643)) (node (lf 65424633258023) (lf 102266661453876) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696389844702937114) (lf 134153237332004) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980549869) (lf 1098987168514752532) (lf 16980549869) (lf 16980549869))) (node (node (lf 14161240211) (lf 1008913530592428078) (lf 14161240211) (lf 14161240211)) (node (lf 9298023808194401697948) (lf 9150449847353957941294) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 7305793452179133595690) (lf 3178761) (lf 3178761))) (node (node (lf 12684861581) (lf 7526956208386795044880) (lf 12684861581) (lf 12684861581)) (node (lf 8486466154191170060422) (lf 8265105228598277226574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135039063399366860) (lf 1098971775351734280) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3440961) (lf 1098993765584797778) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 16040452267) (lf 9150566928849641881624) (lf 16040452267) (lf 16040452267)) (node (lf 1080977173958426768) (lf 6375653396) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16577880247) (lf 8707809035685718540300) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479093893) (lf 878300893853155356) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711688373) (lf 13423296570) (lf 16711688373) (lf 16711688373)) (node (lf 1843357) (lf 129757338239014) (lf 1843357) (lf 1843357)) (node (lf 2105591) (lf 93465468026916) (lf 2105591) (lf 2105591))) (node (node (lf 5838659591) (lf 1135014320695902262) (lf 5838659591) (lf 5838659591)) (node (lf 11806492703664705601568) (lf 1008916279774150708) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 129755190755432) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 891810589734125618) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 9150368766067990708240) (lf 1564827) (lf 1564827)) (node (lf 8634004080183119200394) (lf 9150666047623862812768) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 909834881834975240) (lf 16040714415) (lf 16040714415)) (lf 3342663))) (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (node (lf 63225878470707) (lf 123155772080156) (lf 63225878470707) (lf 63225878470707)) (node (lf 14698569875) (lf 122609640030228) (lf 14698569875) (lf 14698569875)) (node (lf 8389615707) (lf 93461307244564) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 12080144436) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648939) (lf 13826064462) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 1062972119552196658) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 1062957271447273508) (lf 8658067553) (lf 8658067553))) (node (node (lf 2214797321) (lf 963882476215304227) (lf 2214797321) (lf 2214797321)) (node (lf 1728707) (lf 1117002671636545600) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 1098955282677071880) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 7453376421863937851452) (lf 3227941) (lf 3227941))) (node (node (lf 6510092321) (lf 8264843990133075312664) (lf 6510092321) (lf 6510092321)) (node (lf 13758980293) (lf 14965587976) (lf 13758980293) (lf 13758980293)) (node (lf 7852679219) (lf 76968230027276) (lf 7852679219) (lf 7852679219)) (lf 3277139))) (node (node (node (lf 1188959098322862084) (lf 1008913528579162128) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325524299827) (lf 8265069172313467502620) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951430) (lf 103360468844580) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419772) (lf 97863514603540) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 9731956877) (lf 14362632278) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311931) (lf 123159664394326) (lf 68723839311931) (lf 68723839311931)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9482761497348356702400) (lf 882808885621522470) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 8043618171440365453450) (lf 1117010368419266646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687883271) (lf 1117010368754810966) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930667) (lf 108856349065224) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457327) (lf 9002920942854914785348) (lf 3457327) (lf 3457327))) (node (node (lf 1315079680977813508) (lf 8264925054926368129048) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12322920488879339946054) (lf 134153237331976) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727597867061) (lf 909804095509135372) (lf 68727597867061) (lf 68727597867061)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 129205167022219) (lf 8043699234030272217112) (lf 129205167022219) (lf 129205167022219)) (node (lf 15101173961) (lf 1004418175020449804) (lf 15101173961) (lf 15101173961)) (node (lf 8121147495) (lf 7305793435686459179020) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 981891931351760920) (lf 1155085) (lf 1155085)) (node (lf 12282388631) (lf 113261777895476) (lf 12282388631) (lf 12282388631)) (node (lf 16846119115) (lf 105015306240038) (lf 16846119115) (lf 16846119115)) (node (lf 9445872513900345131196) (lf 115455700910100) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29138736029701) (lf 109964250480692) (lf 29138736029701) (lf 29138736029701)) (node (lf 1564735) (lf 9298086850338686091310) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 122609103339594) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 1062942977796407338) (lf 3326217) (lf 3326217))) (node (node (lf 778273) (lf 95667175669776) (lf 778273) (lf 778273)) (node (lf 1663051) (lf 9150566958536455831630) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 909824986230177800) (lf 7584211023) (lf 7584211023)) (lf 3547567))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 1581231) (lf 9298167903037351002136) (lf 1581231) (lf 1581231)) (node (lf 1728595) (lf 97862910623764) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 9003074034455920082956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 918820095555379338) (lf 927848736091652124) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1581209) (lf 136351925076026) (lf 1581209) (lf 1581209)) (node (lf 2072781) (lf 882798991828877354) (lf 2072781) (lf 2072781)) (node (lf 2056439) (lf 909824986230177828) (lf 2056439) (lf 2056439))) (node (node (lf 12282175639) (lf 1008913531397734458) (lf 12282175639) (lf 12282175639)) (node (lf 12953559201) (lf 8855364995867386429492) (lf 12953559201) (lf 12953559201)) (node (lf 6912794663) (lf 134148204068959) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 9002920932959310135346) (lf 3440925) (lf 3440925))) (node (node (lf 1826967) (lf 981894679593959440) (lf 1826967) (lf 1826967)) (node (lf 59928551710789) (lf 107764958093380) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 909835981346619400) (lf 70926084186217) (lf 70926084186217)) (lf 3293515))) (node (node (node (lf 4764803079) (lf 878287698908119056) (lf 4764803079) (lf 4764803079)) (node (lf 102816485367955) (lf 900818891990007836) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443400389) (lf 129749620613140) (lf 16443400389) (lf 16443400389)) (node (lf 8255135803) (lf 108856349081620) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892706443) (lf 12483584058) (lf 13892706443) (lf 13892706443)) (node (lf 138001394393259) (lf 16107765872) (lf 138001394393259) (lf 138001394393259)) (node (lf 2105569) (lf 1099000916571226162) (lf 2105569) (lf 2105569)) (node (lf 8658034753) (lf 111057654333476) (lf 8658034753) (lf 8658034753))) (node (node (lf 6107144219) (lf 1080976073842098252) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512599404548) (lf 8855446067257749012544) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 103358119706632) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 8707773033276978577468) (lf 3162407) (lf 3162407))) (node (node (lf 15100813469) (lf 102264782405656) (lf 15100813469) (lf 15100813469)) (node (lf 1679557) (lf 107764957872136) (lf 1679557) (lf 1679557)) (node (lf 7718199347) (lf 882782497342128140) (lf 7718199347) (lf 7718199347)) (lf 3211609))) (node (node (node (lf 1138699) (lf 1135014318145765392) (lf 1138699) (lf 1138699)) (node (lf 33538661720085) (lf 98967723868206) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 122608700391460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025498824900668) (lf 891816085010481172) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10805715085) (lf 15033983072) (lf 10805715085) (lf 10805715085)) (node (lf 35738221977629) (lf 123159932829786) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 122608700686404) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 107759119400998) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025421) (lf 1117012567442522202) (lf 33537051025421) (lf 33537051025421)) (node (lf 12027736550504384708614) (lf 1117024662405972080) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722662989) (lf 129749620129800) (lf 62129722662989) (lf 62129722662989)) (node (lf 3424565) (lf 1098986069003403332) (lf 3424565) (lf 3424565))) (node (node (lf 10773348927598900822020) (lf 7527082313574408159256) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893197967) (lf 76972189450252) (lf 13893197967) (lf 13893197967)) (node (lf 13724936101522781798452) (lf 1098955282677268492) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 1053944578863022218) (lf 7896134288639582126104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101173905) (lf 1062926485121916940) (lf 15101173905) (lf 15101173905)) (node (lf 7986798679) (lf 9002893890470824935436) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944059559941) (lf 1116999920173121560) (lf 15944059559941) (lf 15944059559941)) (node (lf 1581239) (lf 136351522422836) (lf 1581239) (lf 1581239)) (node (lf 15101288605) (lf 107764957872166) (lf 15101288605) (lf 15101288605)) (node (lf 1007735) (lf 93461307244580) (lf 1007735) (lf 1007735))) (node (node (lf 10182836929063844724740) (lf 1135014320561684532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 516143) (lf 9297996781644673400884) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 115461539561554) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 9002857882564526833714) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614215221262) (lf 13422952464) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385855918146) (lf 8265123247394833252438) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194347) (lf 1098976173398310920) (lf 16175194347) (lf 16175194347)) (lf 3260741))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 1581201) (lf 100066027552796) (lf 1581201) (lf 1581201)) (node (lf 12470512453668972421186) (lf 107764957872148) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121131113) (lf 103358119837716) (lf 8121131113) (lf 8121131113))) (node (node (lf 1140973579) (lf 1080971123422527516) (lf 1140973579) (lf 1140973579)) (node (lf 1116998272919437464) (lf 113262583201856) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1135030266031079580) (lf 1098983323848310826) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 2023663) (lf 1098976173398310948) (lf 2023663) (lf 2023663))) (node (node (lf 12282159239) (lf 117661166649379) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 918844287360794678) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 76967156219912) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 1098976173398753330) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 8265069165716397735952) (lf 2214830097) (lf 2214830097)) (node (lf 1495254455082893380) (lf 4228022280) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1657395039200723048) (lf 111057654333448) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359055))) (node (node (node (lf 79187223900077411688054791) (lf 109964250185744) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 6863008549520194945170) (lf 8265006121918684200988) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839151175) (lf 134155384815636) (lf 5839151175) (lf 5839151175)) (node (lf 16846315707) (lf 882798990016725012) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 12885450816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010609527555859234970) (lf 119860458373196) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 1062954528037240892) (lf 876645) (lf 876645)) (node (lf 17249050873) (lf 129749620686884) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361547) (lf 981897981551394894) (lf 10537361547) (lf 10537361547)) (node (lf 15369576645) (lf 1008918480139583564) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 6979485704) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 9002956967253887303740) (lf 3326247) (lf 3326247))) (node (node (lf 8265006124671490523280) (lf 117657945423896) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1679501) (lf 115455096930312) (lf 1679501) (lf 1679501)) (node (lf 16443662515) (lf 76972793430028) (lf 16443662515) (lf 16443662515)) (lf 3391835))) (node (node (node (lf 2885902347) (lf 10201096216) (lf 2885902347) (lf 2885902347)) (node (lf 11363716799950764785684) (lf 13423198254) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120967193) (lf 111057050353700) (lf 8120967193) (lf 8120967193)) (node (lf 139105067180221) (lf 1098981670956531732) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1543675923) (lf 16644595832) (lf 1543675923) (lf 1543675923)) (node (lf 106115557187741) (lf 136354475212896) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892547) (lf 1098986074036666436) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1098987168514752550) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799962132) (lf 1135030264486920288) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 113812943986823) (lf 9298086866831360507980) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429734148749317144652) (lf 129749620146184) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3473719) (lf 1062958370959196230) (lf 3473719) (lf 3473719))) (node (node (lf 10846928735012479320070) (lf 7084387477402337886232) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532717199) (lf 122604942032908) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549875) (lf 1062926485121449996) (lf 16980549875) (lf 16980549875)) (lf 3309923))))) (node (node (node (node (node (lf 90117) (lf 3342697) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 8265006119719660945432) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893214353) (lf 1004406080392364044) (lf 13893214353) (lf 13893214353)) (node (lf 16712114357) (lf 7231970430594467725324) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624254603) (lf 878304192119652376) (lf 13624254603) (lf 13624254603)) (node (lf 134153036538034) (lf 136351119769646) (lf 134153036538034) (lf 134153036538034)) (node (lf 50033349713947) (lf 6980100132) (lf 50033349713947) (lf 50033349713947)) (node (lf 17249050861) (lf 1062957271447273492) (lf 17249050861) (lf 17249050861))) (node (node (lf 12013723795) (lf 927848737299611694) (lf 12013723795) (lf 12013723795)) (node (lf 139100905971869) (lf 6862999539014284247086) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990851) (lf 122608834904134) (lf 1990851) (lf 1990851)) (node (lf 3408135) (lf 6936777505910978658346) (lf 3408135) (lf 3408135))) (node (node (lf 12684861595) (lf 83572547584016) (lf 12684861595) (lf 12684861595)) (node (lf 8486466157489772093634) (lf 9150593979034708475980) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080994218402152652) (lf 909820588183601160) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3350935) (lf 1098989367538286666) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 8265105198911463276568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16175079569) (lf 6375637012) (lf 16175079569) (lf 16175079569)) (node (lf 16712130775) (lf 909804097522712588) (lf 16712130775) (lf 16712130775))) (node (node (lf 9887797105876965343236) (lf 10940022812) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16711606425) (lf 123157516910646) (lf 16711606425) (lf 16711606425)) (node (lf 16980336797) (lf 122609640030246) (lf 16980336797) (lf 16980336797)) (node (lf 909375) (lf 801734195516096548) (lf 909375) (lf 909375))) (node (node (lf 3691192343) (lf 1008913531129298998) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1098993770618060882) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 9002893911361545863218) (lf 3522833) (lf 3522833))) (node (node (lf 1826977) (lf 131951059927056) (lf 1826977) (lf 1826977)) (node (lf 129207314768011) (lf 9150593986731289870426) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943791) (lf 103361072824328) (lf 16040943791) (lf 16040943791)) (lf 3227975))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 32439284441139) (lf 113260167282716) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309215443) (lf 111057050353684) (lf 16309215443) (lf 16309215443)) (node (lf 140754200477940) (lf 6979616788) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3154239495) (lf 11678277678) (lf 3154239495) (lf 3154239495)) (node (lf 67623924949035) (lf 136352327729216) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 882803389875388466) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 1098981670956531748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1677910037) (lf 136352865214584) (lf 1677910037) (lf 1677910037)) (node (lf 1614019) (lf 918844288031883328) (lf 1614019) (lf 1614019)) (node (lf 1621361844068098150) (lf 909804095508938760) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3522847) (lf 882808888037507132) (lf 3522847) (lf 3522847))) (node (node (lf 6509830169) (lf 6641530511643681980440) (lf 6509830169) (lf 6509830169)) (node (lf 1679563) (lf 6375637000) (lf 1679563) (lf 1679563)) (node (lf 2105585) (lf 129749620686856) (lf 2105585) (lf 2105585)) (lf 3162451))) (node (node (node (lf 13745036271621) (lf 963877532305375248) (lf 13745036271621) (lf 13745036271621)) (node (lf 1482805) (lf 1135017067730141212) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 105015306240036) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889492541) (lf 891810587452260372) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1224996691971784716) (lf 1638595) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1548349) (lf 119860592590926) (lf 1548349) (lf 1548349)) (node (lf 843811) (lf 909834883244310596) (lf 843811) (lf 843811)) (node (lf 17249018081) (lf 882803388063301670) (lf 17249018081) (lf 17249018081))) (node (node (lf 12550627467) (lf 981902379597906006) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 1008919579651211342) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 97859890610184) (lf 15772246187) (lf 15772246187)) (node (lf 3326251) (lf 8707755023276515573828) (lf 3326251) (lf 3326251))) (node (node (lf 417827) (lf 138548666662936) (lf 417827) (lf 417827)) (node (lf 15906480269) (lf 129749620613128) (lf 15906480269) (lf 15906480269)) (node (lf 16309182643) (lf 846753699786424332) (lf 16309182643) (lf 16309182643)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 1080973871933161496) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16175079631) (lf 891789698409218060) (lf 16175079631) (lf 16175079631)) (node (lf 9298276040563618513076) (lf 846753702739410956) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624369291) (lf 927848735823216664) (lf 13624369291) (lf 13624369291)) (node (lf 65424633159703) (lf 105565196386356) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698569931) (lf 134148203995172) (lf 14698569931) (lf 14698569931)) (node (lf 139104664527037) (lf 111057654333460) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 14161436819) (lf 14161436819)) (node (lf 1135012671898730652) (lf 927851486078681134) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 945866978798223434) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 7748515309948968140842) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413228684) (lf 8264825971336519286800) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8486466157489704943750) (lf 9150548944137946316878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 846774590507466760) (lf 1957999) (lf 1957999)) (node (lf 3473729) (lf 9003074072938827055186) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 16040452239) (lf 9298140881439586730008) (lf 16040452239) (lf 16040452239)) (node (lf 1080987069697327248) (lf 14965587988) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16577781975) (lf 9002956940865608237068) (lf 16577781975) (lf 16577781975))) (node (node (lf 702640716170477700) (lf 878301993364799516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1482905) (lf 112162668904506) (lf 1482905) (lf 1482905)) (node (lf 16980385997) (lf 134153237332006) (lf 16980385997) (lf 16980385997)) (node (lf 2105583) (lf 846774590507466788) (lf 2105583) (lf 2105583))) (node (node (lf 5838921751) (lf 918841538850160698) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705601568) (lf 1135017069340753972) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 129749620686943) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 9002902918560800620594) (lf 3326229) (lf 3326229))) (node (node (lf 1826971) (lf 8264952072126085890064) (lf 1826971) (lf 1826971)) (node (lf 8634058123378647646346) (lf 14965792788) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8855513644349823500462) (lf 107759119400968) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3162443))) (node (node (node (lf 1006706695) (lf 123158389325859) (lf 1006706695) (lf 1006706695)) (node (lf 63225878437907) (lf 131951865233436) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 12818645012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 97859890626580) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 13087703092) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648923) (lf 14362935382) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 1098976173398417458) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 1098986069003108388) (lf 8658067521) (lf 8658067521))) (node (node (lf 10738671766) (lf 963882483530252364) (lf 10738671766) (lf 10738671766)) (node (lf 1613893) (lf 1135017070146060352) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 2416082952) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 8707755018878469062716) (lf 3260709) (lf 3260709))) (node (node (lf 10805813401) (lf 9297861658262689251352) (lf 10805813401) (lf 10805813401)) (node (lf 112713566560397) (lf 105014769303560) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896979) (lf 76968364245004) (lf 7986896979) (lf 7986896979)) (lf 3293523))) (node (node (node (lf 1188963496369373188) (lf 1080971122617221136) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 29140480991253) (lf 8265105201110486532124) (lf 29140480991253) (lf 29140480991253)) (node (lf 999917328870719638) (lf 122608163455012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020102025499227619388) (lf 1062947375842476052) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 9731956877) (lf 14362894422) (lf 9731956877) (lf 9731956877)) (node (lf 33539064504349) (lf 131955757547606) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 1004418178778546244) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1062952873400696870) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 1135024766928781398) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511682) (lf 1008926176720978010) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722712141) (lf 111055640756232) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506479) (lf 945863680867319876) (lf 3506479) (lf 3506479))) (node (node (lf 1315106070263537698) (lf 9297942723055982067736) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12322920488879339945998) (lf 134148203995144) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250681444) (lf 945832893064970252) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 1138821) (lf 1138821)) (node (lf 837765199679471754) (lf 8265060162915189489688) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174915785) (lf 105012756545548) (lf 16174915785) (lf 16174915785)) (node (lf 8121147479) (lf 7453367388276404027404) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559947) (lf 1008913529116033048) (lf 15944059559947) (lf 15944059559947)) (node (lf 16577388723) (lf 117659824472116) (lf 16577388723) (lf 16577388723)) (node (lf 14698504347) (lf 122607492284454) (lf 14698504347) (lf 14698504347)) (node (lf 1056891) (lf 129749620686868) (lf 1056891) (lf 1056891))) (node (node (lf 83417800140907063963435012) (lf 918841538447507508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 532543) (lf 9150566940944269787182) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1062960569982378058) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 7231970451485188653106) (lf 3195149) (lf 3195149))) (node (node (lf 221207) (lf 98965710602256) (lf 221207) (lf 221207)) (node (lf 50033081294923) (lf 9298140911126400680014) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 945853783786012680) (lf 7584210991) (lf 7584210991)) (lf 3178821))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 1433745) (lf 9298275989428408090648) (lf 1433745) (lf 1433745)) (node (lf 63228026216531) (lf 122607492284436) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 2550431764) (lf 2039929) (lf 2039929))) (node (node (lf 918820095354028164) (lf 963877533110681628) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2040001) (lf 138550948364346) (lf 2040001) (lf 2040001)) (node (lf 1679517) (lf 891806191083634730) (lf 1679517) (lf 1679517)) (node (lf 2056431) (lf 945853783786012708) (lf 2056431) (lf 2056431))) (node (node (lf 14429659287) (lf 1116999922454822970) (lf 14429659287) (lf 14429659287)) (node (lf 17248559293) (lf 8265105214304626065460) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 134155384815720) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 945853785262669874) (lf 3473693) (lf 3473693))) (node (node (lf 1564815) (lf 1008916277358231568) (lf 1564815) (lf 1564815)) (node (lf 42336231399437) (lf 14966128703) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 108858631045128) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342667))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 2617368583) (lf 2617368583)) (node (lf 133603213615283) (lf 8264952078723155656732) (lf 133603213615283) (lf 133603213615283)) (node (lf 2007237) (lf 129757338238996) (lf 2007237) (lf 2007237)) (node (lf 16980599027) (lf 6979633172) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222791) (lf 12482797626) (lf 11745222791) (lf 11745222791)) (node (lf 102816351084699) (lf 16644636792) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843361) (lf 882810542942093372) (lf 1843361) (lf 1843361)) (node (lf 8657969249) (lf 1062960569982205988) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959644179) (lf 1117004870861127756) (lf 3959644179) (lf 3959644179)) (node (lf 1459221259480481796) (lf 9150593972437638709312) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 107756703088648) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 9002920938456868274236) (lf 3211559) (lf 3211559))) (node (node (lf 10805780625) (lf 105563317338136) (lf 10805780625) (lf 10805780625)) (node (lf 15906480325) (lf 107758515421192) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395719213236274) (lf 891789696731086860) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3277145))) (node (node (node (lf 2885787659) (lf 878287699444989976) (lf 2885787659) (lf 2885787659)) (node (lf 64325524299813) (lf 100067235512366) (lf 64325524299813) (lf 64325524299813)) (node (lf 8120967255) (lf 108858027065380) (lf 8120967255) (lf 8120967255)) (node (lf 16980599029) (lf 945859281344233492) (lf 16980599029) (lf 16980599029))) (node (node (lf 1187981) (lf 16107462768) (lf 1187981) (lf 1187981)) (node (lf 68723839311925) (lf 131956025983066) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 1062957277017636932) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 1062957271447273510) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 1135026965952036954) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821735768159698950) (lf 7896134317226884448332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930637) (lf 134148203511816) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359031) (lf 9003074065242245660740) (lf 3359031) (lf 3359031))) (node (node (lf 30239724199943) (lf 7896017195049270280216) (lf 30239724199943) (lf 30239724199943)) (node (lf 16040714439) (lf 122604941901836) (lf 16040714439) (lf 16040714439)) (node (lf 13724936103172250566708) (lf 801717702841647116) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 1138823) (lf 1138823)) (node (lf 8633913991695749628042) (lf 8043708241229526974488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174915729) (lf 1098983321835044876) (lf 16174915729) (lf 16174915729)) (node (lf 7986667575) (lf 7453376395475658784780) (lf 7986667575) (lf 7986667575))) (node (node (lf 42332338626565) (lf 1134990677302861848) (lf 42332338626565) (lf 42332338626565)) (node (lf 12953510041) (lf 138550545711156) (lf 12953510041) (lf 12953510041)) (node (lf 1794253) (lf 122608700391462) (lf 1794253) (lf 1794253)) (node (lf 1007727) (lf 97859890626596) (lf 1007727) (lf 1007727))) (node (node (lf 10182836931262867980292) (lf 109964250497078) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1581247) (lf 900825490670485556) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 115455701016658) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 7305793456577180106802) (lf 3375377) (lf 3375377))) (node (node (lf 1319067) (lf 112159850332176) (lf 1319067) (lf 1319067)) (node (lf 99739700883462732043010058) (lf 9150566962934502342742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 882808885621522440) (lf 16175194343) (lf 16175194343)) (lf 3293509))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 1974465) (lf 102265050841116) (lf 1974465) (lf 1974465)) (node (lf 12470404365078690807826) (lf 107758515421204) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8658034793) (lf 107756703219732) (lf 8658034793) (lf 8658034793))) (node (node (lf 1140973575) (lf 1116982328255512604) (lf 1140973575) (lf 1140973575)) (node (lf 1531963) (lf 117660629778496) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1098971775352168490) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 882808885621522468) (lf 2023647) (lf 2023647))) (node (node (lf 14429642887) (lf 117661167542358) (lf 14429642887) (lf 14429642887)) (node (lf 565315) (lf 9298077847537477845046) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 76968229961736) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408159) (lf 9003074055346641010738) (lf 3408159) (lf 3408159))) (node (node (lf 4362346525) (lf 8265105194513416765456) (lf 4362346525) (lf 4362346525)) (node (lf 1495237412451287052) (lf 12817956872) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657395039200706664) (lf 1062960569982205960) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3408207))) (node (node (node (lf 13355835527) (lf 918823943845543952) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273753084066) (lf 918844285615964188) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7986667603) (lf 12818104356) (lf 7986667603) (lf 7986667603)) (node (lf 16846250171) (lf 93465468026900) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029098) (lf 123158993305676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 1098981670956818492) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 134148204068900) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550643867) (lf 1008919579315667022) (lf 12550643867) (lf 12550643867)) (node (lf 13490495621) (lf 1117004871196672076) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 129749619998728) (lf 16040943819) (lf 16040943819)) (node (lf 3162411) (lf 1062952873401057340) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 119856968712216) (lf 1335331) (lf 1335331)) (node (lf 15906480269) (lf 12818645000) (lf 15906480269) (lf 15906480269)) (node (lf 16577880275) (lf 1062926485121302540) (lf 16577880275) (lf 16577880275)) (lf 3473755))) (node (node (node (lf 5033517067) (lf 13087473688) (lf 5033517067) (lf 5033517067)) (node (lf 12685058227) (lf 112161863598126) (lf 12685058227) (lf 12685058227)) (node (lf 189124053827670) (lf 115461539381284) (lf 189124053827670) (lf 189124053827670)) (node (lf 16980598973) (lf 891820483057057812) (lf 16980598973) (lf 16980598973))) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (node (lf 139101174472891) (lf 138553498501216) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892515) (lf 1098986069003329604) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1098989367538040870) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799962124) (lf 1117024662070427760) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127008023060679) (lf 8265105227498765598796) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788191944845590604) (lf 134148203528200) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3506487) (lf 1098987168515031110) (lf 3506487) (lf 3506487))) (node (node (lf 10847144912193109418018) (lf 900825488791437336) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8781650092016033906830) (lf 122604942049292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662517) (lf 1098955282677284876) (lf 16443662517) (lf 16443662517)) (lf 3342691))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 10994520702000933650442) (lf 9150449835259330035736) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15101190345) (lf 882810539720867852) (lf 15101190345) (lf 15101190345)) (node (lf 16980549861) (lf 7305757406889440149516) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 109964250251288) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 138550143057966) (lf 1499191) (lf 1499191)) (node (lf 12765570287405265141786) (lf 14966128676) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141304224653501) (lf 1098986069003108372) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161207443) (lf 963877534318641198) (lf 14161207443) (lf 14161207443)) (node (lf 864795044787683484) (lf 7084360467899201519662) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990819) (lf 1062958370959122502) (lf 1990819) (lf 1990819)) (node (lf 3424519) (lf 7231925411090868355114) (lf 3424519) (lf 3424519))) (node (node (lf 10805813389) (lf 6641512492847125954576) (lf 10805813389) (lf 10805813389)) (node (lf 7896134315035445444742) (lf 9298167931624653324364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135039063399416012) (lf 945849385739436040) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3375425) (lf 9003074068540780544074) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3277175) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594819598) (lf 9298122867041077215256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1080987069697327304) (lf 14965571604) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16712130743) (lf 9002920912068589207564) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887797112474035109892) (lf 10469531676) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1581237) (lf 131953610063926) (lf 1581237) (lf 1581237)) (node (lf 1843405) (lf 12818645030) (lf 1843405) (lf 1843405)) (node (lf 115457138689183988937637950) (lf 846770192460890148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5838675991) (lf 1080971125167358006) (lf 5838675991) (lf 5838675991)) (node (lf 1441187619047702560) (lf 918844287226576948) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 134156258156740) (lf 1098993765584724050) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178773) (lf 7453376416366379712562) (lf 3178773) (lf 3178773))) (node (node (lf 1269911) (lf 136349106503696) (lf 1269911) (lf 1269911)) (node (lf 8634058124478226456770) (lf 9298167939321234718810) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 1062952873400696840) (lf 16040911055) (lf 16040911055)) (lf 3260743))) (node (node (node (lf 13221601413) (lf 3506559) (lf 13221601413) (lf 13221601413)) (node (lf 30240126951443) (lf 117658213859356) (lf 30240126951443) (lf 30240126951443)) (node (lf 14430134419) (lf 122609103093780) (lf 14430134419) (lf 14430134419)) (node (lf 2056315) (lf 129749620129812) (lf 2056315) (lf 2056315))) (node (node (lf 5301723143) (lf 11677491246) (lf 5301723143) (lf 5301723143)) (node (lf 67623924883483) (lf 138551351017536) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843423) (lf 1004410480989077554) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 909834881834975268) (lf 8658067577) (lf 8658067577))) (node (node (lf 1677910025) (lf 138551888470140) (lf 1677910025) (lf 1677910025)) (node (lf 1630403) (lf 963880284305670208) (lf 1630403) (lf 1630403)) (node (lf 1621361844068098148) (lf 76972793364488) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3178789) (lf 8707746011679214305340) (lf 3178789) (lf 3178789))) (node (node (lf 4362346513) (lf 7084252369413516525592) (lf 4362346513) (lf 4362346513)) (node (lf 15906480331) (lf 14965571592) (lf 15906480331) (lf 15906480331)) (node (lf 1990771) (lf 134148204068872) (lf 1990771) (lf 1990771)) (lf 3195219))) (node (node (node (lf 9739988966106397196292) (lf 981874338628845584) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538661834789) (lf 8265060165114212745244) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211661586583) (lf 122607492284452) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 909824986230177812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1224996691971784712) (lf 13691543628) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35738222026805) (lf 123159127523406) (lf 35738222026805) (lf 35738222026805)) (node (lf 942187) (lf 1004413780731969604) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 1062947375842476070) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111115) (lf 1008923977362178134) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 981902379933450326) (lf 47834057990151) (lf 47834057990151)) (node (lf 9224444023324234301610) (lf 103358119837704) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 7748542345840383574084) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 6641611576436974796824) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 129757338238984) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 882782497342259212) (lf 2007157) (lf 2007157)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 102816082649227) (lf 7600977376260437671960) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101190289) (lf 909804096918732812) (lf 15101190289) (lf 15101190289)) (node (lf 2023543) (lf 8707709956493916209164) (lf 2023543) (lf 2023543))) (node (node (lf 13624500363) (lf 963859940656201752) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503578646) (lf 13423247412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16846119123) (lf 134155384815652) (lf 16846119123) (lf 16846119123)) (node (lf 16980549821) (lf 1062960569982205972) (lf 16980549821) (lf 16980549821))) (node (node (lf 945853788618670227) (lf 1135014320159031342) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1135011022429913244) (lf 1008916279371497518) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852597349) (lf 111063493050442) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 882798992432857130) (lf 3227913) (lf 3227913))) (node (node (lf 270363) (lf 85771570872336) (lf 270363) (lf 270363)) (node (lf 13490512069) (lf 8265123242996786741326) (lf 13490512069) (lf 13490512069)) (node (lf 7584211051) (lf 882803388063301640) (lf 7584211051) (lf 7584211051)) (node (lf 3506497) (lf 1099008059235991656) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 8855446045267516456984) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080987069697294480) (lf 122606955347988) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577781943) (lf 1062926485121990668) (lf 16577781943) (lf 16577781943))) (node (node (lf 7526974222789667537028) (lf 109964250284060) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2039989) (lf 113262180548666) (lf 2039989) (lf 2039989)) (node (lf 15101173917) (lf 134155384815654) (lf 15101173917) (lf 15101173917)) (node (lf 2105567) (lf 882803388063301668) (lf 2105567) (lf 2105567))) (node (node (lf 10268893331) (lf 963877535123947578) (lf 10268893331) (lf 10268893331)) (node (lf 1441222253865320480) (lf 8265060178308352278580) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274535) (lf 129757338239080) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 7748542335944778924082) (lf 3375389) (lf 3375389))) (node (node (lf 1237135) (lf 8265006115321614434320) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 12818571300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974385) (lf 1062957271447273480) (lf 1974385) (lf 1974385)) (lf 3244363))) (node (node (node (lf 1543577607) (lf 878285499884830736) (lf 1543577607) (lf 1543577607)) (node (lf 92487031301390908245950482) (lf 136349911810076) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728709) (lf 6980100116) (lf 1728709) (lf 1728709)) (node (lf 8255332443) (lf 103358119854100) (lf 8255332443) (lf 8255332443))) (node (node (lf 13892722831) (lf 12215148598) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393267) (lf 14631370842) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 1098983324385181746) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 108858631045156) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269787) (lf 981896882039767116) (lf 1269787) (lf 1269787)) (node (lf 1459221259950268482) (lf 9150512907644345892928) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7315742763) (lf 93461307097096) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 7748542341442337062972) (lf 3309861) (lf 3309861))) (node (node (lf 10805813393) (lf 95667712540696) (lf 10805813393) (lf 10805813393)) (node (lf 15906480331) (lf 105015977410568) (lf 15906480331) (lf 15906480331)) (node (lf 8255332435) (lf 801717702841499660) (lf 8255332435) (lf 8255332435)) (lf 3342675))) (node (node (node (lf 1188963496839159814) (lf 1116999919636250640) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 64324987412517) (lf 8855419025868775440412) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951382) (lf 107764957872164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227553852) (lf 1098976173398310932) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1187983) (lf 14631067738) (lf 1187983) (lf 1187983)) (node (lf 68723570860085) (lf 136353804124246) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 107764958167108) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 1098981670956531750) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 1008926176385433690) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027664488512300269574) (lf 1080987069293920352) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792478797) (lf 115454224138248) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162419) (lf 8707809066472044118084) (lf 3162419) (lf 3162419))) (node (node (lf 1315106069256880132) (lf 7084360455804573614104) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12322920488879339913230) (lf 134155384815624) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681396) (lf 76972793561100) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (node (lf 1053944579064422562) (lf 9150503878454858579992) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13758963857) (lf 76972794044428) (lf 13758963857) (lf 13758963857)) (node (lf 8121147447) (lf 7748515293456293724172) (lf 8121147447) (lf 8121147447))) (node (node (lf 42332338626571) (lf 1080971123154092056) (lf 42332338626571) (lf 42332338626571)) (node (lf 1107989974220161174) (lf 123157382692916) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 122608163455014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 134148204068884) (lf 1056879) (lf 1056879))) (node (node (lf 10182728842672787832836) (lf 963877534721294388) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516155) (lf 9150593962542034059310) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1098989372571549770) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 846774593460338738) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 102264245534736) (lf 221199) (lf 221199)) (node (lf 58829979639883) (lf 9150593980134220103758) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 97863514603528) (lf 7449927727) (lf 7449927727)) (lf 3195205))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 1974447) (lf 95667980976156) (lf 1974447) (lf 1974447)) (node (lf 50033618214931) (lf 105015977410580) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147497) (lf 93461307228180) (lf 8121147497) (lf 8121147497))) (node (node (lf 918820095555379332) (lf 981891931620196380) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711688345) (lf 13423345728) (lf 16711688345) (lf 16711688345)) (node (lf 2072733) (lf 105014769811498) (lf 2072733) (lf 2072733)) (node (lf 2056415) (lf 97863514603556) (lf 2056415) (lf 2056415))) (node (node (lf 12282159251) (lf 112163609403468) (lf 12282159251) (lf 12282159251)) (node (lf 1581217) (lf 8855419039062914973748) (lf 1581217) (lf 1581217)) (node (lf 16577781959) (lf 1099008064269221996) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 9002956961756329164850) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627507527822) (lf 8265060158517142978576) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59928551710733) (lf 76972189384712) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657386792662171752) (lf 1062958370958917640) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3391821))) (node (node (node (lf 4764917767) (lf 878297594512916496) (lf 4764917767) (lf 4764917767)) (node (lf 102816619585683) (lf 8855247889082935050268) (lf 102816619585683) (lf 102816619585683)) (node (lf 16376283332) (lf 134153237331988) (lf 16376283332) (lf 16376283332)) (node (lf 16980599019) (lf 129749620146196) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 12885426211) (lf 13892706439) (lf 13892706439)) (node (lf 138001260109995) (lf 16913072252) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821409) (lf 882808887433527356) (lf 17248821409) (lf 17248821409)) (node (lf 8657969217) (lf 115455700910116) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107389979) (lf 1135019269370642508) (lf 6107389979) (lf 6107389979)) (node (lf 11953940561512599404548) (lf 963882483865796684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846266603) (lf 108856348934152) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 945859282820808764) (lf 3227943) (lf 3227943))) (node (node (lf 12953329817) (lf 13423018008) (lf 12953329817) (lf 12953329817)) (node (lf 13758931085) (lf 122608700391432) (lf 13758931085) (lf 13758931085)) (node (lf 16577896691) (lf 909804095509004300) (lf 16577896691) (lf 16577896691)) (lf 3342681))) (node (node (node (lf 5033271307) (lf 10200834072) (lf 5033271307) (lf 5033271307)) (node (lf 64325524299797) (lf 102266258800686) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510272537) (lf 122608834625572) (lf 6510272537) (lf 6510272537)) (node (lf 139105067245757) (lf 103361072824340) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319057) (lf 16644333688) (lf 1319057) (lf 1319057)) (node (lf 68723839311901) (lf 138553095848026) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 1062957271447494724) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 1098986069003108390) (lf 3285391) (lf 3285391))) (node (node (lf 33537050976269) (lf 1080987068958376032) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 8043708269816829296716) (lf 118211393167559) (lf 118211393167559)) (node (lf 110016824881924623630630988) (lf 103358119854088) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3408183) (lf 8707773038774536716358) (lf 3408183) (lf 3408183))) (node (node (lf 56628540203047) (lf 8264952076524132401176) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893165199) (lf 105012755988492) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028083) (lf 846753699786440716) (lf 139104933028083) (lf 139104933028083)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 8265069170114444247064) (lf 1433647) (lf 1433647)) (node (lf 16175079625) (lf 1098955282677751820) (lf 16175079625) (lf 16175079625)) (node (lf 113038991888536552793096246) (lf 891789699013197836) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 42333143965709) (lf 1134990677303123992) (lf 42333143965709) (lf 42333143965709)) (node (lf 16711688375) (lf 102266795671606) (lf 16711688375) (lf 16711688375)) (node (lf 2072795) (lf 122608834625574) (lf 2072795) (lf 2072795)) (node (lf 1007711) (lf 103358119854116) (lf 1007711) (lf 1007711))) (node (node (lf 10182836931263069331460) (lf 918841538581725238) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564859) (lf 7527136372163099492404) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 122609640210514) (lf 6778560549) (lf 6778560549)) (node (lf 3408145) (lf 7453367409167124955186) (lf 3408145) (lf 3408145))) (node (node (lf 1319063) (lf 113259361976336) (lf 1319063) (lf 1319063)) (node (lf 99740291179273090748661770) (lf 8855446079352376918102) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 891816085010481160) (lf 16175194319) (lf 16175194319)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 1974417) (lf 105563585773596) (lf 1974417) (lf 1974417)) (node (lf 12470512451469747699730) (lf 122608700391444) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259515496) (lf 108856349065236) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3154255887) (lf 1116999920441557020) (lf 3154255887) (lf 3154255887)) (node (lf 33539064487979) (lf 119859653066816) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 860290894866645042) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 891816085010481188) (lf 2023615) (lf 2023615))) (node (node (lf 14429905047) (lf 119860190797914) (lf 14429905047) (lf 14429905047)) (node (lf 581699) (lf 9298086854736732602422) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 801717702841434120) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 7305793462074738245692) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 8265123208911926280208) (lf 6509830173) (lf 6509830173)) (node (lf 1495254455082893324) (lf 6375505928) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16175194349) (lf 1098989367538040840) (lf 16175194349) (lf 16175194349)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 918841536031588368) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 963880281889751068) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839151127) (lf 14965588004) (lf 5839151127) (lf 5839151127)) (node (lf 16846119099) (lf 1098971775351734292) (lf 16846119099) (lf 16846119099))) (node (node (lf 9346855575561) (lf 1638435) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150620029082) (lf 131955086458956) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 1099000917242314812) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 1099008059235991588) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698127515) (lf 1080977173353726030) (lf 14698127515) (lf 14698127515)) (node (lf 13758931077) (lf 1135019269706186828) (lf 13758931077) (lf 13758931077)) (node (lf 16040943787) (lf 134148203380744) (lf 16040943787) (lf 16040943787)) (node (lf 3195179) (lf 1098981670956892220) (lf 3195179) (lf 3195179))) (node (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 15906480325) (lf 6980100104) (lf 15906480325) (lf 15906480325)) (node (lf 16577880243) (lf 1098955282677137420) (lf 16577880243) (lf 16577880243)) (lf 3490139))) (node (node (node (lf 9597722763) (lf 878297595049787416) (lf 9597722763) (lf 9597722763)) (node (lf 16443154611) (lf 113261375242286) (lf 16443154611) (lf 16443154611)) (node (lf 189122443132952) (lf 115455096930340) (lf 189122443132952) (lf 189122443132952)) (node (lf 141304224719085) (lf 909834881834975252) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 5570207763) (lf 878301994572759086) (lf 5570207763) (lf 5570207763)) (node (lf 103916399665309) (lf 136355548954736) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990891) (lf 909835982755938374) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 129749620686886) (lf 3350935) (lf 3350935))) (node (node (lf 10478020865789331144716) (lf 1135039060579942512) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 118210990497927) (lf 9150548943038434689100) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091597) (lf 801734195516096520) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359035) (lf 945866979402203210) (lf 3359035) (lf 3359035))) (node (node (lf 10847144907794593103878) (lf 7527136356769936703512) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893214409) (lf 860285394758287372) (lf 13893214409) (lf 13893214409)) (node (lf 139104933028069) (lf 765688909446594572) (lf 139104933028069) (lf 139104933028069)) (lf 3178857))))) (node (node (node (node (node (lf 286725) (lf 3244397) (lf 286725) (lf 286725)) (node (lf 10994736874783047434250) (lf 918844285347528728) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16174932169) (lf 882782499154460684) (lf 16174932169) (lf 16174932169)) (node (lf 16980549813) (lf 7453331359479384997900) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624270987) (lf 918823944382414872) (lf 13624270987) (lf 13624270987)) (node (lf 30239992635415) (lf 100067638165556) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002650) (lf 129755190755364) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249050813) (lf 108858631045140) (lf 17249050813) (lf 17249050813))) (node (node (lf 12013756563) (lf 981891932828155950) (lf 12013756563) (lf 12013756563)) (node (lf 1135012671898730676) (lf 8264952088618760306734) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8929278100447367282850) (lf 1098987168514957382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457287) (lf 9002812842170206535722) (lf 3457287) (lf 3457287))) (node (node (lf 12684894365) (lf 7084234350616960499728) (lf 12684894365) (lf 12684894365)) (node (lf 8486430125394151096454) (lf 8043744299713359953998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1135037413930598604) (lf 1062942977795899400) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3408193) (lf 1062964968028962898) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 11745452175) (lf 8265123213309972791320) (lf 11745452175) (lf 11745452175)) (node (lf 1008919579920498832) (lf 12818104340) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 16577880279) (lf 945832894541742092) (lf 16577880279) (lf 16577880279))) (node (node (lf 112710479093899) (lf 13087506460) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953493657) (lf 105565599039546) (lf 12953493657) (lf 12953493657)) (node (lf 2072801) (lf 14966128678) (lf 2072801) (lf 2072801)) (node (lf 2105595) (lf 882798990016725028) (lf 2105595) (lf 2105595))) (node (node (lf 3691175955) (lf 1116999922186387510) (lf 3691175955) (lf 3691175955)) (node (lf 1441222253865320508) (lf 963880283500363828) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1892455) (lf 1099000918718709842) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 7748524321546269409330) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 138548129792016) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 9150666044325327929434) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 1098981670956531720) (lf 16040911023) (lf 16040911023)) (lf 3293511))) (node (node (node (lf 13154484357) (lf 3539327) (lf 13154484357) (lf 13154484357)) (node (lf 32439284424723) (lf 119857237147676) (lf 32439284424723) (lf 32439284424723)) (node (lf 16309248211) (lf 115455096930324) (lf 16309248211) (lf 16309248211)) (node (lf 8389615731) (lf 134148203511828) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301985295) (lf 12080930868) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550665754) (lf 13691846732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 122607492726834) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 107759119400996) (lf 8658067569) (lf 8658067569))) (node (node (lf 1677893641) (lf 927853686511222860) (lf 1677893641) (lf 1677893641)) (node (lf 1663171) (lf 1008916280579457088) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1062926485121237000) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 9002893916859104002108) (lf 3195173) (lf 3195173))) (node (node (lf 6509830161) (lf 900805697581842456) (lf 6509830161) (lf 6509830161)) (node (lf 13758980237) (lf 12818104328) (lf 13758980237) (lf 13758980237)) (node (lf 7852679251) (lf 1099008059235991560) (lf 7852679251) (lf 7852679251)) (lf 3227987))) (node (node (node (lf 9739988966106397196292) (lf 981891930814890000) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538661834773) (lf 7896134290838605381660) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 105015977410596) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227619436) (lf 945853783786012692) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1224996691971768328) (lf 13825761358) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35738222026781) (lf 138552290541646) (lf 35738222026781) (lf 35738222026781)) (node (lf 942115) (lf 945863686705791044) (lf 942115) (lf 942115)) (node (lf 17248821441) (lf 1098976173398310950) (lf 17248821441) (lf 17248821441))) (node (node (lf 14698373275) (lf 1080981571400237142) (lf 14698373275) (lf 14698373275)) (node (lf 56630151012359) (lf 1008923977697722454) (lf 56630151012359) (lf 56630151012359)) (node (lf 1941613) (lf 107756703219720) (lf 1941613) (lf 1941613)) (node (lf 3440943) (lf 909834883848290372) (lf 3440943) (lf 3440943))) (node (node (lf 1466531) (lf 7084333434206809341976) (lf 1466531) (lf 1466531)) (node (lf 43435743043599) (lf 134148203733000) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867123) (lf 891789696731217932) (lf 68727597867123) (lf 68727597867123)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167055019) (lf 7896125281440327368728) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174932113) (lf 945832893937762316) (lf 16174932113) (lf 16174932113)) (node (lf 8121147507) (lf 9002857861673805905932) (lf 8121147507) (lf 8121147507))) (node (node (lf 7453250302387237781643) (lf 963877532842246168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503480342) (lf 112162266251316) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698569883) (lf 122606955348006) (lf 14698569883) (lf 14698569883)) (node (lf 16980484285) (lf 1098989367538040852) (lf 16980484285) (lf 16980484285))) (node (node (lf 29139004497941) (lf 878304193998700596) (lf 29139004497941) (lf 29139004497941)) (node (lf 1135012671898681500) (lf 8265069182209072152622) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7047258181) (lf 111057654505546) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 8707773023381373927466) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 8264843985735028801552) (lf 270351) (lf 270351)) (node (lf 13490503876) (lf 8855419053356566134862) (lf 13490503876) (lf 13490503876)) (node (lf 7584211047) (lf 891810587452260360) (lf 7584211047) (lf 7584211047)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260750) (lf 9150593950447406153752) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1080987069563076752) (lf 105015306240020) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 16577650871) (lf 1098955282677825548) (lf 16577650871) (lf 16577650871))) (node (node (lf 918813498284261508) (lf 918841536836894748) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711590041) (lf 123157785346106) (lf 16711590041) (lf 16711590041)) (node (lf 16980385949) (lf 882810541734133802) (lf 16980385949) (lf 16980385949)) (node (lf 2105535) (lf 891810587452260388) (lf 2105535) (lf 2105535))) (node (node (lf 10268893319) (lf 981891933633462330) (lf 10268893319) (lf 10268893319)) (node (lf 1581245) (lf 8855355988668131672116) (lf 1581245) (lf 1581245)) (node (lf 7986798663) (lf 134153237332072) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 909824988243640370) (lf 3391773) (lf 3391773))) (node (node (lf 1564823) (lf 963880281084444688) (lf 1564823) (lf 1564823)) (node (lf 1679437) (lf 14965792806) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 1098986069003108360) (lf 62129856946281) (lf 62129856946281)) (lf 3260747))) (node (node (node (lf 2617319431) (lf 734172510832263184) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319405306755432466) (lf 138548935098396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007251) (lf 14966128660) (lf 2007251) (lf 2007251)) (node (lf 8255332411) (lf 107756703236116) (lf 8255332411) (lf 8255332411))) (node (node (lf 11745222795) (lf 12214362166) (lf 11745222795) (lf 11745222795)) (node (lf 103916399583387) (lf 15034024032) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088922144) (lf 1098976173398679602) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034785) (lf 1098987168514752548) (lf 8658034785) (lf 8658034785))) (node (node (lf 3959660571) (lf 1008918479804039244) (lf 3959660571) (lf 3959660571)) (node (lf 1459208065340948484) (lf 9150566950839874437184) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 8255266891) (lf 97859890479112) (lf 8255266891) (lf 8255266891)) (node (lf 3326245) (lf 909830485801779260) (lf 3326245) (lf 3326245))) (node (node (lf 12953329821) (lf 98966247473176) (lf 12953329821) (lf 12953329821)) (node (lf 130305886871693) (lf 122608163454984) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255332403) (lf 846753699786293260) (lf 8255332403) (lf 8255332403)) (lf 3178841))) (node (node (node (lf 1188963496839159812) (lf 1134996725959720976) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 64324987412501) (lf 9150593952646429409308) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553853078) (lf 107758515421220) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050675347516) (lf 882808885621522452) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805715085) (lf 15033720928) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 107759119622212) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 909834881834975270) (lf 3195139) (lf 3195139))) (node (node (lf 33537051025429) (lf 1080983770423492698) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736546106338197510) (lf 1117015866312949856) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930661) (lf 6979616776) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227955) (lf 1062957271447568452) (lf 3227955) (lf 3227955))) (node (node (lf 10773348927598900822020) (lf 900818891721572376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893198023) (lf 105012755857420) (lf 13893198023) (lf 13893198023)) (node (lf 13724918087124272316468) (lf 1062926485121433612) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 1053937981793255562) (lf 9298077831044803428376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16175079629) (lf 122604942589964) (lf 16175079629) (lf 16175079629)) (node (lf 7986896951) (lf 882782499758440460) (lf 7986896951) (lf 7986896951))) (node (node (lf 42333143932939) (lf 1116982327987077144) (lf 42333143932939) (lf 42333143932939)) (node (lf 1499317) (lf 131953475846196) (lf 1499317) (lf 1499317)) (node (lf 1843419) (lf 107756703440934) (lf 1843419) (lf 1843419)) (node (lf 1056863) (lf 1099008059235991572) (lf 1056863) (lf 1056863))) (node (node (lf 10182836931263069331474) (lf 1008913530995081268) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516151) (lf 6863008549512073887796) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1098989367538212938) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 8707709977384637136946) (lf 3293453) (lf 3293453))) (node (node (lf 778255) (lf 105562780467216) (lf 778255) (lf 778255)) (node (lf 50033081278475) (lf 9150666037728258162766) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449731119) (lf 1062947375842476040) (lf 7449731119) (lf 7449731119)) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 16174669969) (lf 98966515908636) (lf 16174669969) (lf 16174669969)) (node (lf 63228026183699) (lf 122608163454996) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926621122665) (lf 97859890610196) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 2039961) (lf 112163071557696) (lf 2039961) (lf 2039961)) (node (lf 16980222109) (lf 93465468461098) (lf 16980222109) (lf 16980222109)) (node (lf 2056383) (lf 1062947375842476068) (lf 2056383) (lf 2056383))) (node (node (lf 14429642899) (lf 113263121031246) (lf 14429642899) (lf 14429642899)) (node (lf 2105537) (lf 8855446060660679245876) (lf 2105537) (lf 2105537)) (node (lf 135255904018630) (lf 1099008059235991647) (lf 135255904018630) (lf 135255904018630)) (node (lf 3522845) (lf 1062947375842918450) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 7896134284241535614992) (lf 2214830105) (lf 2214830105)) (node (lf 59928551661581) (lf 122604941836296) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657395039200723052) (lf 1098987168514752520) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539277))) (node (node (node (lf 4765048839) (lf 878301992559493136) (lf 4765048839) (lf 4765048839)) (node (lf 133603213631667) (lf 900825489059872796) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 134148203995156) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 134148203528212) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892968591) (lf 12886237248) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109979) (lf 117661435084876) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 1004410481660166204) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 1098993765584617508) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537361555) (lf 963883583041880142) (lf 10537361555) (lf 10537361555)) (node (lf 13758963909) (lf 981896882375311436) (lf 13758963909) (lf 13758963909)) (node (lf 15906726091) (lf 111055640625160) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 8707809062073997606972) (lf 3309863) (lf 3309863))) (node (node (lf 15100813465) (lf 112160387203096) (lf 15100813465) (lf 15100813465)) (node (lf 1941709) (lf 108858027065352) (lf 1941709) (lf 1941709)) (node (lf 16846332147) (lf 945832893064839180) (lf 16846332147) (lf 16846332147)) (lf 3359067))) (node (node (node (lf 2885804043) (lf 10939990040) (lf 2885804043) (lf 2885804043)) (node (lf 64324987297813) (lf 105564793733166) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120885273) (lf 111063492804644) (lf 8120885273) (lf 8120885273)) (node (lf 16980599021) (lf 1062952873400696852) (lf 16980599021) (lf 16980599021))) (node (node (lf 1204243) (lf 16643981379) (lf 1204243) (lf 1204243)) (node (lf 68723570810909) (lf 131956428636256) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 1062972120760156228) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 1062958370958917670) (lf 3293443) (lf 3293443))) (node (node (lf 10477894764999764770828) (lf 1117015865977405536) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127007486189767) (lf 8265069198701746569292) (lf 127007486189767) (lf 127007486189767)) (node (lf 13429788193594314408036) (lf 6979633160) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424567) (lf 945864780378947654) (lf 3424567) (lf 3424567))) (node (node (lf 56628003266567) (lf 8855247886883911794712) (lf 56628003266567) (lf 56628003266567)) (node (lf 16040714383) (lf 76972189581324) (lf 16040714383) (lf 16040714383)) (node (lf 16712114419) (lf 882782497342275596) (lf 16712114419) (lf 16712114419)) (lf 3260771)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 9150512885654113337368) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101141137) (lf 1099000914021089292) (lf 15101141137) (lf 15101141137)) (node (lf 16712130803) (lf 8707754992490189996044) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887580933094851559428) (lf 1135014318682636312) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499289) (lf 105565330604086) (lf 1499289) (lf 1499289)) (node (lf 1794205) (lf 122609103093798) (lf 1794205) (lf 1794205)) (node (lf 1007679) (lf 129749620146212) (lf 1007679) (lf 1007679))) (node (node (lf 1237015) (lf 963877534855512118) (lf 1237015) (lf 1237015)) (node (lf 1564855) (lf 8265006135112823734324) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 1062964968028889170) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 7748515314347014651954) (lf 3457297) (lf 3457297))) (node (node (lf 1319055) (lf 119856431841296) (lf 1319055) (lf 1319055)) (node (lf 99740291233316286277107722) (lf 9298167937122211463254) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 909830483788398600) (lf 16175194287) (lf 16175194287)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 131954281660560) (lf 13423050780) (lf 131954281660560) (lf 131954281660560)) (node (lf 12470512453668770955282) (lf 108858027065364) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130805) (lf 111055640756244) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301739535) (lf 1135014318951071772) (lf 5301739535) (lf 5301739535)) (node (lf 33539064487963) (lf 123158187999296) (lf 33539064487963) (lf 33539064487963)) (node (lf 778331) (lf 882803388063408178) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 103361072824356) (lf 1958111) (lf 1958111))) (node (node (lf 7896026202252887867526) (lf 123158725681248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 614467) (lf 9150449853951027707962) (lf 614467) (lf 614467)) (node (lf 1621357445551800420) (lf 846753699786227720) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473695) (lf 7453367414664683094076) (lf 3473695) (lf 3473695))) (node (node (lf 2214797329) (lf 8855419019271705673744) (lf 2214797329) (lf 2214797329)) (node (lf 1495254455082844172) (lf 14965440520) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1974511) (lf 115455700910088) (lf 1974511) (lf 1974511)) (lf 3490127))) (node (node (node (lf 108861718642823) (lf 927831143100301328) (lf 108861718642823) (lf 108861718642823)) (node (lf 8929061900174174208146) (lf 981894680399265820) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5839052823) (lf 105014769303588) (lf 5839052823) (lf 5839052823)) (node (lf 9298289549712696230074) (lf 846774590507466772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143082815497) (lf 1638563) (lf 18143082815497) (lf 18143082815497)) (node (lf 9224227824150619963546) (lf 136353133035596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 891820484734795844) (lf 942183) (lf 942183)) (node (lf 17249050817) (lf 882798990016725030) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627475) (lf 1117005970372755534) (lf 12550627475) (lf 12550627475)) (node (lf 15369543813) (lf 963883583377424462) (lf 15369543813) (lf 15369543813)) (node (lf 16846250187) (lf 2550431752) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 9003074060844199149628) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 131951596797976) (lf 319523) (lf 319523)) (node (lf 13758931085) (lf 14966128648) (lf 13758931085) (lf 13758931085)) (node (lf 16846315731) (lf 76968364376076) (lf 16846315731) (lf 16846315731)) (lf 3539291))) (node (node (node (lf 10403029131) (lf 878300893584719896) (lf 10403029131) (lf 10403029131)) (node (lf 134702859460787) (lf 123156980039726) (lf 134702859460787) (lf 134702859460787)) (node (lf 189124053745688) (lf 122609640030244) (lf 189124053745688) (lf 189124053745688)) (node (lf 17249050869) (lf 945863679390810132) (lf 17249050869) (lf 17249050869))) (node (node (lf 5570256915) (lf 109964250431534) (lf 5570256915) (lf 5570256915)) (node (lf 139100906021045) (lf 138554572243056) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925315) (lf 945864779774967878) (lf 1925315) (lf 1925315)) (node (lf 3482023) (lf 134148204068902) (lf 3482023) (lf 3482023))) (node (node (lf 10478020867438799912972) (lf 1135043458626453624) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127007083520135) (lf 8265123241897275113548) (lf 127007083520135) (lf 127007083520135)) (node (lf 9298240007368016167116) (lf 882798990016725000) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391803) (lf 8707809069770579001418) (lf 3391803) (lf 3391803))) (node (node (lf 10847144912192639614982) (lf 7600923333064909127704) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101190349) (lf 1004400582834143244) (lf 15101190349) (lf 15101190349)) (node (lf 16980582645) (lf 6936777489418304241676) (lf 16980582645) (lf 16980582645)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p26520 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x209430e45d3902e174a274c7f709d11fce3fa84e88fe31fcc27447438fe213a23a0c7fb09d11cfe3fc84e883331d040cc473d8e7e066239cc74303311c1e39e81988e071ce40cc40598e060162382c70500b11bee3838058801f1bec00746f78dee003a379c6f3001d1bbe377800e8dd71bac0074fcf83ba144c7e742c7862a0b1a243c4bf090d0fa626183e887db130c1f6439b867e0e6a1cfc33f073d0e6619f8398887f0d0421f5057863a415a813c4c9204d412618e9048a0cb071c80b50638dae3fb280fc551203d3ffe1a38ffea0030d1c80050058bc640127f8c3471fe13efe19d8fbe9fab145c7ea4feb862a3faa7fbc3471fed3f7e19e8fde9f5f0d0c7d74007863a001a117c321045d0fee26583fa84270794109421783ca085a10ac1e504290d861a18360875b0d1c1d643a7868e0e9a1d2c34707490a5618f829485c30c7417042db863a0b6a16cc31d05b108660f2821884b3079c12c425d83ce0972225c34908950e261a2838888e31324238446f899211ba236c4c908d909860f3826084b7079c12d425f83ce097a10dc1e504350e2e1a2838a870f0d141c34383868a0e0a1c2c34507090ea61a383a887570d1c1d54469899211a2235c4c908d512562638494a077079481d4fb989923ee27f1c1e71fc51cee39d8198a0c301041a9505f81fa414282ec4f70c151dde4148776a0b717bc1a9879b103d416607d90508ca71ca440f40d383ce195c3298260819f034c067802c86a70cec1a940c982ca03240da47378f221cda82bc65705b5415610782daa0a7166c2cc8506904f20a44134e2587620edc71250518676010408c875f06a5413e1a4834308a9412e8258a4ca09b0e3c1f7838aa0972b0c1738ab085bb0c7416e47638f061d8a126c1e30499412632b82dc9fcf1b6c7f350478a560144822c541208701ac820c8010e1f1f84387503f817a089216fc31d05bd40f618e865705bd40ee2b1808d043140e625784b7085d40de36285e90cd540d62878540840b07840398204a067169c2d1850688ff116423f502d83c201cc1044a09a05a27844ec8473141140c61c783f3071540be4ea8acb08ee2b4a816d02b15da11e45b3502b88ee11d45b750298a1e0d4a813c13308d9409601e8354a047066c0d2814aa0430c742eb85d905b5407e0f0807b04110d5628a83548f371f843cd501d81fa00fc13b8fbb20373ecc08c47298fc21ca23b2c51f0d16182a3afc79d0e571e0c395475589ea13dc32f471f89da13bc32f4617838e1b4c25e8593063202f415d87e30fd220f440887390eca20ec38f880f2032089407180e50b6e16e4100852d009e01cc018854d0a1608243b0875f0fc2208c37b87f50eaa003c27481ff024e185c0cc86a5029a191416f50198b260c6405e822286531b2c1945017897a1b4c26750158a2600d47e850138a2e15340f080731faa081c3ad8744a0231db4392500f816a1b64361500d868a132c264838aa017051c08c500980f6081a3a9c5c901f617c43a9824e8edb20ac3b6500795b615cc57d50058216112a146c3170519400e38587949fdb0c4c7f64351806e0d42800c083074d3ffe0ae8159074d3ff641e87649ff712f426781771ff31f94397c8330e5d3eae7d587b8816b19543298506816302c400980b49fef020c1d44ff5832a038a7f9c15109113fc604183aa9fdf12f40e48fed099e1e343f5c7ed0fd53fb60e4832c9fd719440aa82c69fd30c7432d8fe78b321b0a7f2c4c7063a19743614fe38bc6042c12e480589d220142bd4fe184de03ec08d41ef8a2207ba7efc53100ae0dc27eec1ed1fb701a471ac7470e1720b438547ff81e602ba378c7950de21ffc71a4fd9900e1d227ebc6ed0f250d3619d834c900b201441587f09fab077401d81f09fa7152c2bc4fd183ba3f3e13981f09f9b0cec1aa4fcb8a9a15e27e4c3510af63f1e3cb88079046201a7e2c2731f8719942f846f98f361be47e0c74d03d91eae3d5882b0f253efe28c804106a93ef607e811a9f77146c13b81f09f7318bc09e846c9f6f0d042e380fd087d1c76072883110661c727dac11b1f671d2c393c80b0e4d3ec60cc87d910661cea7d7c04506c13e761a38563011a0ea271ac4df0a81001e32d82da8007036c0018f9d000e00d41ea8033005e02d472285c10f9312d42c247538eda20ac40c47518f921d42001c0bd01b63e743a9800707aa00d4019802f015e020471a80031c651d761a1838d07de0d8427683a88eb3132c2d483fa8ea700d40198e42800f00dc01a80331c75000e00387530de21d7400146fd8dfa1d627d6c7570f4f1f843d34fab907a20323cfc82b0f551bb6376879e800f001c000852d03f93ea63cf87c990561ff23adc82b0eb5000e00380030a9a081a37ac6f50f913e9e295836e9f4b15047d1c6f10ffd3e862a084df0bd51e8637887a09f3f18e42a04f9d806a00c40198dc89f3720b43a947b18df21ec27ccc82b0ea11dbe3b78f9790461d7a7cac52d0a813e4e3f48b8390221c7a2c4c137027600b22c2c58909da161209cc139026a00b2380c12f025a00b2195c31306551bfe2c986d3097e02f40e384cf0fc61fa438086ff0fae1c7c407848901c60ed42db4a15942a2e0c23a8b7c9f230edc79f41ed83ba07b21a7c33b069d3e3e7c78f91006200d46e44f919f1e352c01d8d389f1f00cc01c803f1a75) (q (ReplayFast.packedGroup 6 0x309a8bac7150e91456e84e81ee978f3294613915b007e07bc3a687290232051c5e351738102084a7d9c1191f6607ba8b8c52b00a20dc28b7c03f023245b67d981f0a2d714740219169a13a07c28b3c043226945962e881010879457618e831f0636096c12c85d901ee309c6558277007e146c0f8874d0e961ca440e811922ba458e0a091618c660ae28afc1f10bde20743a5515d863a0c7c12d85c50bb217bc655515b863a0c7c07b80fb04b232428acc5930b6d455e18a864b0fe945563b98784a2a71b54849c1c52125205e3c788168df3010c37c834ca18317848605151807e07a28a7c09d037205ea862c0c72189453637a84e8a29704cc0a550f3a1e6199a8a4c7eb0f06133c0c68488a28f01ac8a2ce3503e1450e027803700d6400c1a75141a0f20cb289fc14f0c960b1a89ec62d052944ee0e390d6a2730f6c2c251378e9e1d0289ac51d06a544ce8148670a26316442db512fa00e2bda896c1230c2a0a3a895d02b16cd44a62c887f4a24f04f42384a338c9240fa0abc1570315042623c8a14820b042408281b4944b28cc2398a24a24b15cc580512393c615cc4ef5121888211a288fc15b05fa062a88ec1c106530bcc19450a58d961924852511b863a056c0da511982b60b7a878c12b21e1439e8738fcca22f156410b5075839241d288ac1c520321b547fe91138f0a0cb286ac1b90d8e027486a480d8fea20327f9c1b90e421cd47f9510f813a443a888c0bf221f06e48578f939f26038a886c38907f5442e095861b03321dec1465109a19e038a883c44108d9441602781fea207158410c5101821e06dc0bc50ff837a42ba336c6490cd943f63de87e8a1f7204c2db50f98efa3faa87bc13d08dd43d6099846ea07f1b2481f50f3a052133a878c61b051943be3f184ce8f831ce43e04fdd82663f72876cfa30fe143ae0a982c6a1d31c643ce50e78a8243967d18794a1870c7486150e385be031c10090bea1c31e0c0a886490332117424350df899e3e4c85850dd8fb21f9286dc32b02f6436639a878ca1af02fc071509da13a0d4a86ac573216d434e3288824a1a3055c0ac802ca0db41b42db50cf97061cf2866c7d90f75203640685b6a197072c811818a8dff055432886fe90131c6440450c98c4e1b0a863c393218b165c1f550c38cb20b74860c5dd0d8542fe2cb8222a17b150485dcfa30e8d42e632d82dea16f02f42c98722a16b053c173817aa1670bd419450b1817a038a857c6c9099d42b617a900aa15702f40718b830fd24192854c5590429429e36590a5865619b4851c80b0f0d42863df87f8a0fb164c36a907ca13f0654849509d8e9e1e7284dc6510726122284cc0c707d9402e0dd900aa12f197424a50738b2241ca84ac0bd21270cac83c80e2a0fb41f4848d06f0b6d42162b986c702a219241c9866d210a1222847c72f0e75423639b8838a0cf05ec83380e2a117067c0d6814aa07f40fc26750898b220faa843c649091142163c18836a107145c840cfd51fb215ea2ddcffd044516d62dd86950b6941fe0de84cea0fb06ec83dc6d5065541e6390878ca0ef072480550758dae0caa805c6d7201541ce05f83eaa0e3203c2dc4ff982f63fe4267506f8f1e2052836c4cf20d71fac40950698b2e0892833cb830e65416e37a8798a0ab02fc381504d87b202c281fc66d2053202c3f25025a0ca3e4c072501d865e0c3a805c32b0f1a40263f584ce9ff71d8c3a04ff58dee1cfa7f9cff502f53fbe0cc87f88e47038c2db872310293f9e28c905a9fc3072c0a54fdd86ea11ba7e8c64910493f2605f80e49f8b04f43178fb908860a54085825e9f77042c2f1825e8c2f0c7430b4fa7868e41327d0c33b1f91211e2868fa08ea7078c3a94845837a3fea421c0351fb92106019900a907f146c7e2483d86263fba064c4c7019120ee190905490670edc8124831806e40a232ac6551fcd20b618c903e86530c4c194482b83ba40721aac33b06a90d4619d8350905315448044825897e3fca411c33d1f4d204601f8fba8fdb146c7e841ef83ba07ba3f0c0411fc11f7631086428ebb0f043ae41e983ba07a2196c3130659088e18c822284130784104420b83c2082a103c1e1040d0e8619f83a0899f12f4267436b867a0daa1b8c33d06e10a3e18b828e83ff077c0ff41fb83be07ea0fec1df03f907e60ef81f8844b0c64112439d867e0e720f5c1dd03d507c60ee81f0849f078c127432786260c9a192c31306491e46020834e887b0d0421e436d867a0db21b7c33d06dd0dce19e837288730d0421c443b868210ea242c4bf0909122625f848887d7130c1f547398f221ce23c7c7910f1d1c8e3c8872283331fb40cc47358fda1cd23dfc7ed0f7d1e0e3f687dc8e431fb4390400f8f06003a3a7c7830e9d1c663c187188e231e0c38846f78fc21bda38bc7e10e2d1f2e3f087ca8df7204437d480f9022203a3dec8110f791da640887688ba720a42e9470590521c123b8c8290ee1202e41988308fb320cc3ec47b590661ed23bfc8330efd1fd641e87f48e0720f438147d7907a1f5a3dcc83d0f711df641e877c8ee720f43b9461d9016187240ec80b10391f4e40587d28f5b208c3d6471590461c523e8c82d0fa11d0e41587428dd720ac37547c390561f0a352c8430d49205e42386a48ff720fc35247f9908a1a923fbc8410d491fd641d86a48c3b) (ReplayFast.packedGroup 6 0x7d608081f484370c7418d81890d1a0c220fac5d1087d01c65e381df063a0c840fa81f30e821bac2a3807104352c0e005824e942b0ba4545405387c6318c6368bf500a628546108c6704ce03ec636833b178e0c7418f8321063645cc62f82bd16062c5c0fa91c719022f0441890510f2a05047d182b90c66150250acc2104c6319c6318283142a05ac02080fb02361c94393876d0f3245cc62f82bd049e136c1a94b198da20cb250acc6722e6317c15e831d063628ec55386070fc30bd4559405387c6318c6368c2100a62fd43f0881f163232242e4826f14292c6618e831b16311f8618e831b0e521f846448b198d1a0c1a3f0c31d06361f840b5830480a72fd418e831b04c60a046108c8901f601042e48a15103e1ca408d816b00a60c2a50ac519063a0c6c2f88661184d01de1f7808309160e9a029cc890b92146402080fb04c60b8c19d8bf5175a2f1c18886610be245cc40c881f1042317c3b68729049a093c08d811902460b040db80530e061cb40bd405383be01dc029800e8d6f1bf43ce43e3863a0c7c65c8ced18da2fd435b826307c632242ec827f184209848e98015004632ac6108c6722e6317c643854d142a0ebc3ff4a1580820c7418d8fcd0f3a1e5c3958807023615ec17a8ca087c732e46368ced17ea1adc50a8c21063a0c7c130802301ee00548c28c7b04c62c6459183e3190e3f0c13d8c66964732e46768bf50d6e098c6368a1518420c7418f8261002a03dc0118041164631de3cc835296470104393811b02d602ca58cc041103e1ca43cd811b1f7e05ac1d780b2942b461463d85c704c60cec27e8d3518be28546438b2307c62c642f888190f8610fc2408ff118ee154481a4b198cc22c6281acbc703be1d0c2968c80942b2854591d1d11841285661084fd230a31ec2e38263142a207c2f88661164528562e38a1496470c7418d8665184e319a35bd185063a0c7c12c825b002a03dc01185d922fa1ada50ac79b142a0ebc7df4a158f961e6c21f8fbf09020ec47f88c768d6f322463d8c6d184201042e28c6704ea1adc50a8c8716330f8c81a46b78d6e1abc33086910be20f8c40f80b30e5205ac7de4a1580820c7418d82750cca3f0c58c8b23103e0b9c50a51b59f3207f2676d1b50a1a146467651b5997247946444cb9848232e428e851b23c246da65cd1df197246146258d1923ee010c8da51f7a3ca34ba8fac015004602ba8f9c01b015d47c61d780b0a3df005401180aca3db3f347e38578a3d7062405851d381ee474a8f4c68f0b0d479e260843ca36b09dc8da51e5863a0c7c2ec827d04b5477e65c8ceca36b07c42e380fd23131d143a6874b0f861ca440e843d0232458623b85eea2b709dc8db4fc38b8e3f0a81ac4ef09fa161a69ac31d064246d2691c5730e453456027806a9973477c65c804306762f1c296831f06362eec02788310f3a1e54388874f1f4601ac0f790350282098c8b04cb9a3be010c8ad91df00862f1c2969185063a0c7c190826304ee096412d80f70046171427e85d90436306c65c8d2303da0cec5e381df0e8a1d343e187430f3610fc2a685511f9a120469a8d15075e46228efc24123be098c8db82771871477e8c28ce7068230145e3852d03be0c7418f832123be096412d80f7004630e42e284fd007e086c0f78caf0e8a1f0c3a1843f0a9a15442408cf319c20f3c8c451dfa3be07aa8f1c52d0a7d477e60291df195633ca8efc74b103a477c8f0c27d19f1477e8c28ce70b8e09ec41f8cd29fb33f642bc51dd86420c6c11f51db80d2410429f51d980ea0e72686c517006a07b265ac54d0a9632d48d58d0ca3af14ac29f51d589fa086a8e9c0fd063a0c7c8c282610bb2348a8e8c0fb01fa318c8c28c7aa39f01cc03a8caf235633828e6c03706a6400c03451cb8dda1e4c1a951c9812e1baa8e3d1c70a22143c63651c799da147464051c58eee1c1a8e1c4eb09ea160a8e0cfa30a7946fe2ab8ff6a37b014403551bb89fa182a8dcc56d0e8546de18e831f19f245ec66051b58102086a8d9c073014546c67d1853ea35f010c84e81eca1db14ac028803521d946b63a781eca3570c7419091a98ac6023410d50ed83da1d143a687470dda1c3c7d1837100d611dc2a04a0fa1da1502084ca1316f6042450751a780220d8250ac7290235284e22b8a1508e611dc50951a589ea0ea2889c7732225468e07d826f231e194c420518f8a1a09bc8c751a18dea1e9285ec511217a07ba8cfc03503dd06860d781a1029546762868639208d466e26180c7033146663d086eea32f01ac8cac70b0e8e07b28c9c14700d53ece07d826b1f6546461f280db0b5a10a28c7c5c9230d463628d8d2ea3171bdc3a651898aae3fc2655c32106361704079823e994b1d3c0f84c9980ea1d3438b80a499230fbc7ce4c5b8a560daa613c18906152f1e62d8ca50a222f1c1318c27007e07c43a6879b1932114c6558c9118b632942888bc704c6309c01f81f10e9620748c3c6390bdd46060b5918099430bbc5534c9986a63262648c5c9194232428c2c31d063e460e08585e304c14606330830a99430c7418f85c50b8e09840858ca08aef201c2bb43e187c20d828bfc6610afd45ce18e832122e542a618e832121512f1e5e38c5aa2fb0c7418d8189060945ee2ec825aa2f301cc0525177857a45762a6902c978f45746488bc704d6))) (q (q (ReplayFast.packedGroup 6 0x46c27a85c700b204a406187c31032463c6b741298236146c02c826f03c6171c408882b0e8a1d2c3e1881d22c210f204bc5c10b09016604b80590a3609dc2e387cd104210f42f784771055025e01780590a3609dc652405980b2025c09084f50a8e171c0178015068235c46b58d630ab201d46b080c30f9a1f2c3958763001e47e46b281290e7e13f42a3827b04be0aec37b820a825314346b740c386b600440b6843c812f07740f08d710ab2358202cc12109fa13d41ae835b005e005400884310a2634d402c809703ba35ac6b08d631aca0ed416482611f7205b44a440978a26151c2e383410186025c3a140c380b200bc2898d3509fa00543a288111ac2358c6b282c90185025e02c802f0a2634d409084f50b8e0d741ad801106821e7c3e1843f087a115c1c48129012e1bac1b48d691b62144c408874d0e921c5c90a409780ea35ac6c88d9f1b0609dc7da82c9012e2d02094c4bf0f3e0c547f5865102aa1e043c181290dd601d4244412982520da46b48db104ee3ed462a8173018a066202cc02f0a2634d42a385c7068207840fb80590e8507de03981e1005e144c69a84fd0a8e171c1ad801500221d1440881f71ac5016603981e10eb640b402c8206824313f42a385c706b600bc00a80110aae158c35281211a9635c46b080fd0a2607840398d3503ef17146b2902d0576030e13d825e80b30d043e186eb087e10f409480c303ee0da47f5877f00b10486352824100220054017835b0242158c2ab85470b8e0d040ee851b0c3207c407e80ff0e8a1d2c5de8bb91ab635343ad8743103a20fc809902d0be217bc2ca864b0d8a18443fd877f058d1a963828619020203f46a746198a36004400a802f06b604842e385570ac607c43a5881d0bde17c436281dd0a8e0d043a287430f8613d421f843d097e115c32483890e0e186422c8d808c3318640ee807320261bac18c85950252030c0fb83690df61a92383cd871b6a01cc1b486ea8e0b0044017835b0ac6155c27a85470b8e0d046a58d711ac203f428981e100e61714103816d087a1f3437a800f09d21bde0fb8d5e82db115c22c816c8b8b13d42a383410ec23e5c3e586f70fe610f422b836902d9048609081f583ea09b41378d4a83eb353c13b8d628243098c2b1855709fa13d42e3834104be0aec0908d4b1ae2358407e81e100e645743b087cb0dee357c21e805708ae05b61c48d688243158c2ab82770a36356c6a6915d0eb6050a08dc02f1ae6046c6e385170242050e3a281ec824300bc6ae80fd1ae6046c6e3851723be369c0908dbd06ba0054009875b0f86050c131826b1b3205b41d58481087e1714907416d89fa158c12f8d89057645720a1c7c30eb600bc6ae80fd1ae6046c6e3851723be369c0908dbd03ba2f9c5f5835d06b6004c1a08fb5185e05cc0b6814303ea0eac2b18d8900e6457480986eb0186066439c87810fbe485c869843e83eb120424b81f50876366423a827b1651046e0908dbd1ae607746ae80fd17ce2fac1ae835f005e005400983410aae0eac24087050eb61f0c21f81f50876139426d85c51b32477c6d391fd1b1201cc81682070dd60aec061812904be371413191e10e9a1ca408d817302da06643c092168e0b35cc017874523c23712090cd5d1ae60d741af802f2422371c9098dc501fa14448ef8da700ea07745f38beb068247f48f08d890e8a1d342a8875b0dd61ca4816882902360464061817302da04840cc87070f02485c3a1920b0a561c1290bc5cd0ba20b1a909d2111b8e01d46b981dd1aba03f41ae835f005e00541a0826304d609c46cc8da723fa36242a88dc50a2247843a2875b205a0aec12f85c5241635ea908cd7306ba0d6c01785172422484c3a287490f3e48564039168a427145c0f652118a2e3f0638b8fc0a41f097c15d82c922ba3622906c4fd0431482e2a8875b0dd61d0c0fb8828a4130b2481d4fb59f6a3f52903cfbd087e1f0c3925205870a35a27fdc51304c609bc6b1825f05760b246b081e11ff5480e1c38d68a4030e246aa51ff865e0c1a8fec68f23ed47ee31c847aa3f309d40ba8fbca3ef15642c351e58ab2160a8f0c51103d9477e138817523a73ed40f851d18bd646462b9853aa303158c1d5517da17607b28b4c54b076a31548b491910af145a603a83b50145449e296804f03f9315603a854b18a940d613d825f05760b248ae8d4c9ff715347fd915c9fe30aec164915d1ac13f0e295805106dd3e6e2a5839c9a6b09d47e18175103e1ca47de4ced8cae1a4265ec52d220932e6295854098c7318c1b54cab80de027408a4c7b9046318e8d0843a98ab0ed41ce4c358f9a1cac08c4c2fa0363f5260dc62f224d2ff627684eb07de0e1c00d83a897df00ec01a8d4084373e6c3a3405380a60f8c62a821b17de45ac132826b18692fbe28e8043185e32f4138916896471b5c2674b17808607c210dc05318aa147402183e304362ff45f780fb04d62c5c60d916d18c52c5e2e4826b01f62c8a10dc05318aa0f8c10d916b162e30bc13b8ccc84370a0410d4c6385020c7418f831b023604640b5814118c5315602983e318a9318e18485ff057131566608c3904d645446608c3901f609ac01f874d0e5204640a38bd0964700fc28d8b2303e1309e0dd90da97eb03cc0584b23863a0c6c3a6874b0e52207408d91810be12c5e136826b18a9) (ReplayFast.packedGroup 6 0xf41d98fcd0f261e7c1cf854b18a618dc62c868914270f5c25c463787660f2461589cb175612ec5df850d009e00c403a8fcd0f261e547cc879f1f4607fc0fe839f0736150429f8615018e164c2a7863721420fb24e5c52d18551f062968c9e886b1f041f54365886a0d94375489d8a5a326a44dcfa51035208626484c709962e6c5b48b8b06ae0e4c5be47918ab216021e4c3c9189e051c5ef46b5898e132c35a47818dda1f0c21e843b09be0e4c1b5436f80ae14c41b746538b8e194c7de46f38dea1bca393c3b31f991bee197830a8d6b0f1c8004433898e132c1d6c08d0ac60eb2210c5d904bd0d9e1e2836687931f2c35a86fb0992132c210834308a611341ef83dd07920d5c6278d331666347460b8d2d1a2210cc1a0843508b200e403a854b0a26340c1c18385194e149c02481df1fe9108635a83af0df61ab435d8cf10e4e34cc59986430a3210842398899069a1e6440e84330bde115426484c7200a331c1378c4e8867132426384330b9234748028cc6884333c43938d330a321aec35686430842198426284c9098e224c5178263189e1154828900510411c9e67886b5075e113c6278d1d0f221e4c35a872707863442393cca703be03f4678804106761c9c60b80750dd6013c5ef472787b21ad621086610df6131426384b902d61ad45fc8453089e33c46278d1d00821e4407e875e8d6b131c26284210cc212e40b586b506ce34443c08453089e33c46278d1d008203f408a87270f3244d464247818df61ab426286bb0996287a35acd2d0f0233c4229844d189e34cc68e882b1909108637d84c509962ffc696889b0d6a1e04678844d1a3a1164681838d084a108421346b591362ffc37d86b50d5a131450b889d0d2217fc509489d9136285c37d868d17f11e063c083b11a21226e62783af17fe34b437d8bb3098a12ec26384cb096212cc515889b113a288451889cb02a206f45128453089e33c468e804106aa03f422c845d0f26300c381873d0fc61ef4608c3ed0d2a133a601c0c1018a1baa512c4b10d5a1aec32184c5146213245124bff898e132c1eb83671a222ffc5158a210726285a5ffc3d706ce344434486fb0d5a131435d84cb17fe287e3218b33072628742398a1e966713142638a270df61ab435d864316652ffe37d8bf98d5a131435d864314252f9e1648306822745b40894bb98992131c2744b4185920c12599c47314512c5e08c86538ca617c2517ca3113ea17a45174949818e42fa410c0fb198d1c1e0de8707099d1d7e3af8114903f11f43f9c7d10f2910862108d110b8234b41da80f3182d108626384cb074a0e9c3c084ed002633c421083608df71bec3e5c1b10346052a3c0c4c7099640041b38c17076e34b23b2c6d50b22071437bc6f706591d8636990650e0f41ac2dc47058daa0c9a37dc4c913b11bde838878a8d4b072436b864905e60ca430cd0a30cd517168ca806e8b2b18cc26284c908f244aa198cc170a1e2fcc02083530f2a3e8c2ca8c1f0c720cc22cacbf3182e165431980410a1e0d4c3ca8fa3066116565f980410a1e0d4c3ca8fa306622fcc020850f06a61e743a7872b0b2a098c58b8bf88b2b2fcc2ca86190b8a300c3b285d917fe09ac5fc4619898a132408c84790c2311dc59945c597e609c45fc45958992131c07b80fd01f630445ff85e3089513a61a4900487f30cbc15c4367898e132c1aec55707490cc62878f9517f50c5604e81b90d8e0bd484f90da841719740b382de82db135c1a941218a96046e28a91ec81870bfc824405981f6172413781192022093a017d0e50a7d00560908d4b023601640b682751aca07d413180fd17822f142e3835d06be0054009802f1ad60ea41d584810926127c248849d087e1f343b180c31fe2161c6b840c384b20c24149829106620ccc0da83f90d8500be6a5816d04ea359407e85c706ba0d6c1af802f00220d0403a80c30f9a1f1c37a87ad23d235c4289854b18aa082c0ef8d5e84170f94007831509d1030e6a5816d04ea359407e85c706ba0d7c00a8341018613dc2938ffb23d235c20b6cd4b01fa171c1ae835b002600440b68d7104161f2c3d8843f087a120422b83ab1ad6315422c83e524090c562938367240505b60b6820b903e171c6b781f78a1a461a0b6cd4b06ba0d7c017872923f247a46b24121805e05b408d851b024209dc0ee85c7231220420b9c7290f96046423b843c8253015c0fe41218236146c2e3802f024207d4094412180b205b408d851b0b8e0d741ad835f005e005400881ed0e8a1d2c3a3875b0f8620747d1843d08ae11646aa838909ee149c0908d591ab618e429e85eb0b5a45fa0b6c11b0a3600bc0a1801300b203f40808d4f0016046c1ae835b002a0044218875b0f3e1f0c0b682731aa205cc6ad903509ee17740fb83ab1aae152c1da8c55073e0f9421a838708d22d520fbc5c706b60044240843908ae0e2422c8d5482e703f408d805902da09cc6a8868f06ba0d7c2c3416d81fa146c2e3802f025307c43a5881d02d9048641f90351aa1016608d85c7005e00542a384fd00b2040407e8d4f1a96146c09087450e961d6c40e812902db17bc31c8d588253098c139825f1aa20aec164902d1a99048628d81ec80b3046c09085c706b600bc00880591a96355c0ee851b00ea050c27a854706821f0c3a186eb087a115c1b4920080b3)) (q (ReplayFast.packedGroup 6 0x6d25c0c0fb06cd2df65be826d04d63a225bece6304ee3caa5b4cb691e7209dc7344b6984da09ac74a4b33a32a0192518d0c104bd223e26580cd03692236446888f0a0d28ae0dd81c5038226022d0c5a10a0d20f636b883c944b02fc2c883ec94270f0c0458493075524e6040821890431b6432146b582a206f40bd469f837642d2329c03f04ee194a126c5c90499165613b826f18c914ee13e825c8977121c34f8702886717643054367807e474a050c0a106ce28ac64d439588a2190a1b3c1b1072a143c1a580a10f822ebc19e80a3098a132425d84cb06a61e4c3ce87990f2a1bb43e1872b103a1f4c7d1853b06ce328c22c843d087624e45af8b6706e2174460180551926165422a8433021e09f45934595822a11fc31d8151037a1c0c87743678992131c1a49005089e0d9a29dc4c9098e03f407d8ca309d2324a219c0a10f82028c26284c90996165429d85ad08662974259842488671ab426286bb08b240ac651844f0c850e560218c5c81431f041b180a1071d0d9e649918f195902860508c9f0f821ab435d84530c86284c2268a25104102863e0833d014610cc64781e10d6a2fec05083671952142c2a6839508a611346568ca301fa11642e38a2fa29a10f21cac433191e0d9c654854d0d6a2fec03980a100720e5464d4a2b8f821ab426486bb08a6190c5098b69089a289622c8ca2942718e46564a0f86ae02ba4f9c7a70e991f0662e81b11792051c01a8fb319262ee46518341193a144405184c509961f0429f85ad23c21d34387879b00de20c406d8c9b113b0e3421647c1979200d4331c66310051a2e01f91de89c71a2c2c040a38a5a028c5e444e188961152051ca130a5a138464981b104d6028a270ca130a5a06c42708cad04ee028a270c1b114261764270827101451386296852b1772328c0d880fd028e00cc509826309c2138c2938c9d201a27cc3e08c95009200743848bfb0dd6097c03982c9191d1f062968bb9194603f40a380331426098c27084e30a4e40344f98c950092007438487110dd6097c3ce82c91062323c44e807b141e1f02509c52d144a284c0d84a25814614b45e484d7006a07c43a687290e1e01ac00481b1143f00fc08c4a13828e2f224f9d00d009201aa4e5cf990e111e5e04082168e331c443d44611809e451a2bac5750c2227d22bac47308f227ca198c331181106c60508bf30362314c1ed84c5099617042ba43e18a4201141f041b181422fcc3cb8c2503ba284c38c8c5903620f244e58511067e1cfc3cd87f11f4602845f980f3143e30f402183b11f99287e1e48c250a22272c0508bf3098a132c1ea842b0c7216b429d4a138a961534622843318591c6661280a117e60f2438c84531879283e26384cb0796400238cc7190f2f1ad46224719808614441d88fcd0f3a198e3a791e08c6f02043ff457581e610aa0d8c4c9098e171c2e48c4909d230ca090c23d0b090286050836718a602841e48575086630b42a681e11396142c1a381b1089a31241a08120836313242638c3d08aa0cec41990050f2606c4619457581420f246298433185a1534039850b08a630f401e8395876e0e52241c5690a750e567d0866107860e5221bc5c70bdd0f760278842873b08bc11f4395898a131c25c816b1f9a43a40524365a3821e520fec50f06a506ae0278ca88347137c2f740a38a5a3172050cc450142068c61e803d0792143c1d98fcd0f260cfc4e581ab07ae314c2a581b118662ee4624803d0792143c1d98fcd0f261e7c03a8c530a960e7c24189cb0f3a1c6462a833f1756028c0fe836503ba30920fec03d0792143c1d98fcd0f261e7c62a83e70f3a1c64376807509760dc40288055014a06e486780e48363078c3a185d10b9231242278c588357068c61e83c907660d8c26481ab0c7231642278c4908b20e3c5aa41ab987a00f41e4850f1f9a1e547d189cb098a132c29d85ad071e10920d1c3c90d5a1aec2298c590c8618e4226882108b23122050cc45079231040d880a1187a068c629852107ba0e3426484cb234e0e120d1cc2b177e013c018844d1892077c03a833f1396142c2a581a30e8a07b461241a38dd610dc3a141219396114c62c85c70c72283a050c3c9188a0ecc01e850f0362272c7e687951f460284330812118a61a247cf8c5882431e5c40387930f3e1e6c1d9850f1856077c19f89cb0a9631542ba873f0c9a0e52050cc45076600f41e4850f1f9a1e4c3cf879b036230ac0ef833f13962eac25d80a1186e068c629854b18aa1cfc7d081210c9a198c2d781fc8347131c26281a3035602440c58a12814331141d9803d0792143c7e687951f461e4c3cf879b036230ac0ef8075067e272c5d584bb01421cfc1ce864d0a8214fc366859103f90e5661589cb175612ec2d785b103fb1e547d187931f32150430787f90f7e0fb406280c703f902861d9803d0792143c7e6879d0e3206c403a84c5098e152c2a7839518a6284c17184c5099605ac25980a116ee287c5bc41b180ea02441e484c5034606ac263863702d6062c17181b1187a143c01e83b3096612d47e68b7f17021e4c3ce879f0e320e7c050854b0a9e287e0e3903e83630f240d886ad098a13240d186bb098e287a31bc3c903621ab426284c903461aec2638637187a287e0a5845318b2190c31c8ba3173611d45144637879201d426284c70a1e) (ReplayFast.packedGroup 6 0x171c2f84b45968a2d22599c04f16652ea601a8fdb03e12c8e028804f1ded16ce25885b294b300fc6a94a058a2e07c2355c6ab1569271690f89c48b670ab42d946ab947e0b9c55445b3855616ca34fc2ff05bd16ce3558a0506060bfc17182390b662afc84f8ac28b6708f411c849d17521e2c407878d0f061cd43c2858b20ee16ca328cadf08f2275a2d9c31314922bdc36a865115f216cc5788aaf0c6a12fc815465195b62bc455786510d3e0ed44124a05940a3e824fdc1c1141527164e28a588d57107c11e8239140a1acc35584a70c0e12d434882e313f6487c5d4878d0fd62c8c5674fa18d661aac8e04ba9a43e489c368832a945b248c4ad894f126225b430a87fa94171b5419646f98a3a1be22dad06b0b6928161eb82ab046608f42a985832402102420682ad141608e44fdc9fb140a41c45a949fb93f611e45a34a0b896a488c11e82330472159c2c582ad0556487c5d48415145a1b5c831878b101e16dc7d08a0a945b162c57c86d1065a1e2c40785b714592ea690f85530ace162c2c1920108122ea4368832d0f16203c2db8a2d08f2282a516cfa114592ea690f858b1752489e90f922697531e343c587eb101e2c8c5d492298daa16da913c32d0daa2bf2912cacf08f22752911c23d0466154c20c8583081a4802910c34506860e3a90fc9c5038206ec4e4410b8216115290ec64902a2121a883d107097140d62999034a21706940d6808f0e01064e5d78193058d3fe60e38ff8a05340a481b4ff9813a3fe287ec05703fd28ee17b8a3a870343f4267405f8702017a270c49b09c140b61bc805e9f4b130c88546bf8d821afc35c8295036a3e9436086bf020640b290dcc2d0f1948661d98e82a42f39141378eb6a42b176412e4b518d9e1b445a8521384da39aa065c0cb00bd484600e838a938b07240de81c31389483e5d98a08a41714cc1c1520189d64802902c01f0036004409c805e88df45142374a59940606dc52c45e38bb2178a901c943127e11cc49d5031a06214cc1c74b4588e62d12900c4ed0b5501fe03f807d036947e608382cb04b147b62ae8216a3d302240da40b38022006c05945e38bc611528efc11f052928ee32481511475474e2ae8214a383181c34851b583ce0a528d9c8e311be141a8d3cc2b0f7e1e328cdc1bb05e20caa8cac0bd14f9462627b84fd0b551fee26181550ca21fea846cab9156e0e4c55e4a3b82f2423481b42e585ca28dc1738a8885cb0bc41728a3aa30f110c236517f8aba1e5a8b6d1570c960bbc8b0c82f0cd51fee3ec87fa8b4b154c2c145a18b4a16827a8c25305b91e2652582f515fd1dc63c4877104f132b67a88cad1e89455617b8a3ca29b11cc55d514788da11a409d8386a28b0d241a284688bc7079c1a485e30a0d21ee43b887b0a0d44fe47a88f90a0d23c647788f10a0d11be2c4846ea267110c234512d88863ee2895c0d90369442e1c98434a1ef021410b50e982aa43368668c2aa1cf19240a8866b211a05e2872c0fd06cd436e17a8a48a1a717a433850cf813a28fa863c023003a036285fc13d052942d636785e921fe0bdc89950b388221612767c6ab0d72190a5b4cb691d9e42c476d4d8180a245c438c806882ff05fc6c050b184de09dc75a50ab8f4e04a27d0cfa116d942860918bae8ddf1c2c3774ecf96d2390a5becb7d1d9d0a3e3bb828ea13f11e44e9509ba28a019284ac6c10d7e1ae414a82d3036941c623c8b48a0970d6430485248b8b00d42e2503586ea16aa816c107036936e66e18db9076a3512815c6510fe9404e1d88354a02303f421e5005a36a1d122bbc5770e9104a629881289b6b36d457650019f0238b41d98f6e9ff7041c7d24fc180763f048d941f59ab609ac6cb417f83ea35741358d9882fb05f40c6817e9feb00fc0f64ff181f621027f5c189061d3b3e7678e3d04de3aba769cec91bde0ecc7694a33838628ca7dec16705c10d4602783509f6b14b48938fb38ea214fa6c0c1f51ae50c3636881c11b0105760b3815d06193e96165825e9f4311e45b847318ee21cc27cfc47915ed3e1630a81231fdd3dce4ee89d988e627626dac47908ee2ba2576c9e115f211d457647a78eae1e9c7ef4db1876235aa6c3c3b507d5360e02891cc9b0344b48aa832a9a9f1bb41b84d358066359a699ca9b0ae62a3a696cab70ae62b1268ed04100d13446082844a86a300dc1a84d0387862ff21a8c06920060d42559cd0305e60b945594d03954e0bb45624cf19c0e0ec47014cc7998e3b141da8de4998f0edc1d88de8995b0ecc7064ca9810202ba555cae115560ba455b4ca78c72412a652cf731f0a0ecc7184ca38206097264fc037009e449c4e58068993b07340c5402f805e3f32126c0fb04992cce01a8b329937143c8734c9580763ed2617c03b185d324e260910a991f14547d04c85807e3eca629c1c521291d4e1378752989f071c8554c45807607b2271c51f09c51c9e01e87269883143c8304c3d807247e2616c319233530ae06390c682ab055484d4c1f838a42c260bc03523c12fbe0218bee97ff0bbc89f4bfb837642ca41dc65b107520ce19d883290630cec418482983c220a2408c1dd10212fe6183830f02b60b825f9c50f06a1081e039854d040d2f7e28c83529793122c1d54bb38c5e43da5d7c61505190fb626790fd07d92eae02e8384973714cc1c34b8b80b6)))) (q (q (ReplayFast.packedGroup 6 0x340c79a848107ca3cac07e845918f5208e1a1835f09e605840168049076a0ebc7ea8f1910221d14376844d06b23cb479983a91a060f944118f269e333c647594fd586860d7c2798161005a01241ac8523076a0ebc2188c951d620eac1d48d0309020f9480b4c9581fa0d0401c81dd04ee204464a91c90e8905861ac85230a1213ac01c83b5089a05847968eb11e5e318e79885c70c7209dc8af4161803a03dc1d783ab075212040b083e5026e0e2480b8fd51e6a3ce4795852b08b2318a80bceb51d5e3acc943852b08b233e667c87c49fab09dc40887450e961d1c3e1881d1f464a147998f2719e718e42958cf2985f09dc6174f5197923cc278ccbc91d61348e01c81471a463abc759805108b245c407e87a91cf31cac3888115013a019a72fc38d1e5e3ca45e483a90756014479983e5090203f422c927b087d348e2858039182e1d342e287290e1e02740358009022933e63d0836a99e746442f94ce784da09cc13b8e5e99c3338413582711e31338673c82651cd9334e09191c5214133060dc809d216d32be17b90d298db06f480b90dd090d30e68c28454984f45dc132875b0e8a3f52602c4c921912f46860826097631b1c6914a9d86522a620c7c4670715039e07e868b04e2136c90340e181c2063c0734a89862e048c39c4a878d9605446134a75817e454a539c4cf21ba1222538c6591ea116d62da906483270bb40c94889842602148f448879112221c01641eb8a2207aa47bd24d1e4609ac74248d38a2a143c28c8f8c919f143c8e048c9807607c48ba809e8aff449457e43e389fe13c42bf42c189d60e22124c1e5045d091e868818a80e331b4469807100a6473c01d8c39048e33048db82771539091e5e3831f04d6092454381df048e090c0f988c92315092618f832114e2090c539407180a60f8c660929518da00ec8e7831f00e2233c1318a7480e30f8c660826311a631b45d88bc706220c84123807119a60a0461c805319f200fc8e788110e8a0924544833f118a33848d58caf05560ab416082c30442087c43c88f703821b447c24a8998da29d653a8bc684932f1c0ef83210636236453b81f30dd501c64698249048e31b418e832106360af4657903b215245cc10a8ce119e630142a3833f2526145c7ea803b21021d143a782e900e229da1f1cc39063e0c748c18ce7068231b41f1803b239e098c5448bc6953b0c7c18e918319ce0d046368bc707c600ec8e78a8981fa29d691b8bd091a731b45e381df063a0c7c1908a9d1872014c01f91cf14ea234c0f98a8904c607a43a286eb01f603f4660918319cd2a2661c8c6d063a2a24135915a953b0c7418f8a9ca52b03ec61c4fd98a2e3f648185293863a40ec8b98ce1076a3012948c3ef07514a3e0e081c513154a362a6857aa517078403986eaa51311648b852879c6e3ae47db8eb2a50b171c21f51619e36492478f416182c2043285dc511182e42ec65c5005a00a07b20c9c5e90c961b1412191610ee61df40c95283817a4422940c62308d1448630085f70a0d05960b29120a2a304cc7f0501ba2a200fc07d901aa4ff059c32e82dca243058401643a3888244cc890846b0d6218ac0d285890a0e0e8c24a509782ce425a93ec44116fd49ee8d0836ca4cb146493252798e9e40c293bc57319e9497e23d925f24c549d62208b74a4e71d3c9335271807a0e6c3d58fcc8aa3130c25f807b0aa20e82937c23d016149b63709244a4d71b8c92251fb898212f48fd526982d602c2933c277233d0e6e26184bf0735416e82d8352a4cb0d4c82d92638b8e12fc260843886ab12fc26085c706aa416c21c5261898212f40a3847d24ae497e3e187cea4bb1f4c3d24399898612fc2a5839898b7130c2608c5aa4b71f4c23e439b80ea0e6a92cc041069e416c92bc4bf098203f421d525580a20db203cc75b00f208240a986eaa4a714841e98360a4a3152c1cf5181811a4602926d24d04ee09b4730524f95aa2a342f48ad2a2070b44881524d9c7609bc756524ba182096a924c4592155457e28d915e9313177c2ed86c28baf06dc0dc89888bab175c2ea86c2a48f195c1705069818e41a2310c6210c3e141a8a0c1c5228149163118642a28345040724245848a0a32037c5f5104101b6037800100d9482e1c1920b248714d4361432b838a0caa920d14101c5044e01f8112a47f2a3455a82f315a9238e2c8811c91bf237c471802c942b2a2450a8a9aa23b0bcc3658619223948f62af83a4a47717fc410523992924314848c7bf0ed5028605083c8823b1b548488326822f04740028116a46f0774027918ba31607a2383c6d30e0d48d60ca83eaa46703f407d8f1ea46300cc1a946538a36194a90fc5bd243d41ae28e906a8d3f195c34f51878c4e461a5a8c6cd16a144ce3139132a133165c84c50e1806e2f7a818c51718893dce25f90e0886b130c21a417381fa05ca6dad22120612e6e1f98b9a95db2bb46da8f72891f123c0b4522f8a0e21ec478847511d146662ad83a480af015c8cc506d8da641b2837d06f141548b631c90bca4572ad441e8acea45314440288ba8a44f03ec61752238a660fcc2d5507ba0de41ea90fc3d3243d41be8379228a43f14842d252018a3a010c84e51c18a323b6a84dc035213541c62888f8ca0d714542878ed8a0c7144428b851d1edd40ae2e385c91b253f6e2e485f09f43) (q (ReplayFast.packedGroup 6 0xaf614088ca849f040415e824f0ede407a799c15b05b11c9e28e87269e5f077428b854b226e07c2796c68d08a93ca62538f2789520c3a792c4a7061d3c7e2c985911e3b240467989469e37164c2c8895f19e6242a78cc53121f93c16013801901e60f640574ed38d621a42764c8250d2641fa762c1c701c5116e22d84869d63071c7c984ce9d47164c83644618ff2116c2308fb1090d39e61c990cd1fa1397e6738ce09c6f2e0c3f484ce9c27071c8364de982460c5c84791009a470d141a484c10986222c69189569b27364c4bb86d312f5364e36686cf12e9364611888da9b1f11d44394d7d868a0d24691c13308d5340e311914499e716a46794cf9838e4092679c345068e035c1fd475981ae1d62676c57320d9331e6638ed2998b39dc76082771ebd32fe65f827319c132fe65f8e4704d238da65fc26704ea3ae2655c3b31e9d325634186770d8527be594847913dd304e69483b718250f061e08de9007a3b121e0c03b0086384a1b4c3c106d1054e92681528aa7154c2aa86c2992301fc8954c7b8a3a46ba328c65115b5318e27691ba8ebb04dc3ae45fda0c641ac764850b1d8d17d62fa85fd0a0d13763a384dd236130467cf89de8dbf1b7c6764217842e084c2b082dc879f0f3c8df4bc99c86099c75a4baf868a0dec89685069607143c296802e945f0af4581820891ef04cc3aec62308d918d60a88c6c8b6302fc6084427a2424912162c62f217d054e47b8eca810f196c170400d82a6200c00683b71e420edc0068ead010e0ed478e83af071e324478290310e8a1d6c103915d0e9a1c3c7cc8517001a0edc6c68031197e330c771852d009e44141ee8221043e14fc2a0806b02462ebc06f85b10c6a334c3bb82c50fed054e1db800d0e9e40c47564087876e00341da8f1d075e1d742858a2f010e134c0a98f1b01ea109c21783e50b5a36347e186ed0ffa14fa3b1d0cf1331054e26983ef01ea109a043c00d076e0ed478e8763010e022c00d8071198a0ebc0da81531e360fbc5cd8bc9070e119c27a83a509221b0c26885c30849054e00683b71dc636341da8f1d0ec6022c0438071198a06d408f808d1e0a1d7465f836318c618e4791844f1e3e11640a94c63867a013c018854d03c2142c8238cb902921ff43ad86ed00f2081c7e1821f044210d25e4c3ef175528be2968ee28fe341042a047638eba00341db8ee31b1a013c018852d0a161d8c517854108ee01ac38587470fe128be00683b71b1a28bc3ae4763801a0edc6c6875d1dc614b428587631e4618e42a08a2f90061d3c3f8cc171d591d8e00683b71b1a1d7477183b51e3a1fc478283af0ec6113c0a983ef1047109c11e84248ec7113c1db800d1b1a0ed478e875d1dc61fc478283af02a60fbc24b83a682a70edc0068f1f0682013c018807303be142c65f8cc31e3645848b88d81043e1ea437680df0ec61bf4388800f0ffa457465e91bd02a6334c65c47f1875e158c6488bc91e361c6478f821d24911d761db800d1e411c660468563042d139e92d87a487e3021c1f883a689071c648de4161892248f2006c4e702c239a4285844d1cce00342298e6c801b1164295833d0c72171c3ae800d00120dc43d286ed0f4220743fe87f1090617aa273c161076a0ebc273838d1cc5139e7328e6306d32ff41f783610022004c8d2838682c30ed41d7816100260da4273882306c23ca46818f2e90470e3479444e7875e0ed40b0801306d2139c2188823071a348c6c74823875e0ed40b0801306d2139c01c83610a4628bc6818cf91d5e2df431c8822945f00e46318eb09047171c8af44e789ce0d842268f271a063cb2273c44d071a3c9a1b4c36909cd1d762e3852b0a26116431c843d0f8a1f0c7d1881923a1139e2268eb309ce358a1b4c75d089a0cf40ee827710221d143a587470f8620747d18a2f1e6603f42e38c9510460da421e4a2f8a2633ca411c5130b8e46e47d0475d889a114c79a84e71b310586226816109ea0ed45178f2d10463c9c1c68cab0eb9208e5178823028e114c79a803918f528be411816109da13d41da83af145e35f41b0801109ce33e41c383ef08a63cc2273c14701fa0d0401c84e69afb051c07e834100720e3467c84e780a211646be84e709be0dc43d4872b0e22003c08a809300cd33e62298f2a945f208c0a380fd02c200e41da83af0b8e30bc67c8a2e9afb051c07e803900a2116421e8e790f9928be7588eaf0ac63a8c0f08073145d33e627684f5071a0d847588cab80220fbc1c34a2f8682014422c800f0f9a10f2411c161089a114c2a383b51b2636446cc834101fa00542b185130b8e1d746be8d8f03c2365422c852b145d05860b08823089a364a63dd19d1e65208e0b0844d075e0ed479683a907de348c799435f80a211641af416181fa0ed41d7845302c2208c1c68d991b2236546c785c7075214ac22c83e519f210f2411c16108a603f41da83af104631ec2e380fd08b2397c21e91a122e1208e0b0838d08a603f401c83b5075e3c9479583ab028e120494287cd0e561c44655416188a60ebc0b08361002a208c1da8f191ea23cc49488f2a9ea3051c4154f199d624a44757482381fa0ed41d7805118f632544118eb098f70144798882387560ea422c848107ca0d7e93d843a82c30d0c1da83af09e6148c1af835902c200b402488231e623ce47a883ab0752) (ReplayFast.packedGroup 6 0x38f41cf8e7a87cf05d4281802b06860d1c1a484bb1cfe39041cfd16b04c60bc412e825f11b6425c14e8970851b06f41a2834907d201d40bc803d07660d3c3c987990f3e1f0c40e839f24a21364272854f051a3d5c81f85eb07ae3d644a985ff12a90a3622c843f01fa39c20bcc343068a0d240bc417b86860d141a3834912da425c24d849d1262253c4bc82ef07d20abc1d981799e82116479e405589120634475818d02a201540bc8475051a0d0c1a490770ee605ea157c3450692381422c8e08851b1b5c0de920312be1024679886d121602f4146897f0962254c04e90de851b0c4c7b9873a82f306f46c888db051a11d40bc92031132242c4af840906321c9c05e829b1926249a0bcc02b0042009c00c82b510fa222c44284090e4e0ff4203888702f22252146cd91120a255c49d840910c60ff4203894b12ce05e604e8c4e80ab054425f818d04f2140c27884ff09f20a342588179037a0f9c6c888db055e25a44b58905056a192436490af0632165c063888d0fc61fbc1f687d70e061fd4544848700aa14bc2e5861d0f4a0dc2157c475055e116c209920288b70ad42098884855f11d40de81510ee21c9c05f845b056a227c43e86c90b2e0abc1f6445b837a0544485897b1b2625fc18c85970c92116c22e8c6c8ee31dc420a92028ee30ad420a88848e4f21b415a884c87cf0f9c4b5845f85ea1b5c0de84cf0fca413c40585e50e610f9e23a817b20ed0abe22f90ee82f70bd4178897f113e0abc48c417982a20ce41a1834512ee259442589790c921dc418981bb05ea0fa439d87350f063dcc0bc817b090e0f9c01c80fd1d7a3cf460187930e4d1cee3c68bfa88b712fc0cc873b0ff21f6422d47718c92054425f8d9111b6242415a8319018e224c09281b70e761cf43ec87bd090e116484c428d890205ac0c684b9051a122628184f109fe13e447843e9868a0d1c1a48f4908b23d32146c15106860d240de828d0ee20fa43b9895287d306f40a883e911b6122415a84ad12d10fa61c981bd02a21b5c26787e30fae1dd43dc83e88eeb0d0c1a489690ee717fc22a44899b22236c15a890a87d31224242869b08b20fa23b8c50300560084278802709fe13e400c888d110e0e4c256887d1b221b5c2678a730fc61a6c3dc87d707d2116424244ad87260c646158597018e1eec21a87d908ba1212146c47511d506361a28347069245142358d031afa183435886b9023e06940d6849507f620d4146877b0ee61e143ba889912e2257c0c688bd036e0544616890b1b222fec4bf84b1094e254c4bb83930ee106366818345069211ac0d68347228a1ae41fd895f034a1ac424a89711afa2264306811f106a0a343b987850ef61efc3c187eb0eee25dc25384ad12fe254c61586490726242c2448d91031a1b2c1964777838612d4857897e8eeb09e41a283491afa11ac0ce81a50eea11e43bb818b10e51dde6be8479068a0d2423581ad068e451435c83fb1116069435884951122183408f8835051a1dcc3c2877b037a0544616888110f91dd613c8775228a18341a283491afa11ac0ce811f106a0a343b987850ef606b41a386b907f606943588495112625b44ad818b116e06dc0a88881185a24223bad1450c1a0d141a4846b023e20d41468777062e06b41a386b907f606943588495094e1dd425488b5116222fc25f86490d8a22b43fb841d0b2222e23bcc4a5095222ba3bad145068a0d24235860d1afa047c41a828d0ee61e143bd81a5068e1ac424a81ad0d721dd42528345068e0fec0158021004e0064443894d128e06dc0a88881185a24023bad145068a0d24235860d1afa047c41a828d0ee61e143bc87690eea1dfc3bd87bf0f061ddc18b81ad068e1ae41fd81a50d62125442b8891113e20e44454857868a0d1c1fd8349092a06dc440885711561b145ff88fd12b2438c49748fd897e30ac32489370fee10742c9895c91572584615897291032c646c84857921a240c483883987263f4241ac345069235f46818c1b1102249c23c891b1246107420f84a9094a129c492885711562474494831521aa364447e47718fd61e0c76442bd8a0613c427f84f908f223c213cc34306920af413182791a063cb428184f106860d24305845484f30af4131850309e2413c2f2868d0c16399c13c832f05c6236c3b8896312e6248487887730f0a41d45fd896d095222d213cc2bd209e179434682630a0613c43058e6705c609e415a88db1ea21a944b58eb321e11a963528731106a20e43bb878f21e22fec4b284a911653d4649486a50e62248c41c84a90f1e2fec4554eb38eea1dcc405878520ea1cc44bc84a9117e06ec19247318c921b2c3354279857a413c2f2868d04c6140c278860b05c609e444f87310edf0acc46d4279857a413c2f2868d05c609e43b74eaf917e25ac08784ba84f312043988e6304f211d425489789ccf098c17182a3053a236c3b88e6304f212a47338731113e11d44bc4e67912211d44b64771868e0d2484b849f06111cc624086a50c9209e488e84a9112509e63b888bf113e25cc087815104f21cc488047719cce192445a8891021e1dc45fd4e678d964474335887310721e3c5fd4e638a0613c427f84f9111a258c4b586492239232e1a283491d66116475744bb868a0d2473384591cc5117e3eb84c108b2117c25d42bd857a413a3b7c32f11b5))) (q (q (ReplayFast.packedGroup 6 0x12c444340c39a0612c4060c94f08f2254a02ac34511d6451435c8347069211ac0d683fb034a1ac424a8835062e047c6be8d031836015419c8343075e03140f18d9302aa0a740b581b70972030c4bb897112be41fc1c987e307821f5c06040c3836e0ebc1a38349092a090419c834308f225b44ad897502a20e4c2c883c1018228b43ef82dd01861cdc1719101122d078e06288eb03c6129c8a28345069211ac35c8347035a0fec0d286b1092a20d418b860d031a107c25488b5116222e445f8851097e0e4c36385910c9202fc3fc87bf2111078e25388eb00aa09040628279228a0d141a4846b034a0d1c3588495023e20d4681823703c625cc15e896f083e219c86a83151b22241a11bc345228a1ae41a3834908d606b41fd895d12c208dc20f886121aa0c546c8890283c706dc18b833906860d1c1c981e30782107c06087db0fbe1ef43c790c5069e220447f434f92fe242c4bd908505ea364213cc345228a1ae41a3834908d606b41fd81a50d62125441a83170c1a35f468188991122222c44a86cd0b221fec44182dd05c64214253889e818b0d1447591450d720d1c1a4846b035a0fec0d286b1092a20d418b811f1afa340c02a8279018a108c1a78891111621340dc81e2869f23ac1a2834908d6031420e842300aa09e441a8317023e340c0db823703c60af61a2834908d606941a391450d62125449e41e386860d1c1c983c103c508de1a291450d720d1c1a4846b035a0fec49b41e382a212fc19c80c10fb61f7c3de878f0e72431405f8855110221b2062c05511d609e41a291450d720d1c1a4846b035a0fec0d286b1092a20d418b811f1afa340c19c8343053a06dc062897712e2257c1c983c101821f6c3eb87bd0fc64314267890b0dae3642062c11f06860d1c23c896d12b60e4c1e08151097e06dc18b833901821f6c3ef87bd0e72431405f8909046e21a2060c15103c62094242869b0202459421a87cd01820314007429d83c60ce41a1834711262264448888b1a461b3c0de8151072641fc1e087e30fae1c0c24280c1018a0404379916484f309e40aac345228a1ae41a3834908d606b41fd81a50d62125441a83170c1a35f46818155112621cc44c88911116348c36784b50726227c32491490f1a1fe42cb887d1fda36420aac241057a0d148a286b9068e0d2423581ad07f6069435884951a0625dc45e897112be070c25a8777072625fc3f187ef0f721f5c3c790c502aa242c4998d9105ba0bf454e4279883a063625488ac82f30ecc7a940558a0613c427f84f904f2063402a8179116612a44b2829d12d211e4865888c853b12d41a1834908aa121c48a849f12d6179414e8e630edd0a762f28487122a127c4b182b50546236c48f82f30d4905e602a834f02f20a7425984b512a90a7645784b1117d05e602a8279055e0d3c1f4839f053a22dc0bc847311790a7613c8055055e0d3c1f4839f0cc20504259845b209e254c301829d12250fa60158021004e00641f484b3129e11d444343e99b1e22da1cfc39f116e11cc45e82b520ee236a1cfc1cb0966127c4a7894d209e062c36486490bca056c335892b21f220ba1a7c27900aa0abc1f488a7069e116c24484750a0613c421f889912fe072c827818b0c16056c1cf8932887f0d3c13c805507d2229c243829d10fe24640e582b50316236c0ad82e9121d0a762438503005610fc12e829d11b60bcc151889e890f180c827445b8a0613c4319847708e6224c4bc81cb0316413c0ad860b12620e7e15382e911b50d3e02a84b5114d05ee1a28347069205ea157c345068e0d2425284a9094e125c45788b5117e22b420e840511720f8c4588573072605ee7bf84591ee905e61a18349056a236c17988a90c06115202ac05508b611dc243817b110a129c0bc894505ee0bd448882a711b505ee1cf817980aa116c13c82af02f200f41f4834f0f3a1cac24384770c661294253849712aa2534362815102f50e7e243845b095a0e7c0ba84bb013a129c24b83af06860d1c20e83e3198e45ac20f840510c2219c1c98e7c89771294489904f04fa12ea256c2f105ee3644208841f080a129c4aa84a7092e2434438896112e606e40a884ac890f015426c845a87d30fa415783b302f105ee324850309e2413c0bd85e50c1619ac131883702321e0c07e848689b311cc244445b831a23aa146c7eb20fd01560c68279068e01541468969094a129c24b894b12d6258c22d84d912ae0e4c8428e0712ce0274211886289b333cc206840b120a218c86a896688b70bdc17a89150552236a21fc4bb04e2232a146c28d00aa05ac0c684a5094e10fc46d845b05ee23e4281802b05520a7412e84bb02ea0e7a22dc503005625fc15a82a9053a227c48c825d1d5d10fe17a82f112aa25141cf841f013a21c2146c055031a09e40158021004e00641f482af02f20ecc25284a7092e254c4aa894d209e1794301891302f6043c44382b511b60a8c352891c82f70d141a48e7108b239ca02ac18d068e0d2402a817b12ca258c84b849d125a25ac3258bff0d920bbc3be882f209e1794335417b80aa09e41a2834902f60a34157839f087e11646f382711ba510fe6f582711bad0e7e1a18349073e11646f5916b1c290e7e1a183451c2245ac6f3428d873e0a321f3cf6508b23d821cfc1750a0600ac1a18345068e0d241f384590976) (ReplayFast.packedGroup 6 0x87c11084bd063210fa055c8ef015608e4101d07711ad04960f382c511d212f412483190a0a13cc28084fb11ae41d43c68199024a0a7c43d40ab91de228c0de81e703ca030c82b88d1029e076c1248203004a005c42980ab051616b416383271bfe0274472857d1fb23c5a193c2490442214c05e84bd06320b0c19388cd087f0a1c36b84018476235a193c4bd04920c640f382c511d208ec46b86d720ea0a843c2840111e90b1e2d68017004a02ac42988a3018637d404e88e50afa3f64775428b8492214c47781bd03ce0794061905711a2053c10e88f3047e0a644668249017a0c6428284f30a0213ec1458123056221ea145c4bd0e061f8c83241db83b6092411c823b10a623bc47990190ed61fac83241db91de079c0f280c320ae235c20d9076829b1e147fe878d063202f40e2882d05160662061c0c311ae23ec21f82c711462fec3c3880b0f0a1df43c681bb0d9614140f384f30a0213ec0f2814d118e076c468827905b623b435886450d4e1cc481b85e50c8644fa0a6c2490a0a079c279850109f6079414b82ab055a233443b88f50246185423c88ef2366101447384c30b2e30b48ab814d05b22342163c0c311f610fc46b86cb08c2234419387850efa076c46382ab055a21dc47a8479095223ba0edc64b1092079c0ed88cd058a0a8414f88e911ea11dc43b41db8492079c0ed81e504863c0c7558ee11e2a0b1c6c5820303e6305c01a80790e8911860f381e51e6510fe46b81e703ca10fc17a82d902b6228a21fc43f11ad117e30691de8803184c3fa43e78f1a1efc86243c1807a45e2061c0c3053223320c9c87708f223ba061c2a5118e0a9415984f30a0a182c0f38cbf11f60ac415282b309e6141430581e703ca0f0406188f5032623421e0c1e7078217a467388bb112e043c71c424987ce23bc461823304910f8e46388d105d6228a124c40108be230c1f183e7046a10b42158853118609241f188e68493092483a878d0f7e28941b1842386ae0e3a124c32311860b8c211824911a20ba425b88fa88031004461445f918608d4479428985c641da143c2c3050e0a247f7445da48e0c1222dc0bf228110fe17488d088470b8c12488d70837228c17388d087d3071450543e7894a0f9a124c1e703ca0b6416d81a70d6609221f3c8c311ca08d411984a711e60f9c1f1885311ce23ec05f86c72262204c40a87bf0f1e42241c988ed04f223441f484018462235a1f4c2e906550f9e2b988fa87c7035c2d482488783079c6708ec284f3059c13c439f8b4608ba1a7c6710d2619ba1a4c5ff0d6220821a3c2dd05b20d162b087968183056c06182df0bc2030211bc591046d0d0e29685110a810af602082bc8673010407e82bd8ebe0d4a157c6cb0c320c9a14ed02b1b3217446e0428d806e323a13cc1e703ca197417040e782ea039a127ca2b064908de36a86f683c7071c85b418d8dc2190a0bdc2fb047d019e028806682ab32947128f69076a3862066c6ef00d503167d48cb881870be479940c18532097205bc7bf0f060e4c91a908680ab05447d2402b85ea2a1a00ccf050031009e2e8824e804303341fd4019804e006401084f109fe0ebc2c18019004e17040104027805601542098019018211d402a802b004e130422b9203110a0a8c25884b30936246c4a288ad127a0c5c09586c902a206f4200841b20fe24dc061885880ab00ac06280c1004e00641a18345071e1b4c23a84c108ae480c44282a3096212cc24d891b128a22b449e83170c3643fc0de86490fc6015405b87f4818b009c00c84c112ea11cc23a897b112a250425884b309360a8c4be88b912de24940a88317025606f420a83fd21fe21ac4ae80c3a0aa1f8a060c027091102de2c9858b0d461a6c2608345068e0544636845d0e0602dc1fd84b112c2240c22f8d9080ab1b4c2c882788057488449a40278032009c20e8411094e0f8c010802b094e00640138411083a0f8c0108955083e21744a88f1f0d8e125c4a6864900aa130425488af037205447b9846080ab02fc05e8f1c80430d0c1a2834900aa008406283b502aa385202ac3450692030c0bd83b31c52116470f4027804e129449a40278032015406083af094e125c1f18859081a24f44a28941004e24da0aac4591c2103161a18345068e0d241f34021876e0ec401040c386860d141a48f6d08b23d8a060c42310b1015600c82af00aa129c49b894519e6102c47f90d51281015624b8019031a02740108393127900ae18983191b222402013c3930ae605ea010c345068e0d2470d84591c4100664758d031afa01540618779005600840138019018a030444340c5818a0554259887282ab11e425988b6818b12cc45e40c3868a451435c8347069211ac0d683fb034a1ac424a8835062e18346be8d0302d6030c06284b902aa078c2098d93046e25dc4b8897f12f63c6c25e864904f30a343fc4237836e0d141a383fb062e11e44b6895b12ea25e425f81510b2219247c287f5018e1e14440890883c724fc23c894282ab224c44c88911116348c44f88850d9e1924209907f112a44a43f140c59afa00ac0108027003203142528886818b20d425281b7068a451435c8347069211ac0d683fb034a1ac424a83171a06254c4a6894712aa12fc0a886c50c9224d420e841f12a2217478f80bf1f09030e2538d7d0056008401380190186)) (q (ReplayFast.packedGroup 6 0x1b0e0078c908aa7003c2a946bb801e3252356c00f11111a8e0078bd08cd3003c518407f801e01fa333c00f1311175600785d48cab003c9054621801e430230cc00f2235041600781048c23003c86145f5801e1952230c00f08c117be0078fe88b9b003c36141b5801e06d22cac00f13123442298c68f07911326007857d070d1316286889b0bdd0f261eb8584872f05d446440a38a621d0a050c7471f46475a007c0a1072e2f140078bbf007e028a1cbcbed08a62f541cb8bc4814302843e584c509922bb2051c3c9014648b20d8c0fb22dd028635686bb0c8606c40a380a089c700d485e40a1889e0f2400780a108a631c463f81b10a1e417a265cb271652131e2398a9888ff0f7c7d74397801e45aa198c0350c21028600783c901421cc48cf41ab8a321a8a024c7110a01003e0d5800f00920e5c6468bc5184a00cc0a383c9014617d431c9044801f003c0d58331072f003c3e586f303561ab426284c90d76190c0d88a0904ee11541c68d088663323463a8c25201a149c1e485f50c721fc4198400f83561884263800f03560f249448bed04ee2efa007c7a50fa61bd43d4872b08b2131c0ee833d0f9606ac26284c90996138c62c8bed01fa051c019811500a2003c21e843b1446286423f83970b9a1b3c29744e384ee146c5df8035235a1ea2263c6f3035632343338c7f08b2131c3d286f5087a03f461244c78de631fc3378c5c86bb00d43349134835706c40d58453079231c4020850f06a61e743888331978a186428041ab88a602841e486fb036200fc0ee844f0b2a131c26581ab06ba0cc42718bd519d633940a38619068203f403a86ef0e01138e37d85950dee06c41e480a103561444051803f0d1a098c1a987951f460d0c29f86330b5a318c27141ab8a221cdc0d58bb7028e48c4334d0030e0106ae288873b0cd22f940d58147239a0ce404e91428e770edc37c473797aa302467b814720621cc671a87008e4f45f42a046fb8dee0624346826320391bde37b8bcf178a09c45df46f787921bdc30c845303621404388879d106231c41388cd68def1bdc6468cdd04e2316237bc6f70df51c0601a8d148df731ac13b8c368def09cc13a8c248de710c422786208d4b008c10c4595836209ac12083c90b2a02845e2804f0a021c443ce883108a631c2351c26f20b119c622c866f23424592014c511009e00a2337c4591fbd188626384c90b2a13a43108c488cdb146c1368fda8ccf171c2e4866718fd19a626484c7199213a4690466797723192325c04f0a01191601f90bc8c4f03cc8fa46219a4e09dc63f45958b2a3164612826d186516562ca8cd104d6323230ec4fd09de160a30dc70f0a01186602780510f81183600891f28beb14342888c8c8be3485c13b92128bc7376c13b8dee8bbf172428986650a9a17c440c875b0eda28ba062c0c522e1103e3fe8cb88417098412e827b041504de207813708d5172e31c834d0b431e643ca881d1f46211a0b3c1670cba082c16e87191fc6425a0bdc59319d90536363857322b100a660b80350e8a1d343a38f990e1e00967d18cbd050a05ea00fc649055d005e2d0814d080e00a400f8025002e237a2d0c0ab04920874255c32f047d0a262b9906e84f3071c3698380829b053446b832f0155080e05e8cf8829b09e4477814d0952228a0a6c853040605340b586fb0155080e0a688d111de053c101809d09562392101c1b9049202f405582e320cd05ee2a0916300d50536124814d040616b4055821d02f623ea101c14d0492214c86a88e5094a23ba0a6c14d047623ca0a6c14d11de02ac171820284f30a24055414d91e6129c254823b029a02ac1858279082e16820a6c4a90b9608ec055830b04f2092418c88ed114623ec47388d7097e19240a88bfb0b2e1b2c3c287f5029a0a5c46645cb815608ec18745a18492216c427885f10de39e4432458988be052a2bec05d171515d6369907e8a9f02747f945458d8e17a433490a30e09150e761826f1d5514ce06a802c8a5f05440de8a72881f11a45d9862704b90f2e0418045079602bc2908557081e160a000c0010012046205bc591016d141e36385730cd914163d38f188a07151426b85428a0300cc8c944ff8a66490a27dcfad0251006600c85f4884f006421344f9803244821d1c0190745059600c8164848f006412344f380324342278c0190c41136600c922e8977006488544b780324812256c0190b41122600c9032890f006482944618032403a05ac019016904e600c813888bf0064380443f80321622016c0190059106e00c8506880316442b986c70c9202dc41b8666879b15d454c435d879a0d721f1c5df091a112a1b4c1a50d620b820edc4ef03b50c9e0e2832c858f0bd439842c385c632fa154c3b324e109160938244831f14d40c742a780761fb2145c51d119d0a1e0e4928e80df187c03741e3871a0da2067c019043a092406741db89ee178a061c0d5205902ae05584b50185049636981e2815702ac25380c2815723bc05581e703ca030c82b83e30836235c15382a910ee11e447a40ab91de12f445181bd03ce0794061905711a2053c0ed8249063202ac74e8eab0442087c14588f30da60a1c466829902490a2e0f381e50186415c4688eab0586092474e821f04420a2c4668401097a092418c81e70dae41d43c687850332117c3fa428b8492) (ReplayFast.packedGroup 6 0x8be8f285a5045d1d4689387510ebd251e2d480d7045d2516232818692871154231910692830f648f540cf841e033a49fc5cd09fe18c2247c01b003a123c007492b92560e3a3fdc0f30ff524f60c4893b87b22fd249bc3db17e924d61ed80b082d305a400747bb8f3218e43dd45f381e647aa2f6c5f309b617b2499d1311f562892498c9a508f2260a497c8611f7524b61ad802c925710241c54929845247b2487c475121e15cc577490f921e2bda493c9dd124b20f44e94923820e0b7a490c10304bd247e12e8fe30eb924766f781751c89246e24584548d5f1abc5a582f714ad24661358f128b0313f42c046af85e60bc453145058d5e0e221cfc4590a09033e067839e82cb05940454917969a2c245a790e9167d245628d8f8c85a30b44183454385220b2c0da42c38586150a489c8ed1d7d244675a91651da91abe3aa84fe890b054424245df834a177a0c3c187030606d20bdc1c302f5190e35e86af0c8519a6275905c85b7097c8c486688207040c16d4903847a240c2c240b58c5602d2429c6250c8513e648584f88c5b18b442983b5076e39f2487c47515d51c9e2888726921b156c1d24893a42a1764426c1070206224c12d455b8ab62132213c37b084d198e331834288c3118433c80aa90f721ec22a490b8ac21574424467d8b0a1b6433e86429213113423549079be6003477249058d36429a456c8ad1569218e18f8862920716cc35d49018d9a330247fc2d323aa098247ec0391bc9225601e889491f70d5c44f48f9956e20f456d48f58d621a9c32143ad875a46a2479c42507f6460493f91a8875b49fc1d6458189de160233ec51f0cfa154c2c148f188aa125c22548ef98222bf2476c8ed04e2099473448ed9e2a09ac73a42679d5a38ec1338eba86cb143c1b2835291d72a545498475139d177e0ce818a872f09c41cb426984d2177a472c1c111c9091e0558246909f06bc42741db89fa076a0afc65902bd22ee2f088ba8a77176429d418f80ba063a474c1b71bd1239e18b8cd291cb164c837407983c201e2060c2f9018116c60e385b081cf00fc07348df8d8a32ba322c52d0c891f863f08ac2916722cc55d48dba2662bb246bce4f04d63b8a468c455093e112a467cb2516ba2d6c52d8a0716ae21a60db8868892b113424a48cd940227e44f390e913fd0b6e08381b482bf094c16d40e982be03a2465d0d902f9232621f846c918f231c6a183b11a8d231e1db83b31b75230e5288b1b05ea2caa45fc6c921e5217e42f85cc91732a6c45c8a8a917b2acc50a488385fe195c44148ab9156455456248b793a6277445b9076916b22d455f48bb859a096a045c08b074d22be45789d28eef0c3c3bb83069107181c44147e1949a0bd458042e785ce1f8245cc2f5146d22de4f182e913a122d686d8afa9167291417a8aee91631b443658b00915f278c17a89c0915b2b5417a8a3e91570bcc1788a4e9153275456784751595117622e830e914f489456944c7952a131c549466789fe21922afc33f1e5d12462e686670922157a44fc9d715ae11d456d45998b36166244dc31f027200b40da810705292266141911f04c1225e12e8bf8912b01046e4485d883618ae315885c91270c740da401981560064348413380ba04cc1c548918a5a3ecc65e488d8a221faa445c10508a910ce13f84329113118c43043518a3a0d42443c37d0059197e187830b04f619722afc55f0cbd22162b0821490df2a644f88479165913b64378cf0835713b44378dff1c0606ac316486f876a3e42276cf451cee06ac78b4213842a084c276886e87c70f8c22a48838db61a42310c5d50c420a0a440c1bf131d21fe23385cc90fb118c2e642198112086243dc447097121de7fd81b490e72df40a98d8302fd21c62ea866708a921be009836090c30c742e685ef8bde2182356c46b0c611a1634286ac90db155c25d48678ac2219a427c1030f2d197632e8fbc8b33166442748478036211a435c00f071521a60878a3a90cf0b4410a4865801e0e2242ac67b10a9218e31485cc870b003c1c241379fc604da430c6590835217e602862b083521761bd853690b7272c03548598386261a42bc3c30855215634385cc90a74864746462d9ba2376c1d88dd4870f13fc1c346298c5a18a420d4851843a0924190820d059e117c0da45a7808a283a2d1c21d0492169c2d1884f89f23b3a426c55f0b99212e140830e909318fc32085cc908f008c09f4685859e06d233cc6790d0a173241ac18f071d20be31886ba898b172431c84c4879f35d40a38e4c87970f2c1e748158db21a4215ec185030206d2024c14724620af43ce800900911fee02283d519511fe61fd842a8feb14841e985828b4318e42d090e0805f143c01747ed84ee383a3f5c04f0a5a476a057c07f015d03be27981b481d303bc07481b48fbf1f7c6f7850b1bd91f7e28885171c591f6600e844a8f97023c01647c1a4ba11ea3ddc7d308f51e9e31191468bc7178c71847978c4209723c7cad3159611cc567477f82c6057c0164779863e04c40da4777839a18622a1ce5f0a8638e23bac2c91f751dce2e6800f17351dc6244876f819e08ba3afc50d1f2904d689e813508951cde28c9060849b09bc1264731811206d237dc1cf02b60be40c546f795a22b1c379c57315a915f60b181b4801f003c2be44ff801e13fa377c00f2495))))) (q (q (q (ReplayFast.packedGroup 6 0x170c203841d03b20f3442986430fba3f8c93f848f071d0f3615c887b12b20f32445c87111131654863844a891f123c1c5487b9fca0a4c93f4491839645448458553111613dc4684487850e21645014269837e261a06ac2ab01a906ae05888f90c5a055446981ab194e09a206ac29701a904d61c7849f08aa234409a921081ab170c15688eb10f61494243894105fa104c20e84b508aa0a9413185ad002e16fc1c78aed08c6110c2a388b70ca22224248807100a645ac06a8c869113331c316916b028e18aa43dc5c3090e127c47580170b7e21ea441c38f2422234243dc45520960e3c141918309d20dec4444487852e0ab420e841311d6121c4418455230612741528407050616fc11a838f0ca22bb4231885500a614cc4bd4487854a23ac00b89c306160a5c209841d0a4a21ec243831d0b860ab443d8901071d270e14b841d0826170c2df82ad08aa0e3c141918510e224021b3d16b24660d9a4cfcae515720ba483b48d391a641424cdce93076e3762494ce55076e372a134cf431ee23c8478682691edd18ae6d68da9076a35022cdc59b0c5511160118445119104de5d98136815f02c40c280ae869b143c1a648eb93361a244cd899f12520a8415b86d9248a270c25388ea92531704494899a93871a3c42f4679a38618742d286310cf1267e4cd8607133617041568928933717041e44859838e216242ec31b10b91e5e5168796932b26544c8899d133e43a44cd4985883a42ca4b2ca8b12a720f454a49298d1e156232fc65f097104ce1c7814b09fe0fcc0994901815a240422a43658a5a0d92491c4bd0982130c5c449018972123449f4179953205e458e9077165923fe73a8ebf10563d5242ec1a1057120d6387800900d51b7e04488fe85f70bec36f413b827620d22a2c2f30a89006636c80188887110c42e486b90d6278a44cc591161d1dc6129877090d72c0423c8afa8f93251c11f46bb925217322e5c25d1246096a2d4ca4905e22afa2acc3d70455154e0d0822e88cf14342e542d588ce06d20abc157113108ae4a982d504560a5c14185210b06155c8f285a5238618742c286830aa50b56215822b05060a9414b91c30b0a187411f8321128e16a41c783750c621a0c16a85cc845f408c1c7914b10d508ae115908b05621564290822f047d156611581a1053e1614253861d0d0619dc1c7842b07e60dd449f422b8b0a129c3e4822b0ab208c42b386ba90df070c4b2410784ba096c083903c8d772a6448086cf10de261423c89c313ee33044f245598456161430e82c30532097412d8fe3020e40f48f2852108a908ae11585210b06155c2d28585094e08fc21580d70ff108b61728a8a845716142538a570f920ae42c284a705860a4c148831f0c3a16140ec822b0ab21aec18f822d212a2482116c22d21ed08ae1618293063e02c430e85850d76298c490822b047d298e1618291002e40f412a8163008e00b4061842a94b70b0c14f825c94af2a644e7847915292136354884c8d3f1a7c1304a5382060962528d03508d1047634d811c8d5b0f4c215408f82b2023a2a9c555071a1fe40d381ad03660b7c2a991830d5928c618f82930aa528be69d8d3904ee35223fcc7f9085d262e1c68bb2919b005c1c688cd08551fe61c687f88517262c1458ecb0a1a3b1a166c293059a1732516c31d04b1223e740826b1e410e16447838481d30c74074433386661ba24d5ce6f028e366a26bc4d71a9e1c224c2ca99135611e44c24a2b84b2178416f4a198bd2100250ac69b20d9073e0e78246941f1b342db490195322c1c5298b37165a24044d54a0b83ae052a0bcc1790c72382c6558f42940f0a1415c417982f23d1a013cd611ad635b40138d62940318e46b9413589ee13a409a46b7806e01046a543f58d6e32f20cfc1a7033e062a165c3f5071d0a560d282cb052927fe75f89178c723b0a466c0d107f514ce41e891708f22332068c0d10a6527e62a992230b991c06387870093eb378c63d8e028f9712ec0a5417982f2383a1cbc07301b60e5a1bcc37907ea0fbc3e549f18a5a40124f3c5e12231272e58f8b0713ea239459b42d7836a0b5c490413982720a524c5c28b0a3614447b840b58d6602d21fbc2590dde096c08183f723111dc6128877093130974096814a930f0c6494140e1813a03824c0c59117612036324880c8c434624310497f87ae10ba42fc4551fc60b0a426c6b10d721af442f46a5909a0972351c3b3076e3e02174cae715720ba45564561830a060436142d58ac20b5435286a292fb1d6424e918092c741dc57c4505809e14b44b141698a0a006c00e816892f726844bcc09d149125de11e904c8e630214398445f8152029c22f49758ec62b1a4adc23d12b5230e3688c5280bf04ec02f40d5876e25d202fc0d500bd13ee27d836e8d5f1abc4614975807a046a4b9cfc71f9925c61939079183d25be55c8a7718562af24b6ca3d013a265a29bc53710c125ae762913b232925a611e801710c21ac488c49678372262a4b2c1c7037a26024b1d0430a7d250e2fc8605083502b622a8465128501fe03f80ac92c3281c59c8b43061a2d6a2bbc57703d9257e34483c892bb1104231890c92b712a4058495984be0b0a4abc6890b0925562e0853092a7129c2c24951820609724a6cdb51299253e2d4842a929b24fc1c7494b84c60c3a498c9311341) (q (ReplayFast.packedGroup 6 0x9ec171823d06d2084c17e822c86d312a4226890906160da42344691800240ba2edc0ad0bb61152345cad315422ad418689d48cf7188c41046798f122b022edc46310a912ee487912e85cb10fc065422d8dee12ea099c2e5026608b2097c455071e04bc2ed466799422b1231ec63d013e1c4c7d1870b0cce36e46bc875f1b8d199e59180688c7b01d40398f0e8c632adc83b8ada8c570ccc0a3862c8c0b274c83b89dc8bb71f641c545359a7a00346cb446388c614d42ed86308bf3000411e88ee8be32bdc23c8afc8bc334742a044c989921d543b945958592294a276c61d238620ba0aac155024209d431644cb8d3218f2169c23d01b61bdc45682d31d8112ee51f8ad114f241f455a44ad8d5622b432b86dd0d210e2627f8388892713dc7fd913c892309944834461998e0f74199c8c70c550b4e6d28f5b24523d2a121c5f11e763b741358e9683a730d47db415f8196057a0d5c5ab08c106865688a3f156a29e445686f720f9022604482d3241a248202cc103035500060798059095212d40d090cb0002074c11e82ab056e0ccc24884090485124602c81d3056e12a48a5878e82bf46d444d4007800e057a247c27122dd121e45588b8889328fc1788ab487c7246475d43ab9afe407c6d4435d9b6235c2121c14b025a452c1c7855309fe0f8c33a866880b303cc02c422f894e10642c241ab92a246243cb41a991da2f24489418d81f61a2a0bcc4930115057635183b51ecd04ce55382eb147904be23189f8824313b4656405985560ac4099805903a6052c098902303420004119812f0242102420f822f09ea13dc10a898902ce412425c4121825e074c0a58233056e04cc02c8131025a408c84581a1229600040a0823d02ba129c35786f702423b047a28da506ba3baa0aec15d09721ba40b38a53110a474c0bc415d884a1c64055815d0a7617e430286730cfe12b40bcc66711e5057622a83e310be05e47f18490825f074c0a58233056e0004023813301560164098812f025a408c8a5823d079a1f2c16c815d08123e9c27a83a512361274334415d951a2ad45508ad114f228fc3558ac7155241f44fa8243001904ce15581d302960cbc0989023211606848a5800101b60c3c18284a71e5a195c7f182b70d1a1a1c24e828b0b2a04cc33388730995016615582b103a6052c24d84b1082a452c2018419023e08f415b82330d5e132c0c6805880cf06a40d381030a75019624e815c80b306ac5b6400181e6019422981d3093e19e400081e70342422c8a590230296432c0818779095209ec4c4825909ee13f427782c900b20d6c20483a5097501660e9823d084a21941b0801307560fec767878e800319e40328453219612a422684b50bc20e3411e85311f1e0cbc0a0823d01b6019c15b82ab060e17ac54c82bb1a6611240008058889317d4243844916462ea2033cf8f02fe2da45be8067233a360438584590e8e123a2f0c065096a12a433c845303a6422c11e8425229617840e9914b028208f433d82b70556132a33dcb690dee17c474b8f3b190a3b7233cc4b300c9112e286844a8c3f17d476c85131db517d6288850d0a163b722f5cb21107a2cda2f0c5210b0616948e192530aae0044886415f82be106a032c0f300c90f36515898880cb019405581d3029604b484590230ef2452c2298141047a0aac15b82b104660f341ab835906b6102420f85eb098e0b0c52d8fe304b2178416f8167040217d42d4883d14ee2ae484692388beb036c22e8cc50bea23fc7ae45f58c72245c2858da716663bb21e6c233056e0aac032845303a6052c84590230ef2452c11e8a8d05861e3c20684d1079917ae2c191e510d9124616182dd045907962c2861d23ca1a7a000c59b0e9a00046e18d591b2a489c6a240658556079202ccedb1c86016475a40018e521c3c032805100023a1a22ec9631585079619781e4879b26248c4884e83cb0f341ad835906ae074c84590230ef2452c0d08453028208f406d82b7061e129c33c845d03ca2d042c48081071a1244263459b83e2281448a44919f1e05fc5b48b7d00ce46746c0870b08b21d1c226848f9f1638ac8188ed688bb0f3484581d3047a06848118779061e08cc22e89890bba21542049188890f18e46e3444b8c7217aa224c6391db9111e6e28d5904ee35ba1e6c2b70562074c8a5830f094e1e3a033c17f00ce2df2143c1b502061b7a0d5c28716a62e8c5378b15172a1c140a881aa850f2d445b58a61161a2d1c5b18151233606ae0dd921a831b074c8a5883d168904d61438858821b0a1c24381bf135903460d6810d01a103560db8966816b23ac00b8455026a1b6c2df80d5034206341c78525016a21f20c6c5bf026a1b6c11d80d5034221c425a849d08aa104c203841d056e112c01183a7003a03dc27481a102821b6c475829f046a253432b867b110a0b0c0d540d5826a08ec06a88eb002e063493682b9063e18bc5d985f50a4a2eba0c6c23b026a12d420e81d90b7e1b6c24e8455080e03540c6864300de08d4444418d85720c7c11a888a826b08ec2098407083a035447580170b8616fc1e684b9026a06842484135826a49b40c687dd0c3e220a09ac45505720c7c43881350a4a166c162862f125d0f362df85c3082610741e681a1071e0adc22a849f088e0a7c48043cd8476035424f830f08aa112422384410b7e) (ReplayFast.packedGroup 6 0x15cc2db8813016e070a160c9c1083a039214ad1a7064d0a2e4518a4d0b320a1a109c6b91fba084a143ca4d056e292c52689c101ca10145218ecf0bca1ae4208923b1482293c20081c3892e291a072ca4904ae0a1c52685a31496070c4c68a3520ca1b4c2c588a511421f8c3f487ef1ffa2e0c40785b901ca4562143c257149a228c2cc425788f22922109ca4507ca10145248213149a11d4117c2b7138108b620f898c842711e452186b9138208b41098a48845b101451f4213947e3f742398a448417071c05f847913821b3c2c586b908e6291487a836307d9070e11e8a4b0386162c23c8a4d147e3b3c2ff8a4f082a33b452040e58a16070c25e8319017a20b480c8ec501ca013c296854d006201cc2a087fd1f321bac03c9105024e1ce2104c001205e107c57641e584b2096c011920c836b440c35d41ab8a9a08220d0cbef1129064e01a919682ef17048ee415f82be05dc28f82a5032623ac1e985c123ca1f24356419382be05dc152851f0b8210b43e486070f21060e49a83db227212bc21741778b82059429882ad0ab105960ab897e82bf17040abc4a7079105560dc809d02ed04ee1ad8046826f42648488948825f01a48208cb8820b08e4119841f094e12a411e81a081a7373c3f68de28197164c83d408985820d82037c37d05c901968c78dae80ab35bc0a38e428043017409f401980320084032805500de0a4414980ed046603cc07a83d7036a011c11e85850c3a248416b816302be1a0c4fc406f80aa008400c8001047a08e4076823301ea0ae435284f709fa13bc2ee85810c3a100c0d540658042019400c823d07a614843fa85850c3a47942aa80550b961a0c518405580320084032806f058608f42b3823904660a2c2f5402180320f5c14b80650506022407680f50206034c0798233019616cc156806f003208f430e91c300421024341890309da04ec143820b025d008614b823d0506040c02385b30002109408291170e320a1c0108055108d041611e8425052e187413082ad0156000481e8163005a017c50440cb80ca0a0c14b80ab00de006411e83d30a42187407680f5020609840f281a502c604141c680cb1259041600080ad855a229a044c019047a0f22037c23d045e0062032c019047a14c202ac46508a90066037806500aa03d4079823301da08e404482ad054200641c6885f12c900660008a8d05863f8c52986a5052a059c27b84fd0cb2006445487a7080612e2044c00105fa1054204838d0ca2011c04482b914ae0b0c0aa82911236022c0da40898156000414b828302062bb41be8455005a11942be918280df019407a823301da08f420f840d00de0ab4150816480df129c20c841f00ca03d411980ed047200040378a8d05720b0c1488103011240bc8c382d704be4464243813680df08e411980f301ea01942068419083e08f414b84d10c42055c256813680cb015407a823301da08e40c18193015a0ab41508ecf11ea0e342928409082a000408286d9104201bc10984ff031e188c26c81b50aca0194045410580021ddc02e8455020a119409f40ad80aa064c1c68415030603d407682390159084e1c68409047a219c34284ff00ba063c49585cd08ca157452840ad800202b4109829715da44b409e862f0d7e2152109c00105720c0c2d985db15d902b60008aed08aa25140564193830608e49154183881a107c02a80f501e608cc07682390002060c0c982b90dc649ac47a86548327084c16283831756124c1c24183881a106420f8193223e0c0c2688187030612640c784c88327129c1718137847a08b202ac0f501e608cc07682390326015415682a104ae04dc20a88f5102a25941618a5302ce0a5425c413780022a34161813711510a562ef861884af08f420f840d02cb1b8c02c82c3151901560c980f501e603b411c800100aa0ae425b825702c9022614880890369059600082b914ae0b0c14881b505b61054204865102ca262c57641658156011c0b2815484af107c00082b9176640ba02ac19301e603d41198239052e095c0558001047a2bb447788db114e0e3c825835b02ae105420483a3138a1944493805508f2031e41e8ac280ab2b945518a7f14922bc42c880c7062e048c02a42578832107c13184a9094e0b4a0c9c0f5046603b411c8193052e0a8412b829485b700049074295852a0004167c2c515d90a561488293036a0a540c3830484af03d4076840d04260b1420f8690842708f414882130dba1dda109c29102060b6c12b8876832703cc07a823301da08e40c982128517000411e89cb107a27b458281c31d45084e145922b071e0a2c9158409082a000415c863305c63e3c11e80db059e084c8fc86a50b2a04dc0da84fd00de211c18783a902d6181447d84bb0c7a178a167ca9520ee2a2a145c001057218cc7c7823d01b6103437180590426107c546421396fa05fc5b4852b00a201a42fa87f0832703cc1198239055a064c109838f05f9084e2068419083e0a2c1718001047a036c5638ac90d162b4453c8ab508c21c141c883e683270f4407980f504260bf420482e300022bb4825835b059e0bfc22e8193074619442998a7f15ca2bc48748aae859f000417185f90ca208f4167911f093e14cc4cf8abf225e238a167c30b0cbe12e44338719059e12521b4c479225d0bf600088a68427106420f8691094e))) (q (q (ReplayFast.packedGroup 6 0x16c15e80b2864f1d747dc825c86070c0c2268ed4860700cc181430b80660ed46f6847f089a0e3476a8ecd0607015422c80fd0f021c248de415d9d160c2c711856702ba3b4428b830308a63e0c189c17310210c2e079904d06163d9c74581891e9e3b44138916a86173a2c185816b08a611340c48f831efa3d3c33286531da10c2e07991f0860711347be41738e9620743a6803f04ee171c0b98436835f000411e9122829f02ac0a741a18d1206ba0cdc0f3060504d61a581a080cf066c033410d821a133409a40d5837a035216dc23d05b50bfe131885e83cf079c3b842fd832a3fe2172c0bf02a20e4c0aa872d0f721f5c1f5869b10490b6e1eb826982ca47920ffc147050d07560ea86cf0da22d1a0eacb6f0dae2d220c9c2771ee105263a78c1680f33a5472380791ab903963ad81aa80f3395c0a480e51bba31ec74283d5071a078c1f08e8f1d2e0cfc2a58ddd18f63a14022852d009e00d48f087451f3207fc3a6870f0a22401462b8069050e036c0918269195201e472e40e59cae052401a91e10e92201c3a687170e8a1e7c28880e51d2e064c39d8e8483270e340f18e8f07a245a20a4c52d009e00d48f087450dda3a240ea90bb08ee0dc2072ce570a22039463d8e8481cb00d40f687471f461d14376804f0ace0f4c0c983dd0292036c74a83430a5a478c31d89f108ee16b485b83711d120e340728974804b1e4c3ce87951f321c4401242d78a3a0f7216accb51a51092e327824b21d5086649c8219031507566ae82db1d11070e16a85cc835f0754347823900321af40d781c3055a0a0c8c284710411075633081d50032098c1c6807122d62f0464085a1191107763118395250106ee0db81bb13a505a618b8313153d053e3bf903c82271b541898615102e0fa207cc60d0ac202c2030c00900c2044a062c17500c501fe22c80c480f73ae403d8f2300860b5c79d8517213a0bf203dceb905ae3cec28b82fd0e8e3e8c3a2875b1dce07746678ccb01f2380407983d5008a3ce4296814f1e56078c798833f0a961d0c736803f19523c1c414901f0c9e01ec11085ad0a7a095c362860f22da1fdc8f585d30586439203dc14f1e56078c79882fd0e8a1d6c07c8e0101e60f540228ca91e0e407c15d807b05ae3cec2a5838d1f5e1e7c666842f08520f941f983a1090212a425384d309a21c7c03f887f02d1053e17e87450dda053a07cc3d101f236620a7cee7089a19bc79a40f985ca3ae401d82d71e76145c17e8749100e1d3438b87450f3e3e6477391691e62078c7958129043a03e438c8f0681f3332c75c82fd0e8a1e7c172803b0e9a1c5c3a4880705ae3cec28b91691e62078c7958e6d1f323b9c094833d009e00343ad915d22f23f04945821f04420c2c0a781b901f210d216bc2fd0e9a1c3c3a28ee71d720bfc6cc8035009e0b5c06d806885af3b9c6cc804f1d7200d42e083d30a42479478383031c020b9421483e51cda0c2c79581e31e620cfc16b928a86173b9c376836e85cb3ae41c68f2b05ca3ce2181c3d30b8224dc89c804507c20f2c8fa921f095e233217fcf231e720bf43a6879b1062366217ecf391d7214447fa8e6c85df1164028884309ae01a2172cc170e8a1bb485d82db08ee45c2050c5110142305a16dc51100a2064a16bc0fd089a3cd2052c0731f2e1c54403915d014a0bbc94642d393e6305a160c3ef071d038e0718ec502190a2e2378445110d0a263548ed2850f013c0c942578a2e15da117ce6507623982116c8090781082e01d8c991889059610585c10a4223ac0b24213856208fa105c20b0a42147c00c895518720a0a105c51f03ab08e40e1c00100320c7c32182b8829b0bc403140e5a072161205ac23d0169018e03189c10562018c4e0814d1492129c5278001131a28f40e280e5149a0aac51b8487065217a43c38a3f1016104420e8a41149615cc1a7414d80c627040a68a4508e60adc526414d80c627048a58063138207540eb8a3d107a2922072c22f00c7018c52480e5107a28f2072c0e505662932072c25700c728fc20e80e5146a292c0318a4d08220acc5208a3d11ca15cc160406394961b340318a450c26039451a8593063213042538411092e293c5208a470ae62032072c231147a28fc11a81c3149502de36385732261018e0318231045a292c51f820b149a0394371862300c60c842e68349149e107c4c68405148606fc51e821308222902031c22d1496082c5268a3f083e26342028a430b2202fc26181bf114a28d418c80b7147a1b541508327222a116c3b2906f14721e3403080630a16153409187bf0332289403c840e816f03942028a43083e263431186e3063610442e68a410692293c2b986c7029a24cc4098363016e11a42468a46845b107451f420b947e082c20e8a4a8417082c51e8a3f038710145218287148216440e1822c850f104451f42138b220a22105ca3f080a290c2088a41054a28dc2538497149e286452340e5947e228c1438a4b01ca166452640e581ca084c000828714961074524820b14850a1e07282131486162c2d682870d9a0a2c52484111482129c24b8a4f148e15cc05b90fa851716b414380e50426290c000820b841626320e1c0bf037e0a2a072c9c101ca070c160c4a7149d0a2e4fd906f0f1a1c843df8d8701c5070e4e080e5080a290c2088a4105160b0452586cd0b16) (ReplayFast.packedGroup 6 0x31820b9c17324cd0f1626184bf097a2b8c2058af0802b00545ec439b8a322f7c3788fe685b73f5c62d42d38f762f7a0a4c51b02e5039e07985c10122159c49b91390d4212fc0c881970d2e12f425784a317421c8c4de400b801634dc0a480e7183a060e2e0818281cf039c645419b8b8209a2073c0e71a2e0f145f5814903362ff4169419b81ce345c00583291a6d039e1e2800b1a6e12fc16d8cfb0a4201e4645844d1a4a495c07387c719b61eb48fe819a85b72fac1d9839b0f3e1e4c5f98d308293002c69b814905ae345a0a4c1491a61066e2a88cba82932fac645819b197615440a487b28337066c0058d3705b623aa0cdc3db183a002c0cd8d3687b7322c22c8cfb071a2fac169cd071a620b4c62d43c59916002c69b83db07a60f1460e8cfb1a2e116628e82a8888b130c25e841d080e2b920a1c4bf097a2bc2005cc8b001633ec9008142887b130c260925487330ec41cc41439a1a2faa005cbeb006a145c0a18d31098612fc26086ed0f3e1f0c7e18d0703c6345c2a583a1001610ec2268d24851f0a3c41644379a76359c1db8d70886b34cc54b418381e6060a216cafb20ee2b12212c01100361622207c1c52481100e591806a880310142a943f784d6406a1f9c017047e12241ce41ef83de166a0e1c26b00f5014e02981c281f3014c07c43ed80a61cc20dac05303690e26029838880b3014c02c43eb80a613e21f4c05314a50b3602982cc815f014c05743e780a60fda1f0c0530ac10af602982bc8797014c49f43c980a62572081c0530205061e02981868783014c48543a380a619f21cbc0530ab50e56029890c8727014c438438780a60e1a1c2c0531091003e029800e8707014c27f437180a61bba1a8c0530d850cee02985d48193014c064433180a61732083c10720ad0b9e03182e70ccd0c8635885ee863f14444f8431d895210aa077c053039603ba188c5ff003106ee73a8e391aa20c44737845300f218e40dd8e4c863718e403c431198f638e2177c03505dd0b5e0b2832885ab45c48de8477197100660298018849f1124546422d82d6043c465824e844302cc76c421f9dbe407c77740718b3e253a029c07100a506ee01a866280a706ec0298be91a5e305c3a6870f178e06ce02781998a0201e2029c1bb0366087c5ed803503da06cc029844d0332312a10fcbc70a5a06ec18f821f0c86217431c826309c5087e5e38bbb04ee18e432241bb99122f046408bc7069230820d9c511231906660b98d1882ef09dc08a41278a2e0cc2038c45300a501a628a822d1f95014e0298069024e01c45e089550e762f82034c053238e2f1c0278071006e049c18f831b02ee066406d800106e201a431987110f3a0ae413182811752308439b8c88833301c48e3812702ee066419084aa83332f1c29680370b5a2c0c29f83b710061d3c60b85c1190d05de640819901b605da0ccc19902ef02448ee81770b5a304c69482d51fb106665e3823d06a202442988c12824f0c748548383178e01c436081b30636049c64085c1073a036c16b4127863a159c854805307062f1c0278071006e471c19d86c103660c4418d8c7b175a319c62f80730b820e7406d800100d2327c1b887eb0e121c3410f82211f324a2c38a8a0f197a049c04f8813037605c40cc438397822f3418e90a91796471c0298bbb072e05da1b8c04f006e143c1b7c52d0bc10c760298071063a336439d8c66863b0c746438c7b00e10c76038831d06420dbc2a3854d042a1cec62f436f80e20edc01e836f0a1e25cc038836f0a1e0edc18e831b0af615e433085ad117a2aac8ee800108321054056436f9a5201c4640873b00a50d86215835708590d3e42688c88693013c280863920821d7a1a1c3ef1fed0cfe1da8fd2816b208c05a842a867b122c8c0405d828e00cc02e41d381fa074a194c5570b820f142c1412f80a204ba189d18124fe40ea051c33d01450a3e147876686172a3c17b8ae084b7164c11241a18d26132a0aec23d03421612078c3df23d503ae22980e900b60574075805b01e2078c6d940f181e2016c0f1844d1eed05760f18f7a81e303f40a38c2f00b6078c76640eb83c63a1a074cded1bb2114c717881101d2113471340e98a2e05ca02dc15d07620ed402d85170166385c22684531bb2389c1898e2e816705741d880b300e2016c1d780e91ee2096c1318e8104e209ac7a18f210bb247ac07880eb1242150c352430384fe108212dc15d076202cc740805b02ba0ec405980e91ee2145c6d5803503e21d343948147143e03f42278f6a81d305741d880b300b63a0413b8dab127605ac0c48f43202a1d3439480e8822b00fc408916f106a1d32059c05b0a2e02cc229844d00f23e2422983af1b8a051c07980fd08a6123c8f58f5c81f711347aa40e9828e045a059c3af089a03a402d80fb1b7e03cc0a38277016600fc7e791eb1ea903ee28b831281d30ebc02d844d1d22356407980fb202a03a207dc5c70e96207441f80e9a3d639d2059c74d0e5249a408b4089a2de002484d405d81f6172458b405b82ba0ec47638d6f02ba390c1da8ded08a60ebc18584ef1db6320402a83031d9a113476a80fd00ba42c4420872500b61f0c22b891080bb114c76d844d1daa171c07e8c810066016c22b8fb9087a1f343958841022a098c0b5825d04b6328c07491ee80b70e34022808900ba)) (q (ReplayFast.packedGroup 6 0x28740a38bd2832f03f403a81890336064426184bf080a104420e84af130a33d424c8b8f16ea15cc5c941919876130c25f8191080a104420f8197092e2dd20cbc063098602744ce4191898612fc25e8191171a1104674926117a5064600585e50d3a06440cb8697097a0ff4204837519be0a9c4da8a6502ea33543468b850cd600e438e42a7881212f44bd419b831203f426084bd03360a9c535892307fa10245bd809d13750a9e26184c10822107c2028a6716e602744db419b831201d426184bf0982066c2028499170d066e25f84c1097a2e6449184a10946101c5bd8b9f0b0a49dc5ce418981fa130c25f84c1097a06245b28b6716be0ffc2068b55135e027424c8a5c8313062407e819b03a7130c25f84a5092e297c5b08b57081a02744d8419b831201d461d80fd001612fc26084bd14c22dac0ba8cd50882126c6748b5924ae02743e289b30fa2000423e847b021e0a044f74189897e12f4254849f16d505ce9308cfe822b316c21e8bdc81fb03f45f841018ba204048f340fd80ea301c020800b089e303c92b86f50f3207f460a40e78a1e416c92b407588a6002a00ac2db1881002e00a844d001500e626084bd028e139c21e400b801612fc01c8075189a346c019814703a609dc6414075801647ec3e787c324c60454623403997b2002c93187c31032002c2e38bdd177a07dc13b8bc2802b12fc26084bd0072039c61d801500022f4c0a38075144e110451140758002130c25f840d092e286a00ac015209a01d2073c0391876002c01c8ce924c61f0c40c85c701ce07dc67740e78072002c13b8c6e802b002c00a803919ea01d40c48cd50cca12a425f84bd15e2128c57d4077806e01045de403980ea039c01c8077177a002c02082d317b901de005803721c205cc3c992650dda10f461f8c4300ee311a01cc00b002a00e401b817301fa314201cc00b002a2f8c1d8803917b901d603a800b180e2fc402082d3182905ce26084bd21c2051c40f40fd87321eac80940e780ea005400583af07b20f0c60c8c07181a0e643cf87931f7e2fc203ac00b01ce066c2898075007a0edc1aa82a901fa342c1e184bd02e6125c5ac4173897e2d5a07ec19b01ce01d41db834d0936129419e407580ea11341944075854e002c03a8d0b24c61f343a78c43102231e203ac3290336002c0b981e300ea498c3e6874f01fa40c461140fda4c61f343a784c3097e204407e8c7306be2f0a03ac07519fd05ce3d487a50e9e1bd493181731022311a19ec4bf097a2daa194c2a719c6066c073800b18de0ca41d783db19d20cf42458cb107a61d143ad915d05760f14661918309d22ecc1f7882309a20f221e2c00b18de039c0cd82a719c60ca41ed8ce907a61d2c40e848b098612fc25e866d0ae60f145d08b8f09521034536809d137d0f1624583c487b7498c93c87cc86530ca467492630f9a1d3c1e9c81118750ca625f83c309162d5a153c00b0336130c62a87af054e1bd49318ce906520ed41a6c4bf069a125c56c434d897e130425e927d16f50ca625f84bd0936129457842a7898631543d786f524c61ecc3a7903102e5066e00a8be3002a066c67a8015054e113468f42a7802a4984628419b802a002c01e82d31a55039e073801500160a9c67a838d1a0a066c69542a781ce002c26184c1054e0ca46778d0117ba01441b687a50dea498c2268d1a86530e3467742a7854e0e3400580e70c72130c25f84c1097a11ec3e7879f0f8631549318ce319d20fbc2458ae2854f002c0738639098212f40cd8cdf08f61f3c3e19263089a33fa0cdc639098212f41534173889a31f2073c00b007a0b4c0738015033605cc1db8d2a8337130c25f84bd08220ff424d8b8c82e7130425e8173080a050c2208b7a82e7130c25f84c124ea2dca073c00b007a49941698d1a80eb316c68d40158016039c00a807502e614641eb8329069a00f4154844524ca066c685434d981e499401b8bb48653005403a88eb098612fc25e841f08122e3422089228337155c0b2858280eb148400a80e700160e3403a8329069901d61c683d30a42130c25f84c1097a066c6058d0100ea18e423d87cf0fa21e7c40d8551074232cc27291f70cc2112a0cdc4c30982066c62d836d00a22f720cdc3d30f4a1e8c3e987ad0aa247ec0cd8cb6869b130425e8d0f19fa18e4153c7c118b505ce00a800b19de18e40b9841f11d505ce00a88eb002a130c25e823d082a10242c289230cf62e5201cc4c1097a18e423d87f3069900561538039002a039c0058c3b02e62fc216bc5bd0b490a9e16b8c430073005416b80e700160f6c22c8039054e338c169c4c1097a0b4a22dcaf1093e018a153c00b01ce0b5c00a83db0a1a1164154845b0e960a9a22dc45907b614341548075098612fc40e845b0f660e84272846112aa3352230c27503ed116e28682a90e9e0a9e4aa8cd5054e31ba22cc3db180e0f5c020850d18ee170440e85850cc214c460082750c7217b21edcc151a1e33bc0b9c51905510056005801505ae313464188110b821d143cf83d30a4247946878551196d005600584c1097a00542268c470c72497a00ac00b01ce0b5c1e992530a1a113400a8bf7181e05cc5da40158a42002c25f8015022a3edc1ed87cd24e631e208ac50d18fa09dc0a3811487b712fc7db87cd0f8e1cac3a787ad187a499c2a88c6923fa) (ReplayFast.packedGroup 6 0x17ec13e841b0276001a08cc44f11ed001e173813d000e20ec3bf8216800b11f43ea87d30e561e642fe800520a2287c47e8118800b00141a9923283af075c15281dc83af075c8a541dd8bca129c24b841f083a12a403185d713ae2a3c0878add15c22b6436382f721cd074e229838e803f27f450b801f1421069e2548062833b09644f3825c831f0cdc374418184ea39120b2c27104e601e20afc89920f505761c1838e81a303441eb815c81a30f5c0c2818102ca09a41d1862507ae160c2ab82d70b0a19dc30e85310856005c475815f0ff211342e581a706b603420c2c4a7130906062c289570d1e08aa0bbc517041500268b7874d0012186a041c08307aa05a602287fe82c718e43af413f816225d418788ad1c1604fc7078de301f206ea09fc0b112ea0c3c4568e0b016225d418788ad1a7e16b409f8c6302c6142428585871c19058e0b18285112237d20b1cdf523c60ae44008de302821c0209fcd3f0b5a18cc28188011bea1c3c0278501037504f6173848702c629c420d8211217104460e281bf13a50436286817681f318e401f8277102242f43a584df103a07da071c27b0f2d01de03b82d10709036606c80b5056e0a8411a83d902221b8411e838f03ba18348fa813f01f1036605a83d912b6208a05ac23b080e102c91540af8da2103a013c23d082602c42e18027047a104c20382a9031e08d407c4027846a08f420991eb02220e342098407083a16fc2e180af047608f430680d911d617f48fa816b002e0d8c048819d06f645440868185030203e4029811f031e119409e83450572098c3288169016a127c25a904b0a76218445b8995004e06ec0e982e9017e038c07b871b17060afc3dc87e905b62aba0cec23d0c1a0e2c27584f7070603e40ce829705220b4a057c23d0b861074209811104be13ac27b837b070602bc0ce829705220ca2057c013015d067611e91f50c1a067409f82ab13120ca68f582d3898e0b0c339860a84bf08ec040838d047a23ac2fe85c30b7e104c8fa860d02d61074203811101220e2c8a8810d04be0ae413182d3023e11948f5865102d202d4825849f096a14ec4b48995116e009c0dd81d305d202fc07b80e3057e2e0c553878b11620cb2013c367028e009c6b242d3802608f4057425f802604f405741118566044411e83d9016212a4915411185a625dc37085bf071a0e4c20e840707b208f400b80b50c7e17fc301860110c247fc319823d0b5a18348fa838b04be4544159811085b7071c2d884cf0d922b9a088c965117a22dc0d481bb079e26ac088836485a725dc20383d906f60dfc11e82b723ea08f4150823500420f82154c397078e0d0a153cb0d12e226ca124c3d108a908be6e48e45076a38fa0e9c22f1cd5066e0a383f6832f09ec3ba4191806a29620bcc23d002e0c1c1908bf882e713cc1a8414f8ec63f6200dc68d0026006c01183ed029e10820b6c2390bfe09f400082b9089e3ee41044113843a0924244400b8016044a0a1c00b130d045600588e88203002c47340fd80162a2207bc00b221103be005873c81cf002c38140778d0219d41984025809e14b40124075826203ba01cc6a70db62fe200ac2ad05421e5a005c00b002a320a005c01517ba01d4005814700ed005603a8015028e002c02081fd17861e743a7850f1fe9005603a800b0082130425e881f03f9002e03a80390016005466f8bd708a205ca00ac01517a60054005807524c2113c6744015802a039c0054075807200540058075187630fc073c523071a11fa03ac075089e002a03acc4d177a311c00584bf098220c43c98f990f8610ec08080f700ea30c203bc4c1097a207c8b3403981ce01dc08a86ed0f260d4c2878c4d00722f72073c0e717a600e461d40e78016039c228814281cf039c3e287a10229039e26184bf0982495c080843b0872002407b84df06e61ea437e800b186231345de80758a760a1465e8c28802b05e400a80e701fa01d401e84c3097e13040b6843b0872002426d91cb06d905b603a801501ce03f401e84c309821f1437a87a10f3205b41b54179802a039c005844f0287311c01c8bd8802b002c0c8801509a6113c1e184d100ea0d2c07e84c307de05e40b0800f07060e1c200841d12ae050c6238bd91a3e051c1db8a0c8287002c00a819107de0f0c0b084d109a605e40078387083a255c03a80fd032e31441db84970285065e005801503220fbc1e1816109a2134c0bc800f070e10744ab807501fa496493083b717c5039e005844f01fa01d401e8c3f19fe039c6804191802a125c07e807502860ecc1db8d13002a002c34489850952074a0a1c143002a03f426184bf16ea12a420281d28287129400ac4bf097a2bc424d8015097a2b6a00ac14301fa12f400a823d12f5005607e8197013a01d41db81430016130425e819b032226ec217895706ea314468280151a55066e26184bd15ca12f42048ace832f050c26184bd14d2065c4c7840914c1065e07e84bd028625e45324191898612f45348b77013a26e20c4c97b15b5050e24f814280eb002c03a8189054e0ff4203895719ea03f403a8189033606440cb82a707fa101c15484bf097a127c25a8ba50ae62e82154c4bf097a127c5bf42a7832e03f403a81890336064426184bf097a2e3415382a909422dda154c3af088a10aa153c075097a065c2618c3b0002)))) (q (q (q (ReplayFast.packedGroup 6 0x6650a88be80230a444494001803201dc2ff80ab020a00044ee8af908ee2ba403b8239002205b2055c83d0472041455f80010472274c11c847915860c4403bc077082a08e4082922a80ef08e400880ab090e01dc0828630815701dc11c8105096623e203bc105075e08e4008896501e6031c319815705a2006411980ed026a01dc06480ab0a6a10dc199866304ca04846ba40c9818e03cc08283af047200444b28019046603b400080770c7e190411e802b02ae0b4416383971426048491582d908122acc0af40ab81b60b440ab80f3018e17f408e8633026a04bc055804f06dd02ae1d780c701da03cc08282390022259400c8233054201dc09080ab0c7e19041cb80f5047a055c168817b08120e3c21380c882f7208c37b83ef1ded048611c8011020a000411e82e3060e2fe432e923d08121bdc116411d998e18ac2e2407785a204d431f81570bfa18cc11c8011020a08f406d871907820ccc1638cc70e4e0f749158527024210242d58076823308340da40ed81ea03b400882a111260062063c23900220414000823d005604644b2886b023a031c57c411d823a427c55f411d8a8a0bcc08e4119875e05ea065c03706a5004600886070031004611c81050022046445a81cd0002271455f82330195046600881cd035e04640008105138a075c836859304662a120ebc06305ea075a08cc001020a271483685930231073611e802b039a00440318209115a402c55a42098022018c0e68415041215cc8568ab68413073441e8ac4839b041411e912f082a2b3a0d7c23d005505ee08281ae802307341688105000203cc02382ad00320a0464e80ab048e056445380110411032e082823d0056032c53f415f8c6205ec803815e82f741dc4e98a7702f62b120b6c00100320ae40b682c482bf2afc0af81c113b9057e065815e85af468c76e41af847a06bc1b4828285a7275c087806285a3114c00c410d8daa0434561410588320412064c001072a0e5c1d4884701910b1e02d900084f309e483941af800206bc4eb41a38a22068c27140d181a225fa139c2c700f209cc6a542c784e209d46b942bf89a60012154c5730b6907260e281c913410a8e8a68ac2827b04f471d429b9aa609ac6c641578b82055a145c497119d055e068815704b325fc4af8018849314b464d41d9866a076206ac1330cae121a046c0d510de2202042c085011a0fea090c491024108b65678ad513aa28cc566421b8d1244e20b7c4830cdd03de0b780f68013145c0a38009140901be1b8825900de0fa20fcc04f043607e20a1c52d0a563be2095c51720e103a60748e2c805704ac253824915d600ac4ef814308ee2bf20a1cad102860a6c0b5802b13be107c4d182ad05660a2c54b8487045a2b0214dc02b00c6277c1248aeb09520a6a0a1c24915d600ac4ef8143053711d457b412b95ee0924575802b08ea277a015c00113460aa42538aff00562bf436284a9025619e4560832b0f1a018c2a78add02871044568412b8002268c15484a900c606e41248aeb094a125c1458af302a20a6c552812b02860b1a015c00113460aa425480630372129c57f824915d60a8c24b84a5154a2bcc145812b02a200ac0a182c715810aa657b824915d60afc15a82a8858f08c454042bf88e62bf2070ce3701c1092612489df0002268c15f8af70952018c253849715fe2bcc1638ac10056129414542c784920ac44ef42bf8492277c41e82b11581092612485f104922bdc41e82b3158109262548063036e0afc57f82d1158219e441e8af705ae2fec3c3880b0f1a1e0c01582c7214a3f4490e85e5076a10c41248adc85a30b441528a9705a60afc57f806310d20b5e24b8af285a72bdc23c82d185662bf215fc4a70be2188c91d42a995ee20f4560425f85ee097a145c00715b907760ee8a8e850715fc56f4269894a275a12fc6c905fa443a0b9c01702e50976576828b114d08ae7a18ee91b3600a629680288447000400b8424842f11346df421388a60a0a0efc4b512ed05de1da817680d30edc03440a38d4e0c82040c1df0145004e009808083231a34219418580860642037c23d03090046008806e8423001c4d241dd800e264a0ebc90520f5020601180810edd074e05e8c1f21261c6c34a85ba834b0bdc4354135826a2fbc6b380311bc906162cf859d218d04661198a76821b1b443668ac081df051c086408b87ea20c2043c0ef0ed2088a029c0010425001e04e8062800b10442538497080a06140e9837b071a001420f86e30952180c30085f70c46046400b844f0422106c2368327034a07741f5808705660c2445e904d024100162278053000e00140e9838d030a107c2088fb9229606ec10b808b03ad02ce0598e92842f0a0415c408ba3d618b2029c1d30822125c2028052800f074c2088497080a001c029d23d011646641f884d100a5001e003801f883e12a4826400783a6452c002838d030a179420884a7092e001c0ee81d7042e0a046b28147003d085e20881d32296077413181d7000a0e342f284a7092e0a0400f916b1355001e090844f1f720a041fc400583a60e340c284050822125c2668457000e1b9c254844f2296075c49d82110c5a331c3158271000a09f44e7421182c2022c8cc83f100a5082e02186b6827b010401f8d34800f0b8c0e9841f002e0dec1be8411094e12a405884870c12) (ReplayFast.packedGroup 6 0x10b422e82e10d8a22dc23c8abf14fe2b9414a8af080730aac11d829f2196072c4c48038809317047888049008b36e41638e9308a60112024c07500e605ac2e080491b8600c404f87130e1601b40a38e92809301cc0f0809b0b820e446e180df01ba3bf4024834b03c611341dc8f791f0e1edc02b80ff073e03f40b740499b8605ac7b785fd0092266a03ac07500fb00ec20e8adb047620f455b407580ea00ec2e0805b1b720b1c716838d000e3b647bc805110860bbc03b84511f0d01d611a803b080e0e4420e85c100ea01f4044c0e91c2e31ec6f6407d80c606f404e8189025e048436b8381218901d601d84071f3a018c20e8075047607f203ac5c11c5a35140748dfd1c2e153401b85c11c5a00ec20385ad047637b40a78ab9157e444412b406984b2121a022c1470b823b647c6807704ee2044044874d0e52045c0b5809d24de38b2019c091071e104c2e085f301da020c0228069082617cc076838f083a170401980830e161d1c0228221016600d413881e8808b104c2f98bf5047605a40ac87fb03be2aac16f86b10d4e1acc1ac821a8067170416287fb02d22fd431381d503be03642f980450106056403e823b01da08d401982ab039601d41e6834711790b1670e80510a023762019c2c5028e00cc4eb805b08050b1632880b381d2020c059424b8d1a0c3a02bc34100ae19ba0d5c0450c6d0296027854d00e600c403580cd0e121c343ad8743014a092c0d5426f817e26020f5c1cb029607ac2f942659bda37c46e48d3b0692377a07dc03b01f509662ff8157051220820ebc617099d03260dc80c8821b16b4086417982ae3ada046c141011900e601c817880df01bc1f340398dca00e202ec26f00b9041e8108106837b06f40dc816c82bb05740eb42118422129404b42118b820962068c5c101a1082e1088ade832b21140ca8eb0830b03cc75d413d8416061409e40a384ca3982000c0011261005e00b80a2839300040e440d180020342046c0010119076600081d884bb005c12e42a7800212aa0b9c00102e5084600082108517000486341dd80020772123c00106c101d600b8074847f00041f9418980020622038c00100e108f6000831c8473005c1a740f1800203c2119c001113904e600b8138845b00041ce422580021f2210dc0170a6d085600b8442841300043fc4201802e0de20fec00112d907ae00b845e83af005c4a141d5800218320e9c01710c5073600085a6838b005c31441b58002215a0d7c01709e1068e00b843e8307000411f402d802e00b20bdc001134d05de000899282db00044d0415f8002260a0a7c001132d04fe00b841a825f00044c841218002267208ec0011331046e00089a881f3000421440b1800210aa00bc001002d02ae0a38d3a80870a04631403d894e1294145402f805e366c2298da701f206ea017cd65005e03b4055874d0f3634fc01e81fc805f0f64058803b01da359428881210b5a170c2df81df0826101c0138d9d0a5600bc29f88030e9e07aa017cd65005e369c13b81ba805f098c08e8da51aca046c076833b18c6182c7fb85231b3e366c1d88043005d04861ec80b1800202c40b5811d1b4a03b46b28511023606ec07c8da708a612d46cd82830952113c8978da108f20ce207ccd6501f203b208ec11b000217040c1821b0ab1046e0dd80ed0c66359401f86631ae9041600084e111e210aa063c03b005502be31c81a28157144460b8c451a7d01a602d8dc2807708d401d84a9024100ee082803b05c601a420b80c680d304740828323047a25d403481d5107a0a9a034c105047a25d408e840b015500ee057810500d200ec048811d020a08f44cc8ad3118629e2034c323247e12d4127403b815e0414191803b00d212d491f4069807605ac082823d025e26640e2811d15a62c643c28ffd14f202f405785ad01da01a4288813f188a1d1c7d1853f23c614a411240698b8216b47528ec101e6378c0348eba8077170409780af020a0c8c11e85ad049e00ec7528ec101e6378c2a681351d761d8c08d403b820a0c8c12780ed0b5a00ea097c0af020a0c8c2d68719025e093c076817b0077144409f803b02be40c426e814e827f03b42888105064604742d68d3f1bea00d409f414f847a16b40a7412f896a05b410a816b0e3208040578105064604742e0923f18c603b42fa817b025e00ec0af8177249e3d4a0bdc5c101da16b40bd416d82d61c640578105064617042d684b502b648fc076816d02f703cc66381351d762c0c74e416d820a0c8c91f80ed0e32080408e8511025e00ec0af873b02ee3cfc92785bf0b863d4c30885230c15057e2e080ed020a0c8c08e85ad1b4a3bac09fc50511220504503412f81da144408285ad1a7e37d401a888d03a63ed2057c2ab023a2b4c082823d1332275423c8acf0816105c11a8ac7015612a400340ab93322b4c05580ae825740a4857411d823a048611d922a823b105c25382ad047612a411e813e820b08ec55a40fb800210ba079c4531d8603b46b281bb06923a72076c0ed02ae3d6c75f80f301f606ea076ce0b037603b47a180fb9d7e368c0a384531eba20ac07d40ed87b23afc00080b102d6368c07681ba81eb051c0dd40f38e763d0a076c51d0091036e13f8be68193027486b40878632021a063d077159d02ae05e80bf1615028e17188bd01460b7203bc51b0255)) (q (ReplayFast.packedGroup 6 0x64035802b025e01d4031406b80d6000a00cc0b305662a0a001c0b3056629fc0018019162901ae2528a7a80332a0c059800380060064158847913d5006623c82b101c5000e001811b016611e4158815e80072a0c05982b1000611e404f400380c602cc050800300562a0c0e382f7025629e432390b50ade11e453d88c51182026413c83fd14f9000e01586c901c2443c00180bb01720274888819504be071c85787e50f6a15cc1548e1300320efc1de869b0b1a1cdc3c9879d07361e7c3e187110bce0e840358477202218d2082c1c50271040603b81ec81fb371c6ad82771ae1039e03880cc81c3071c070400f801e0e2a054c4b100f9029e0dc81b702bd00ce05480a7034600ca06dc68d01b5038e25880b681a3046410781ae818305ac5c040bf81621bea05bc04113ad02c605882f9127502c649d815b05320a941188337068e12cc313879722fe030204fc0410966275a04bc269008300ac04b804113a60acc4f04041813e057c02084a7016d010602089dc812f010404b84a713b9025e0588097013e057c05bc063062a278a058c0410ae6277425389e2812f1b340af809f0082274c04b89c9198202c204bc3af013e2fd40af8007094e025c3ef8def1a8e0a1c6fc40b1846227a2050c2a500e5027e02084a913b901060208231124901060af887510f201040e386d3139a164c67689e301660c0425189db0dfe075c4e8408381060b02020c041013e15cc4f1849d13b5027e1d784cd02be2fd400380d1024a018c2ba87e50f6a0efc1de834b07220b1c199850f01961e4c7cc91271bf10106031815f20ca1f943da872f000e313c3698151108a1ad4171809f0ae621e44f18875139a09644f080a1072201041dd40a1875e133407d807d0eb20dd44ec40418ad615c483287e30fae1f9c41386d3076201041a9852f090a1e4c326905f0e8609d429c81a0813f057c00390650fca1cbc35a87b5189e0efc1de8391013e0bc44e982311399027e1a583af099a2fd4068916b198d026e2548104812b0ac404d8497094a025403982b1013e01d4015409f837205ac1698a3b15b1025603982b10136125c25282b315be0bdc159809f0e6a025441b84050202435428382311625027e04e914f02fa05440878a28812b0bdc1598733101e027c04a80b71721027e39a88370e5a1f5c2838839013d026e24b84a715ea129414c84a700e6054404d89d716762b542028b79017e0c2c08a409b894e026c08789e28137054414c81b9094e0554172872d15aa129c2028b3d14420c5c09180e7017a08c4588407585ee153c2b9883711bd01ce03980fd031d01ce0d3818902ee026c0df8073014210140634073834e06d403a8193031205dc1f280e30162125c04e807310721f6c5c190d6834f06245468411151e06245468405152205dc0d3809d032606e413741a7834e06220c9c189094e2a6a07ec189035a055c0c98323082203f20d6c1ad036b12940c441ad8312129c1088323032603f60c484a7090e0c3c07e81dd17ea38320c9c4a90313064c52b895305662a2a04cc5730ad2062436987410e7e1c443d8809922223ac405c8f9a813341943f48b830fc61ee40e3809923b228948de8fc88327254c0c7c2b11515062629c858f0e0d060e2a486490c9a20120b9c30b00c505be893804f10b505b669c8d57076a356a0b0c3f10c55022e0458c7b1e1a00a476f408b9d323aa40458ea6802306b4008415983263a020a7c21d0165041625980fa814b029412d4015802a0412090c0150505047e00a82a6805700540154117802a063a029c01500a5040600a8b7081ff005412340fd802a10d207cc015047d038e00a823c81bf005411940dd802a08b206cc0150449016600a8058819b005410440c9802a06d2062c0150ded02d600a85aa816700540c140b1802a2952050c0151661027e00a8b96813700544fb4095802a2e9a044c01501f101f600a80b080eb00545974073802a2cd2036c015230208948cc822c80d3051c4e34057817a06fc0804049829a018c56182eb05ee2ac417d8b00808b0054696802a80770e3c6da83ca807300541ec80b080670dd41be8172806303146a54023804635c2013c2e300d1008e69d83b51ad5005605a8235047616b40638413083a008c55c8a77029e2afc55b81c7004e274c018896b03fa00543f490af096a2b12018c14f038e1c6c5c187b90fd225bc857849d1589009e11d8023029e16b4063841d157e071c05a8ab9046a29dc2098ab711b223540a082ab053e0adc5458a9f15861854367802703e600cc3bd82451c6e071c7e4896b006202540664033838e4022013c59720d20a3c3b5811f0e423f840648062804720f42d680c7083a104c05a823515ca05b453f8adb00461e3439087bf019230ac22d402383920cb458c83250d962be4171825915f500562d680150b822e0c3de90d71f92431484c83b50142051c722401787be2fd200ac015082600ea00ac0150076009c019401580fa1704044803b080e170400a8f9d00b6011200ac03b00920edc00a838d002e40c4763401780760e346d5874d0e1e3bc402785011d010056024805b00760e3c01d840702c201d47ff844d096a127c1ac83a7074a466401184f509fa08d401c805705660a8415686e1002a225c00b80ec80af10742038aed131611ac23480010bbe1aa411d82e301c6) (ReplayFast.packedGroup 6 0x1bb403b803b076a019c03c864b1df60b540214067800a003413185c903ed00ee00e828100fe00741408067000a00ec03d40598e8a3e640144039803a0a0413181571f1e07bc3a68729000a00e402c80899e6e3fc4749405f80be06cc780405f81de017a01cc059003a0a0413181571f1e07bc3a6872900ee0aac152808900723fc43a488070e8a1e7c3768e5307a22adc4eb81c101163a2c19f823718a9022e22681e301163a42044c005011239a202cc01d05020aac02c807901130f440a389d680b30074152828104c6055c7c781ef0e8a3e643b6805905c60aac1568089049a0f4455b89d7029e449c1868ade81130074140826302ae07bc3a38fa30e9a1c3c3a286ed00ee0b8c14b82ab055a0a941e882d502c639441c6896080ff01e43258dfa80cf468c03f4059803a0a0413181571f1e07bc3a38fa3000a01ec07781631c9500ee00280ef1b9900e60cd8dd88053053c893401d803a00a4197845300e6001463d8098805301cc01d8039127a00ec0ab8073000a00a402c80890e76019a044c005053500a60398bef02ae17f400281ed0e9a1c3c044804f00521404447899b0df102265f781ed0e9a1e6c00288d70df248c449440679a7209ac69e4059800a07d201fc0d901fd00ee229801d80e6001400e832f058500760398005014605fc5b4807904da00a47254005803a0014058823100760cd419b829900dd00160028453007e00740788004803b016400e803b00e6055c0b2802f198a06ec069903104ee1d34776870f0c950076197801c80b3114c002401d800a114c00e803f807600fa021c1e31df100fe0398165037600bc076827700523bb200ec0b3043a055c03b803b00e6022400e8285007e111c021827703fe3bfa021cdd91ca607e4622403f807602cc10e8089003a0a14002803f1f1e055c03b81010e8a1d343a386ed1f321c3c7d1838d014a050c0fd8d7a807f00ec059821d01120074142807304ee3e3c0ab800502021d143a3875b1f323e8c01f8067040e18e40218663032e392200ecf8f000a055c0398fe3016a04043a2874d0eb61c3c00e80a104ee376474982071cb500767c7815700ee04043a38fa30e9a1c3c3a28f990dda1d6c039805901720e340528a2f040e007205cc0fd224e3c02044c03b01120a8414f8f29114d0226002803b016a03641e8808880b31d1c7d187451f321d6c0ab807304ee019c02c8207145e449c6e540b585920792052c02905aa3be2050c079088e192c77f40439f1e04043a286ed04ee0e340218e911ca6022e3378e8680ff058c6e5406784ee017e0b18e5480b33924014801c80af10142688058807f00fc51740438cc61c9c2958e50807f32f46e5403b800a00ec01f82a501660ab415584a9114e0d5c0e68071002500fe01d8017000900ee13d8005054a00ec0cf80b3095212cc24f806d01cd00ee002827b054a02cc14b82ab055a090401d813b06ae0d6405b803f094e00543f082e708ee094c12881e71166044c067820d042a08e201fc00504820ab41558297054a02cc01d835703b201c41c680ff01ae0364042810300be2bb200ecd891a9a05246c2401581ea00ba002c01d046200540398005007331ec1158271007d005600e823104fa0aac14b82ad02ae1494120803b071e0054085845503b623c4130846309a2044c10a865b06610056120801d04620aac14b82ad00760e3c0ab827d0a4a0a5c00e8231021611540ed8261022600e4107813f042a0ddc00a4039803a03640f38039008d00ee015810d023a2a8455a8ad313aa044488990a0803b00740398003000a090401d80b3066a0acc158804304e2059429d806722f6224c058818b05160b2c63d8ad31542018c08e89d51ba205c402b4043803a3f8c039800503761154033917b0162062c007c063021e003a01fce4f1d0200a46a9403b853202ca00ec2a50165003e00c89d4800b0cbc05c868d04fe3fac63d80b901420e3c13f868d007e0cbc06d81570bfa176409e81ed0e8a1d6c002853b22f622ec65182b9003a0aec0a08a0b022e00ec1ba80c9043e0a1c1d54005827a02e40ab85fd065e036c0f687450eb609fc05080e1071e011c346803f008619a40c885d91ff60a1414880bb05760954100800500fe02d410e820501160292002c11709aa001400740bb871e1a3413f830306123f1400e838b0596061a050c0b9065e09fc346803f0bb2028465182b91fc2212a050c32f017209fc346803f053e028203fc293059a0cc4184849f0e3d00fe05c832f01b6176413f815705c618cc15086410a7645ec7f188bb123e007415d83851b6a0e2463d803f0122036405d403f827a17f40f687450eb6038401f915d1e123c2c6bf807f1e19038670b8d41005237da05dc0c7023a2b2453a8ab4817331ec13d807302b204f405c80e104ee02ec77a40e184f601cc0ac80b91c9e04f405dc04f063e087408f40b99aa609dc6d740a59a8236b41038d7e814709dc0e1403f9d063dbc779803f0cc5028679388a6813b194400380008133026413883e28133028c0dd40758a9a2fcc146879305da039202fc05f027600b2035c42300f9006600c80030562057c020802b0566277443a887913c2164c7098c4f017a164c832876104061f8c28585391ffa1df405290188033006415880408033104415889d68007000c2538a85000602cc15280730952))) (q (q (ReplayFast.packedGroup 6 0x140468003002a007c13380390056018c00780010b2624740b88d4b000e02f40498075028a021a011c00900160cbc11882b305620064131801500c6006c17b809502f5006e0d28062802f114c161400b9276002a009c89300264852006c02f1d3a00941a9400b8046005c0048263008e002c01384a704b200340ec82b9059e0044149801b04b9003601380230016005c004826302820a7c059821d001a03540998107041e19fc0ae4027804600241318487002a02cc243821d0019002e00b80470046002413182c3001622ac25382590512009c0ec82b9052200a41f6825c804f0a7c17f4023927a00dc00b800904c61494013802301660c1432b8687005208a410780d103a60ae2014c4a701b202a2011c005004e19840118017027a002413181412116408c0598305043a00a45a08b6902a6090c0bf816f076e119c75040298a4a491c0ed80f8804f252c0044017800a0024131803108a2005c01480f3004e053424382b9094e3ee415185a8806f0024131824a8063001400b8009005203cc13980b3029a087400e89d280530024131830f094e02cc1c683d100d625f406c4023800a099200fc00500a9005e2298053000a187c15b829f0012098c00b80f3058605342438fe3094e0a248138049229a2afa00bc005002e3e3c10e814104c60c3c18286610576008c5a0801e80470c3c253894701be01aa00fcb6902fe05bc7198e9b0ea63a82009c2cb051500360028185005e00dc014400980e60a94004400b800a010c07980ed030a3a744ff813504910026002800d00e600ec14b82ab055a015400980ad094e125c0048d7107b20312004c0050056051c0048e451c662ad44708aa115a6047446e8acd0a1616bc29681830015004e00280730076015400680b305560ab400f802307b20014038807d0026020c0b487591ace0dd41ae810880470014059821d028e3914719850b0a5a449c3ab8f990f361ff42a08477019642ac71d838d1c790036039800d05560ab4453800500e600ec01c8055001a02cc10e82ab055a008c00a80310966001415682ab0166087402a80390062067c038807d01ba0f940208d5f09f62bb41ba8d68808300140a3801d04fa0c4c11786508063001404e8031000a051c7228e33224e1d5c1ab879b106638ea011c00500e6015413d8281003a357c6b18d730a5a131200ec00500aa051c01a8e330ea201e2006c01d007612a415684a7115a0054252800c803b00ec00284a7055a010424c81d10822447c00e819f002a01b4555822f028e008a00ec00500aa09ec140801d1ae235cc31c8120803b001402a803502420072020c411000a00e402a82ad001a082c00a84770c72010201cc005007101062538063116605d415f8078801b001402a827b050200341058035140100ee155809f0556025c02080b7009600ec25888ae80970b8c3024043800a061476083b71bc500ee002803b1d39002600281470012391201dc005030a450c017403981563722006c005001a34ea01ac00500aa051c18d4029800a03b4017816f1d390076002817905ae3912006c0051b9237c46f091a31bd900261d78009094e03ea004c6f3018d001600e826322d6055c00680051b5a00d400e82a504c617f47b78ef300b207c2002c01d04c645ac0068029003a098c0048d53000a363428b80c1127500a600e826322d600a400e8263001a145c0028147007206c47904039803a0aac014814702be098c006813d140a1d3438785170a0203bc025804d009e018400e82ab014e00a40048091001a3bd464b828101ee3ba2014c00d003a3a04131813d140a1d147cc82a50052393a004c00d001200e40178c7b0a2e00146a98d8d031a350201ccc7b003a0024006813d055600e40a3815f003a098c502874d0e1e00ec0a38517003a098c280812700c205d4774403b8c9637da01cc01d0012098c006813d140a1d343cd87450f3e3e640ab8517000a06ec7308dd11d02309c01c90ed1cb2087409b8e7b18aa39f41f783ac80130074140800d04c645ac00e8263027a28143a5881d000a00246d58d5300ca3632004c01d04c604f450287471f46001401d800903363c82004c01d04c604f4502874b103a002201dce8100f2058c7274039a24e393c4948bf2801300d400e8263001202bc03c400d803a00340028212801b03c40ab801d050201dc13180051f1e07bc3a2874b0e8e20747d1800d008600ec29a80391aee371407585c9010215b43364039800a14d4021807700720ed40288d7b1b7a11340f18dc10ce236da028d18f02da078c31c8cb91aa9010e0028dc71b86356c8c78d968077003400e828104c6055c7c781ef007635646e28149042d00ee006801d0502098c0ab8f8f03de1d2c40e87451f320b8c1528005007200ec03d8d7b0a5a0f4455b804309ca173c157908280870074131855f029e36f409481e31b6d00ee00e828104c6055c7c781ef0e962074006801d04c600140fb844d053900e60028d491a72463c69e400d803a0a0413181571f1e07bc3a38fa30e9a1c3c3948005001a022400e828102ae017a006c039003a0a0413181571f1e07bc3a6870f00ee001401d80e901d6003402881990e9a1ca43a280431fe2394a021c5c900b63e640948081043a15342b6871900ba396a01dc039003a0a0413181571f1e07bc3a38fa30e9620743a6870f0e8a) (ReplayFast.packedGroup 4 0xc00280f30002112400440038002002491582631e49000600482630002000c005800d066a114c007838f095208c41598aed06ea00cc03e400f89520cd419782b5096612d403e8c6300a602fc10c8946801b00040018337066a0cbc0048263058608c414c80bf00dd002e000800309520cbc25985df0276073c061807c8007000425980010016003400184a9071e01f41658375057a2bb415086270041003600084b3000a002c001838f001a01f41608375198e227a006c4a90001000e0008357001a00140798009096a12a4229800f00050036229800b06b60d641ab80010012098c05980b70952087401f82270452003415080b5003a05fa006c2b900fa0e3406680850ac64824082400b8002002413181410952072c0a584b3096a04b4098800b03d602cc10e800d08a6004409e81a9001e00146b8816f1d3d003e0159007107a0112006c26305fe0b0c0d5819c8017002413180010396052c096908b096a12cc11190cb093e04ec01681cb016601b41838851011d001e00280ed001a0612001c00503023b72000c93b001608c400c82b105320acc19b8335065e00241318001000601bc0b3800700260bea003c263002a006c208805702c205ca001c005056603cc2298273006a0122000c00b0462006415882b3065e002400b8023094e)) (q (ReplayFast.packedGroup 1 0xacc19780090562031c13180050ae600f2002c0051ae23b0472282f700d1000e00180078002026a001c003001617f409e80010012098c12780068017) (ReplayFast.packedGroup 0 0x55c00380010006002400282b3114d00261588002800b000c00084a715aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26520 : (runProg 6 (evenMask 217) (s26520,get4 s26520 0) p26520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h74 h84 h86 h88 h92 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u28 := (R u92 Z1394 92)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26520 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,Z5007,Z1023,Z1023⟩,⟨(R u104 Z2059 104),Z6059,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u106 Z3005 106),Z6970,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z226 65),Z4072,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1327 92),(R (R Z5324 u22 22) u86 86),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2295,(R (R Z6222 u82 82) u116 116),Z2295,Z2295⟩,⟨Z3216,(R (R Z7134 u74 74) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u1 Z426 1),Z4336,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1542,(R (R Z5417 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2536 113),(R Z6591 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3341,(R Z7397 u83 83),Z3341,Z3341⟩⟩,⟨⟨(R u110 Z706 110),Z4733,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1809,Z5810,Z1809,Z1809⟩,⟨(R Z2801 u86 86),(R Z6784 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3595,(R Z7815 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,Z5035,Z1142,Z1142⟩,⟨(R u104 Z2075 104),(R (R Z6102 u74 74) u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3049 127),Z7010,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z269,(R (R Z4125 u22 22) u86 86),Z269,Z269⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R (R Z5342 u22 22) u36 36) u86 86),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u110 Z2383 110),(R Z6270 u83 83),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u63 Z3244 63),(R (R Z7187 u82 82) u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4452,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5539,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),Z6668,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,(R Z7594 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4795 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1897,Z5863,Z1897,Z1897⟩,⟨(R u127 Z2846 127),(R Z6833 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R (R Z5079 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u106 Z2110 106),(R Z6136 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u92 Z3110 92),(R (R Z7047 u74 74) u82 82),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4253 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1464,(R (R Z5370 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6410,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7246 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z565,(R Z4580 u36 36),Z565,Z565⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5663 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6721 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3465,Z7691,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4905 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1951 104),(R (R Z5962 u68 68) u82 82),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6873 u68 68),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3688⟩⟩,⟨⟨⟨Z146,Z4020,Z146,Z146⟩,⟨Z1287,(R Z5153 u36 36),Z1287,Z1287⟩,⟨(R u44 Z2199 44),(R Z6175 u82 82),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3177,(R Z7097 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z4275 u22 22) u36 36) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1499,(R (R Z5389 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u49 Z2516 49),Z6538,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3295 127),(R Z7321 u83 83),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4648,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1761,(R Z5763 u36 36),Z1761,Z1761⟩,⟨(R u113 Z2744 113),(R (R Z6749 u68 68) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3524,Z7733,Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4950 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1969,(R Z6022 u68 68),Z1969,Z1969⟩,⟨(R u113 Z2956 113),(R Z6904 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1048 u22 22),(R Z5017 u36 36),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2063 104),Z6064,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u106 Z3011 106),Z6986,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z237 65),Z4088,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1356,(R (R Z5328 u22 22) u86 86),Z1356,Z1356⟩,⟨(R Z2319 u46 46),(R Z6230 u82 82),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3220 110),(R Z7144 u74 74),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u65 Z450 65),Z4356,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1549,Z5462,Z1549,Z1549⟩,⟨Z2541,Z6600,Z2541,Z2541⟩,⟨Z3351,Z7444,Z3351,Z3351⟩⟩,⟨⟨(R u110 Z717 110),Z4742,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1815,Z5824,Z1815,Z1815⟩,⟨(R Z2805 u86 86),(R Z6792 u68 68),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3616,(R Z7841 u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1159 88),Z5049,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2079 104),(R (R Z6107 u74 74) u83 83),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u127 Z3057 127),Z7025,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z291,Z4136,Z291,Z291⟩,⟨(R u92 Z1433 92),(R (R (R Z5353 u22 22) u36 36) u86 86),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z6288 u83 83),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3249 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4468,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1629 u28 28),(R Z5547 u36 36),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2595 49),(R Z6702 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R Z7602 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),Z4811,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1920,Z5869,Z1920,Z1920⟩,⟨(R u127 Z2852 127),(R Z6840 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R (R Z3911 u22 22) u86 86),Z88,Z88⟩,⟨Z1248,(R (R Z5084 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u106 Z2116 106),(R Z6148 u74 74),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3127 63),(R (R Z7053 u74 74) u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4259 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1478,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6444,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7255 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u44 Z583 44),Z4597,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5715 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6730 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,Z7697,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z768 15),Z4917,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u110 Z1955 110),(R (R Z5968 u68 68) u83 83),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u49 Z2921 49),(R (R Z6884 u74 74) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4036,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1295,Z5168,Z1295,Z1295⟩,⟨(R Z2236 u108 108),(R Z6191 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,(R (R Z7104 u74 74) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4290 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1504,(R (R Z5404 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3316,(R Z7343 u83 83),Z3316,Z3316⟩⟩,⟨⟨Z669,Z4688,Z669,Z669⟩,⟨Z1785,(R Z5777 u36 36),Z1785,Z1785⟩,⟨Z2755,(R (R Z6755 u68 68) u82 82),Z2755,Z2755⟩,⟨Z3540,Z7747,Z3540,Z3540⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z4962,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1998 u40 40),(R Z6026 u68 68),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2978,(R Z6909 u82 82),Z2978,Z2978⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1069,Z5024,Z1069,Z1069⟩,⟨(R u104 Z2067 104),Z6080,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u63 Z3023 63),Z6992,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z247,Z4104,Z247,Z247⟩,⟨(R u92 Z1370 92),(R (R Z5332 u22 22) u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u110 Z2329 110),(R Z6242 u83 83),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3225,(R (R Z7160 u74 74) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z473,(R Z4384 u36 36),Z473,Z473⟩,⟨Z1553,Z5487,Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R Z6620 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R Z7486 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4784 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,Z5830,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z6810 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5053,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2083,(R Z6119 u74 74),Z2083,Z2083⟩,⟨Z3068,Z7036,Z3068,Z3068⟩⟩,⟨⟨(R Z297 u86 86),Z4160,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5361 u22 22) u86 86),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6311,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u127 Z3253 127),(R Z7219 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4500,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u92 Z1644 92),Z5563,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u49 Z2610 49),(R Z6707 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z7611,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z753 79),(R Z4863 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1930,Z5915,Z1930,Z1930⟩,⟨Z2870,(R Z6848 u68 68),Z2870,Z2870⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3980,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1267,(R Z5105 u36 36),Z1267,Z1267⟩,⟨(R u106 Z2170 106),(R Z6163 u74 74),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3140 63),(R (R Z7059 u74 74) u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4266 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1482,(R (R (R Z5379 u22 22) u36 36) u86 86),Z1482,Z1482⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6448,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u63 Z3271 63),(R (R Z7269 u82 82) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4612,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1735 u36 36),Z5747,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z6737 u68 68) u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,Z7710,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4940 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R Z5990 u68 68),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨(R u49 Z2932 49),(R Z6891 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3726⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,⟨Z1305,(R (R Z5313 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2241,(R Z6196 u82 82),Z2241,Z2241⟩,⟨(R Z3203 u46 46),(R Z7119 u74 74),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4300 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1512,(R (R Z5408 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R Z6560 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R (R Z7359 u83 83) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z679,Z4704,Z679,Z679⟩,⟨(R Z1789 u36 36),(R Z5786 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2765,(R (R Z6762 u68 68) u82 82),Z2765,Z2765⟩,⟨Z3566,(R Z7767 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z889 u22 22),Z4970,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u104 Z2007 104),(R Z6031 u74 74),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2990 u42 42),(R Z6916 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1074 u86 86),Z5030,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2071 104),Z6095,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u63 Z3035 63),Z7000,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z258,Z4116,Z258,Z258⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5338 u22 22) u86 86),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u110 Z2378 110),(R Z6254 u83 83),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3237 63),(R (R Z7173 u82 82) u83 83),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4420,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5531,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6662 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3380,Z7587,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4789 u22 22) u36 36) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1892,Z5853,Z1892,Z1892⟩,⟨(R u127 Z2834 127),(R Z6817 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5075 u22 22) u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2104 u42 42),(R Z6130 u74 74),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u44 Z3085 44),(R (R Z7042 u74 74) u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z302 15),Z4180,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u92 Z1443 92),(R (R Z5365 u22 22) u86 86),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u110 Z2398 110),Z6346,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u127 Z3257 127),(R Z7226 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4565 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1659,(R Z5608 u36 36),Z1659,Z1659⟩,⟨Z2652,(R (R Z6713 u68 68) u74 74),Z2652,Z2652⟩,⟨Z3460,(R Z7631 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),Z4879,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5957 u68 68) u74 74),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6860 u68 68) u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3680⟩⟩,⟨⟨⟨Z113,(R Z4012 u36 36),Z113,Z113⟩,⟨Z1282,Z5144,Z1282,Z1282⟩,⟨(R u44 Z2191 44),(R Z6168 u74 74),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3163 127),(R Z7072 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,(R (R Z4271 u22 22) u86 86),Z349,Z349⟩,⟨Z1494,(R (R Z5385 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z6526,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3291 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4632,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z1752 106),(R Z5757 u36 36),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2733 113),(R (R (R Z6745 u68 68) u74 74) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,Z7722,Z3506,Z3506⟩⟩,⟨⟨Z810,(R (R Z4946 u22 22) u86 86),Z810,Z810⟩,⟨(R u110 (R u104 Z1965 104) 110),(R Z6007 u68 68),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R u113 Z2947 113),(R (R Z6898 u74 74) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4059 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1311 u28 28),(R (R (R Z5317 u22 22) u36 36) u86 86),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u44 Z2261 44),(R Z6203 u82 82),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3212,(R Z7127 u74 74),Z3212,Z3212⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4308 u22 22) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1529,(R (R Z5413 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2532 113),Z6566,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7369 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R Z694 u46 46),Z4720,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1798,Z5795,Z1798,Z1798⟩,⟨(R Z2776 u22 22),(R (R Z6777 u68 68) u83 83),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3577,(R Z7794 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R Z938 u20 20),Z4991,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2019,(R Z6036 u82 82),Z2019,Z2019⟩,⟨(R u106 Z2997 106),(R Z6930 u83 83),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3800,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,Z5008,Z1038,Z1038⟩,⟨(R u104 Z2060 104),Z6060,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u106 Z3007 106),Z6982,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z227 65),Z4076,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z5325 u22 22) u86 86),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2313,(R (R Z6223 u82 82) u116 116),Z2313,Z2313⟩,⟨(R u110 Z3217 110),(R Z7135 u74 74),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u65 Z446 65),Z4340,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1545,Z5419,Z1545,Z1545⟩,⟨(R u113 Z2537 113),(R Z6592 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3342,Z7412,Z3342,Z3342⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4735 u22 22) u86 86),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1812,Z5812,Z1812,Z1812⟩,⟨(R Z2802 u86 86),(R Z6785 u68 68),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3613,(R Z7816 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),Z5043,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2076 104),(R (R Z6103 u74 74) u82 82),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3050 127),(R Z7013 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4126 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u92 Z1430 92),(R (R Z5348 u22 22) u86 86),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u110 Z2384 110),(R Z6272 u83 83),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3245 63),(R Z7189 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4456,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,⟨(R u113 Z2575 113),Z6670,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,Z7596,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4796 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1917,Z5864,Z1917,Z1917⟩,⟨(R u127 Z2847 127),(R (R Z6836 u68 68) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1236,(R (R Z5080 u22 22) u86 86),Z1236,Z1236⟩,⟨(R u106 Z2112 106),(R Z6139 u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7050 u74 74) u82 82) u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4254 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1465,(R (R Z5371 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6411,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7247 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4584 u36 36),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5708 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6723 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3467,(R Z7694 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z765 15),Z4907,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R (R Z5963 u68 68) u82 82),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6881 u68 68) u116 116),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3697⟩⟩,⟨⟨⟨Z152,Z4028,Z152,Z152⟩,⟨Z1288,(R Z5156 u36 36),Z1288,Z1288⟩,⟨Z2229,(R Z6182 u82 82),Z2229,Z2229⟩,⟨Z3192,(R Z7098 u74 74),Z3192,Z3192⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z4276 u22 22) u36 36) u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1500,(R (R Z5392 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u49 Z2517 49),Z6539,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3296 127),(R Z7322 u83 83),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4676,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z5764 u36 36),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3525,Z7739,Z3525,Z3525⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4951 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 Z1970 110),(R Z6023 u68 68),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u113 Z2958 113),(R Z6906 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,(R Z5018 u36 36),Z1049,Z1049⟩,⟨(R u104 Z2064 104),Z6067,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3013,(R Z6989 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z238 65),Z4092,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1361,(R (R Z5329 u22 22) u86 86),Z1361,Z1361⟩,⟨(R u110 Z2326 110),(R Z6231 u82 82),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3221,(R (R Z7149 u74 74) u116 116),Z3221,Z3221⟩⟩,⟨⟨(R u65 Z452 65),Z4364,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1550 u86 86),(R Z5465 u36 36),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2542 49),Z6607,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,Z7447,Z3352,Z3352⟩⟩,⟨⟨(R Z718 u74 74),Z4747,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1817,Z5826,Z1817,Z1817⟩,⟨Z2806,(R Z6807 u68 68),Z2806,Z2806⟩,⟨Z3617,Z7842,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1165 88),Z5050,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z2080 104),(R (R Z6108 u74 74) u83 83),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u127 Z3061 127),Z7026,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4140,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5354 u22 22) u86 86),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u110 Z2388 110),(R Z6290 u83 83),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3250 127),(R Z7216 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4480,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1630 u24 24),(R Z5550 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6703 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7604,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z750 79),Z4822,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1922,(R Z5882 u74 74),Z1922,Z1922⟩,⟨Z2855,(R (R Z6845 u68 68) u116 116),Z2855,Z2855⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3958,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1254,(R (R Z5085 u22 22) u86 86),Z1254,Z1254⟩,⟨Z2135,(R (R Z6158 u74 74) u116 116),Z2135,Z2135⟩,⟨(R u63 Z3128 63),(R (R Z7055 u74 74) u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4260 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1479,(R (R (R Z5376 u22 22) u36 36) u86 86),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6445,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R Z7256 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z4600,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨Z1712,(R Z5716 u36 36),Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R (R (R Z6731 u68 68) u74 74) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z7703,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z785 79),Z4920,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1957,(R Z5970 u68 68),Z1957,Z1957⟩,⟨(R u49 Z2926 49),(R (R Z6885 u74 74) u83 83),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3704⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4040,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1296,Z5179,Z1296,Z1296⟩,⟨(R Z2237 u108 108),(R Z6192 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3200 u46 46),(R Z7105 u74 74),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4292 u22 22) u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1506,(R (R Z5405 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2525 113),Z6548,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7351 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z671,Z4692,Z671,Z671⟩,⟨(R Z1786 u36 36),(R Z5779 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2756,(R (R Z6756 u68 68) u82 82),Z2756,Z2756⟩,⟨Z3542,(R Z7756 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z4965,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z2001 u40 40),(R Z6027 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2986 u42 42),(R Z6911 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u86 86),Z5025,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2068 104),(R Z6090 u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u63 Z3024 63),Z6993,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z249,Z4108,Z249,Z249⟩,⟨(R u92 Z1371 92),(R (R Z5334 u22 22) u86 86),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u110 Z2330 110),(R Z6244 u83 83),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3232 63),(R (R Z7170 u74 74) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z480,Z4388,Z480,Z480⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5501,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6623,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3373,Z7578,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4785 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1873,Z5831,Z1873,Z1873⟩,⟨(R u63 Z2815 63),(R Z6812 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5056,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2095,(R Z6120 u74 74),Z2095,Z2095⟩,⟨Z3071,(R (R (R Z7037 u74 74) u82 82) u83 83),Z3071,Z3071⟩⟩,⟨⟨(R Z298 u86 86),Z4168,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5362 u22 22) u86 86),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u110 (R u106 Z2392 106) 110),Z6315,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u127 Z3254 127),(R Z7221 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4508,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u92 Z1645 92),Z5573,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2632 113),(R Z6708 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3455,(R Z7620 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z754 79),(R Z4864 u36 36),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1931,(R Z5942 u116 116),Z1931,Z1931⟩,⟨(R Z2881 u24 24),(R (R Z6853 u68 68) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3986 u22 22) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1268,Z5111,Z1268,Z1268⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z6164 u74 74),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u127 Z3151 127),(R (R (R Z7065 u74 74) u83 83) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4267 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1490,(R (R (R Z5380 u22 22) u36 36) u86 86),Z1490,Z1490⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6494,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u63 Z3272 63),(R Z7270 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4616,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5748,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2727 113),(R (R Z6738 u68 68) u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,Z7711,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4941 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1962 104),(R Z5991 u68 68),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2935,(R Z6892 u74 74),Z2935,Z2935⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4052,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1306,(R (R Z5314 u22 22) u86 86),Z1306,Z1306⟩,⟨(R u44 Z2248 44),(R Z6199 u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u110 Z3209 110),(R Z7122 u74 74),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4302 u22 22) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1513,(R (R Z5409 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u113 Z2529 113),Z6562,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,(R Z7360 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z682,Z4708,Z682,Z682⟩,⟨Z1791,Z5790,Z1791,Z1791⟩,⟨Z2767,(R (R Z6763 u68 68) u82 82),Z2767,Z2767⟩,⟨Z3572,Z7768,Z3572,Z3572⟩⟩,⟨⟨Z934,Z4973,Z934,Z934⟩,⟨(R u104 Z2009 104),(R Z6032 u74 74),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2991 u42 42),(R Z6919 u83 83),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1075,Z5031,Z1075,Z1075⟩,⟨(R u104 Z2072 104),Z6098,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u63 Z3037 63),Z7001,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z260,Z4117,Z260,Z260⟩,⟨(R u92 Z1426 92),(R (R Z5339 u22 22) u86 86),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z6256 u83 83),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u63 Z3238 63),(R (R Z7175 u82 82) u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4432 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5532 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6663 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,Z7588,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4790 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1893,Z5855,Z1893,Z1893⟩,⟨(R u127 Z2837 127),(R Z6829 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5076 u22 22) u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2105 u42 42),(R Z6131 u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u44 Z3088 44),(R (R Z7043 u74 74) u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u15 Z305 15),Z4182,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1447,(R (R Z5367 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2401,Z6347,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z7238 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4568 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5624,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),(R (R Z6714 u68 68) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3462,Z7632,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z761 15),Z4890,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5958 u68 68) u74 74),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6861 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4014,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1283,(R Z5148 u36 36),Z1283,Z1283⟩,⟨(R u44 Z2192 44),(R (R Z6170 u82 82) u83 83),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3165 127),(R (R Z7079 u74 74) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,(R (R Z4272 u22 22) u86 86),Z353,Z353⟩,⟨Z1495,(R (R Z5386 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u49 Z2511 49),Z6531,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4636,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 Z1753 106),(R Z5759 u36 36),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2738 113),(R (R Z6746 u68 68) u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3517,(R Z7730 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z811,(R (R Z4947 u22 22) u86 86),Z811,Z811⟩,⟨(R u104 Z1966 104),(R (R Z6018 u68 68) u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2952 113),(R Z6899 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4060 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1315 92),(R (R Z5318 u22 22) u86 86),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u44 (R (R Z2263 u36 36) u42 42) 44),(R Z6210 u82 82),(R u44 (R (R Z2263 u36 36) u42 42) 44),(R u44 (R (R Z2263 u36 36) u42 42) 44)⟩,⟨(R u110 Z3213 110),(R Z7128 u74 74),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4310 u22 22) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1530,(R (R Z5414 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2533 113),Z6567,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z7376 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R Z695 u46 46),Z4724,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1799,Z5803,Z1799,Z1799⟩,⟨(R Z2778 u22 22),(R (R Z6778 u68 68) u83 83),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3578,(R Z7795 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R Z939 u20 20),(R Z5002 u36 36),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2029,(R Z6040 u83 83),Z2029,Z2029⟩,⟨(R u106 Z3001 106),(R Z6931 u83 83),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u22 22),Z5010,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 Z2061 104),Z6062,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u106 Z3008 106),Z6983,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4084 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R (R Z5326 u22 22) u86 86),Z1341,Z1341⟩,⟨(R Z2317 u46 46),(R (R Z6224 u82 82) u116 116),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3218,(R Z7136 u74 74),Z3218,Z3218⟩⟩,⟨⟨(R u65 Z447 65),Z4348,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1547 u86 86),Z5420,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2538 113),Z6595,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3343,Z7413,Z3343,Z3343⟩⟩,⟨⟨(R u110 Z712 110),Z4737,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1813,Z5813,Z1813,Z1813⟩,⟨(R Z2803 u86 86),(R Z6787 u68 68),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3614,Z7817,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3855,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1154 u24 24),Z5046,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2077 104),(R (R Z6104 u74 74) u82 82),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u127 Z3051 127),Z7015,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4127 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5349 u22 22) u86 86),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R Z6282 u83 83) u116 116),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u63 Z3247 63),(R Z7191 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4460,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5542 u36 36),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6671,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3412,Z7597,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4797 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1918,Z5865,Z1918,Z1918⟩,⟨(R u127 Z2849 127),(R Z6837 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1238,(R (R Z5082 u22 22) u86 86),Z1238,Z1238⟩,⟨(R u106 Z2113 106),(R Z6140 u74 74),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3124,(R (R Z7051 u74 74) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4255 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1467,(R (R Z5372 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6412,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7249 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4588 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5711 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6728 u68 68) u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3488,Z7695,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z766 15),Z4910,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1953 104),(R (R Z5964 u68 68) u82 82),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2912,(R (R Z6882 u68 68) u116 116),Z2912,Z2912⟩,Z3699⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4030,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1293,Z5161,Z1293,Z1293⟩,⟨Z2230,(R Z6184 u82 82),Z2230,Z2230⟩,⟨Z3195,(R Z7099 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4278 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1501,(R (R Z5393 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u49 Z2518 49),Z6540,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R Z7330 u83 83),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4680,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,(R Z5774 u36 36),Z1783,Z1783⟩,⟨Z2750,(R (R Z6753 u68 68) u82 82),Z2750,Z2750⟩,⟨Z3536,Z7742,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4952,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z6024 u68 68),Z1977,Z1977⟩,⟨Z2965,(R Z6907 u82 82),Z2965,Z2965⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1063,Z5021,Z1063,Z1063⟩,⟨(R u104 Z2065 104),Z6071,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3018,Z6990,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z239 65),Z4098,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5330 u22 22) u36 36) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u110 Z2327 110),(R Z6232 u82 82),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u110 Z3222 110),(R Z7150 u74 74),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R Z455 u74 74),Z4368,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R Z1551 u86 86),(R Z5469 u36 36),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2543 49),(R Z6618 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R Z7450 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4752 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1845 104),Z5828,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2808 63),(R Z6808 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3618,(R Z7852 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1171,Z5051,Z1171,Z1171⟩,⟨(R u104 Z2081 104),(R Z6112 u74 74),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3062 127),(R Z7034 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z295,(R Z4152 u36 36),Z295,Z295⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5355 u22 22) u86 86),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u110 Z2389 110),(R Z6292 u83 83),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u127 Z3251 127),(R Z7217 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4492,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5555,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2598 49),(R Z6704 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,Z7606,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z751 79),Z4855,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z5887 u82 82),Z1923,Z1923⟩,⟨Z2859,(R Z6846 u68 68),Z2859,Z2859⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3976,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1259,(R (R Z5086 u22 22) u86 86),Z1259,Z1259⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z6159 u74 74) u116 116),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u63 Z3136 63),(R (R Z7057 u74 74) u83 83),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4262 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1480,(R (R (R Z5377 u22 22) u36 36) u86 86),Z1480,Z1480⟩,⟨Z2454,Z6446,Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R (R Z7262 u82 82) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R (R Z1733 u36 36) u42 42),Z5730,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2707 49),(R (R Z6733 u68 68) u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,Z7706,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4937 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u110 Z1958 110),(R Z5986 u68 68),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u49 Z2929 49),(R Z6888 u74 74),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4044,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1297,Z5184,Z1297,Z1297⟩,⟨(R Z2238 u108 108),(R Z6194 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3201 u46 46),(R Z7106 u74 74),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4294 u22 22) u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1507,(R (R Z5406 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2526 113),(R Z6558 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R Z7352 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z676,Z4696,Z676,Z676⟩,⟨(R Z1787 u36 36),(R Z5783 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2761,(R (R Z6758 u68 68) u82 82),Z2761,Z2761⟩,⟨Z3553,Z7757,Z3553,Z3553⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z4968,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2002 u40 40),(R Z6028 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2988 u42 42),(R (R Z6914 u82 82) u116 116),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1071 u86 86),Z5027,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2069 104),(R Z6091 u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u63 Z3025 63),Z6995,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z251,Z4112,Z251,Z251⟩,⟨(R Z1393 u83 83),(R (R Z5336 u22 22) u86 86),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2347,(R Z6252 u83 83),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R Z7171 u74 74) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4400,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5504,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),Z6626,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,(R Z7585 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4787 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1885,Z5833,Z1885,Z1885⟩,⟨(R u63 Z2824 63),(R (R Z6815 u68 68) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5073 u22 22) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2096,(R Z6126 u74 74),Z2096,Z2096⟩,⟨(R u44 Z3079 44),(R (R Z7038 u74 74) u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z299 u86 86),Z4172,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u92 Z1439 92),(R (R (R Z5363 u22 22) u36 36) u86 86),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z6338 u116 116),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u127 Z3255 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4556 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5578,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,⟨(R u113 Z2634 113),Z6710,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z7622,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z757 79),Z4872,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1934,(R Z5955 u68 68),Z1934,Z1934⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6854 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3992,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1273,Z5112,Z1273,Z1273⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z6166 u74 74),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z7066 u74 74) u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4269 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1491,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1491,Z1491⟩,⟨(R u104 Z2500 104),Z6495,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u63 Z3273 63),(R (R Z7280 u82 82) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4620,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1737 u42 42),(R Z5755 u36 36),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2731 113),(R (R Z6739 u68 68) u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3501,(R Z7720 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z790 79),(R (R (R Z4942 u22 22) u36 36) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1963 104),(R Z5992 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2940 113),(R Z6893 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4057 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1307,(R (R Z5315 u22 22) u86 86),Z1307,Z1307⟩,⟨(R u44 Z2249 44),(R Z6200 u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3210,(R (R Z7125 u74 74) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4306 u22 22) u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1516,(R (R Z5411 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6563,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7361 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z688,Z4712,Z688,Z688⟩,⟨Z1796,Z5791,Z1796,Z1796⟩,⟨Z2774,(R (R Z6768 u68 68) u83 83),Z2774,Z2774⟩,⟨Z3574,Z7774,Z3574,Z3574⟩⟩,⟨⟨Z935,Z4975,Z935,Z935⟩,⟨(R u104 Z2010 104),(R Z6034 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2992,(R Z6921 u83 83),Z2992,Z2992⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z5032,Z1129,Z1129⟩,⟨(R u104 Z2073 104),Z6099,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3042,(R Z7006 u116 116),Z3042,Z3042⟩⟩,⟨⟨Z262,Z4119,Z262,Z262⟩,⟨(R u92 Z1427 92),(R (R Z5340 u22 22) u86 86),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z6260 u83 83),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u63 Z3239 63),(R (R Z7177 u82 82) u83 83),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4436,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5533,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6664 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3393,Z7589,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4791 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1894,Z5857,Z1894,Z1894⟩,⟨(R u127 Z2840 127),(R Z6830 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5077 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2107 u42 42),(R Z6132 u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3093 u28 28),(R (R Z7044 u74 74) u82 82),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u15 Z308 15),Z4184,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1452,(R (R Z5368 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6406,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7239 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4572 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5631,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2669 u20 20),(R Z6718 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,Z7688,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),Z4894,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R Z5959 u68 68) u74 74),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u104 Z2888 104),(R Z6862 u68 68),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4016,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1285,(R Z5151 u36 36),Z1285,Z1285⟩,⟨(R u44 Z2193 44),(R (R Z6172 u82 82) u83 83),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3166 127),(R Z7081 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z354,(R (R (R Z4273 u22 22) u36 36) u86 86),Z354,Z354⟩,⟨Z1496,(R (R Z5387 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6532,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),(R Z7292 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4640,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z1756 106),(R Z5760 u36 36),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2739 113),(R (R Z6747 u68 68) u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3519,(R Z7731 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4948 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 Z1967 110),(R (R Z6019 u68 68) u116 116),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u113 Z2953 113),(R Z6900 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1318 92),(R (R Z5319 u22 22) u86 86),(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R u44 (R (R Z2264 u36 36) u42 42) 44),(R Z6211 u82 82),(R u44 (R (R Z2264 u36 36) u42 42) 44),(R u44 (R (R Z2264 u36 36) u42 42) 44)⟩,⟨Z3214,(R Z7129 u74 74),Z3214,Z3214⟩⟩,⟨⟨(R u1 Z415 1),Z4320,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1532,(R (R Z5415 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u113 Z2534 113),Z6571,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R (R Z7395 u83 83) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z696 u46 46),Z4728,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1800,Z5805,Z1800,Z1800⟩,⟨Z2793,(R Z6780 u68 68),Z2793,Z2793⟩,⟨Z3589,(R Z7805 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R Z940 u20 20),Z5003,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2057 104),Z6050,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3002,(R Z6943 u116 116),Z3002,Z3002⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3813,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1046 u22 22),(R Z5012 u36 36),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2062 104),Z6063,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u106 Z3010 106),Z6984,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4086,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1355,(R (R Z5327 u22 22) u86 86),Z1355,Z1355⟩,⟨(R Z2318 u46 46),(R Z6226 u82 82),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3219 110),(R (R Z7142 u74 74) u116 116),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u65 Z449 65),Z4352,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1548 u86 86),Z5427,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2540 113),Z6599,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3345,Z7422,Z3345,Z3345⟩⟩,⟨⟨(R u110 Z713 110),Z4740,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1814,Z5823,Z1814,Z1814⟩,⟨(R Z2804 u86 86),(R Z6791 u68 68),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3615,(R Z7840 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1158 88),Z5047,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 Z2078 104),(R (R Z6106 u74 74) u83 83),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u127 Z3056 127),(R Z7024 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z282,(R (R Z4128 u22 22) u86 86),Z282,Z282⟩,⟨(R u92 Z1432 92),(R (R Z5352 u22 22) u86 86),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z6284 u83 83) u116 116),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3248 127),(R Z7192 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4464,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5545 u36 36),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2594,Z6672,Z2594,Z2594⟩,⟨Z3417,Z7599,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4798 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,Z5866,Z1919,Z1919⟩,⟨(R u127 Z2850 127),(R Z6838 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3649⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z3886,(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1247,(R (R Z5083 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u106 Z2115 106),(R Z6147 u74 74),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3125 63),(R (R Z7052 u74 74) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4258 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1470,(R (R (R Z5373 u22 22) u36 36) u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6440 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7254 u82 82) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u44 Z580 44),Z4592,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5713 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z6729 u68 68),Z2700,Z2700⟩,⟨Z3489,Z7696,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z767 15),(R Z4911 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1954 104),(R (R Z5966 u68 68) u83 83),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2920 49),(R Z6883 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3701⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4032,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1294,Z5166,Z1294,Z1294⟩,⟨Z2235,(R Z6190 u82 82),Z2235,Z2235⟩,⟨(R Z3198 u46 46),(R Z7101 u74 74),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4282 u22 22) u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1503,(R (R Z5396 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2522 49),Z6546,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3300 127),(R Z7331 u83 83),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4684,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1784,(R Z5775 u36 36),Z1784,Z1784⟩,⟨Z2753,(R (R Z6754 u68 68) u82 82),Z2753,Z2753⟩,⟨Z3539,(R Z7745 u116 116),Z3539,Z3539⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4955,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1990,(R Z6025 u68 68),Z1990,Z1990⟩,⟨Z2966,(R Z6908 u82 82),Z2966,Z2966⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1064,Z5023,Z1064,Z1064⟩,⟨(R u104 Z2066 104),Z6079,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3019 63),Z6991,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z244,Z4100,Z244,Z244⟩,⟨(R Z1366 u28 28),(R (R Z5331 u22 22) u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u110 Z2328 110),(R Z6236 u83 83),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u110 Z3223 110),(R Z7151 u74 74),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨Z471,Z4376,Z471,Z471⟩,⟨(R Z1552 u86 86),Z5484,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2544 49),(R Z6619 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,Z7466,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),Z4764,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5829,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u63 Z2811 63),(R Z6809 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R Z1181 u83 83),Z5052,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z2082 104),(R Z6118 u74 74),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u127 Z3063 127),(R Z7035 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4156,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u92 Z1436 92),(R (R Z5359 u22 22) u86 86),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u110 Z2390 110),Z6310,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u127 Z3252 127),(R Z7218 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4496,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u92 (R u88 Z1643 88) 92),Z5556,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,⟨(R u49 Z2608 49),(R Z6706 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3452,(R Z7609 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z752 79),(R Z4862 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1924,(R Z5890 u83 83),Z1924,Z1924⟩,⟨Z2860,(R Z6847 u68 68),Z2860,Z2860⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3978,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1260,(R (R Z5087 u22 22) u86 86),Z1260,Z1260⟩,⟨(R u110 (R u106 Z2168 106) 110),(R (R Z6160 u74 74) u116 116),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨(R u63 Z3137 63),(R (R Z7058 u74 74) u83 83),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4263 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1481,(R (R (R Z5378 u22 22) u36 36) u86 86),Z1481,Z1481⟩,⟨(R (R Z2478 u40 40) u46 46),Z6447,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3270 63),(R Z7264 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4608,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5745,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2717 49),(R (R Z6735 u68 68) u74 74),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3496,(R Z7709 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4938 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1960,(R Z5988 u68 68),Z1960,Z1960⟩,⟨(R u49 Z2930 49),(R Z6890 u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4046,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1298,Z5188,Z1298,Z1298⟩,⟨(R Z2240 u108 108),(R Z6195 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3202 u46 46),(R Z7118 u74 74),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4298 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1510,(R (R Z5407 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z6559 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R Z7354 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z677,Z4700,Z677,Z677⟩,⟨(R Z1788 u36 36),(R Z5784 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2764,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2764,Z2764⟩,⟨Z3557,(R Z7766 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R Z888 u20 20),(R Z4969 u36 36),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2004 104),(R Z6030 u74 74),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2989 u42 42),(R Z6915 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1072 u86 86),Z5028,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2070 104),(R Z6092 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u63 Z3031 63),(R Z6998 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z256,Z4114,Z256,Z256⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5337 u22 22) u86 86),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z6253 u83 83),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3235 63),(R Z7172 u74 74),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4408,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5509,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6627,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3378,Z7586,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4788 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1886,Z5835,Z1886,Z1886⟩,⟨(R u63 Z2826 63),(R Z6816 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1218 88),(R (R Z5074 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2102,(R Z6128 u74 74),Z2102,Z2102⟩,⟨Z3082,(R (R Z7040 u74 74) u82 82),Z3082,Z3082⟩⟩,⟨⟨Z300,Z4176,Z300,Z300⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5364 u22 22) u86 86),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u110 Z2394 110),(R Z6339 u116 116),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨(R u127 Z3256 127),(R Z7225 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4560 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5581,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6711,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3458,(R Z7630 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z759 15),Z4877,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1943,(R Z5956 u68 68),Z1943,Z1943⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6855 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1274,(R Z5138 u36 36),Z1274,Z1274⟩,⟨Z2189,(R Z6167 u74 74),Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R (R Z7067 u74 74) u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4270 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1492,(R (R Z5384 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u49 Z2509 49),Z6496,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z7282 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4628,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 Z1749 106),(R Z5756 u36 36),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2732 113),(R (R Z6740 u68 68) u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3505,Z7721,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4943 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R Z5995 u68 68),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨(R u113 Z2943 113),(R Z6895 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4058 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1308,(R (R Z5316 u22 22) u86 86),Z1308,Z1308⟩,⟨(R u44 Z2252 44),(R Z6202 u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u110 Z3211 110),(R Z7126 u74 74),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z406,(R (R Z4307 u22 22) u86 86),Z406,Z406⟩,⟨Z1519,(R (R Z5412 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2531 113),Z6564,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7368 u83 83),Z3325,Z3325⟩⟩,⟨⟨(R Z693 u46 46),Z4716,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1797,Z5792,Z1797,Z1797⟩,⟨(R Z2775 u22 22),(R (R (R Z6776 u68 68) u83 83) u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3575,(R Z7784 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z936,Z4976,Z936,Z936⟩,⟨(R u104 Z2013 104),(R Z6035 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u106 Z2994 106),(R Z6922 u83 83),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,Z5034,Z1141,Z1141⟩,⟨(R u104 Z2074 104),Z6100,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 Z3045 127),Z7007,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4120,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5341 u22 22) u86 86),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z6264 u83 83),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u63 Z3240 63),(R (R Z7186 u82 82) u83 83),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z512,Z4448,Z512,Z512⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5538,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),Z6667,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z7591,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4794 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1896,Z5859,Z1896,Z1896⟩,⟨(R u127 Z2841 127),(R Z6831 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2108 u42 42),(R Z6135 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u92 Z3101 92),(R (R Z7045 u74 74) u82 82),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u15 Z309 15),Z4188,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1453,(R (R Z5369 u22 22) u86 86),Z1453,Z1453⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6409,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z562,(R Z4576 u36 36),Z562,Z562⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6720 u68 68),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3464,Z7689,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z763 15),Z4895,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z5960 u68 68) u74 74),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z6871 u68 68) u116 116),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3686⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4018,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1286,(R Z5152 u36 36),Z1286,Z1286⟩,⟨(R u44 Z2198 44),(R Z6174 u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3175,(R Z7096 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z364,(R (R (R Z4274 u22 22) u36 36) u86 86),Z364,Z364⟩,⟨Z1497,(R (R Z5388 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2515 49),Z6535,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3294 127),(R Z7297 u83 83),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4644,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1758 106),(R Z5762 u36 36),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2743 113),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,Z7732,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4949 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 Z1968 110),(R (R Z6020 u68 68) u116 116),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u113 Z2955 113),(R (R Z6901 u82 82) u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4068,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1321,(R (R Z5323 u22 22) u86 86),Z1321,Z1321⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),(R Z6212 u82 82),(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u110 Z3215 110),(R Z7131 u74 74),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4332 u36 36),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1533,(R (R Z5416 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u113 Z2535 113),Z6579,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3335,(R (R Z7396 u83 83) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z697 u46 46),Z4732,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1801,Z5807,Z1801,Z1801⟩,⟨Z2800,(R Z6783 u68 68),Z2800,Z2800⟩,⟨Z3591,Z7806,Z3591,Z3591⟩⟩,⟨⟨(R Z941 u20 20),Z5004,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2058 104),Z6052,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u106 Z3003 106),Z6960,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26520 ok26520)
