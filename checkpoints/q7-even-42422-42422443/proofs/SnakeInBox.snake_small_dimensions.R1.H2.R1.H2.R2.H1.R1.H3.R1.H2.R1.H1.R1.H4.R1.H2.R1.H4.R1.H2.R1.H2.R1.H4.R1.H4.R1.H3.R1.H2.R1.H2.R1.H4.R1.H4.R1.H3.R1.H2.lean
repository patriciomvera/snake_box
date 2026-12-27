import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s34163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 846758097833099284) (lf 57349)) (node (lf 127005875298439) (lf 85769423388688) (lf 127005875298439) (lf 127005875298439)) (node (lf 58829979639883) (lf 9298023799943902789678) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 1004413779524010034) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033287691) (lf 3309923) (lf 1098971775351849002) (lf 5033287691)) (node (lf 7449468971) (lf 1117010363385823248) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237829) (lf 117654187327566) (lf 121510599237829) (lf 121510599237829)) (node (lf 9298276040563618513108) (lf 909835989198389318) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10537312403) (lf 119859854393360) (lf 1098981670956531768) (lf 10537312403)) (node (lf 855784546461073558) (lf 85769423945756) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1567320846489067610) (lf 1004406080123928584) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2072701) (lf 7231754255613330292744) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230805) (lf 981891932828155950) (lf 9003074068540780544074) (lf 121506572230805)) (node (lf 9298023808194401632412) (lf 1134999473396514856) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 846758098034458644) (lf 1892455) (lf 1892455)) (node (lf 17249018049) (lf 666609714423037964) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3211591) (lf 8560136008302017871892) (lf 1204363)) (node (lf 57728185999369) (lf 819749693805658128) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906463885) (lf 864791191529979958) (lf 15906463885) (lf 15906463885)) (node (lf 62129856946281) (lf 122609640030264) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887652990688889487364) (lf 3441009) (lf 7969939289228668715050) (lf 9887652990688889487364)) (node (lf 3154452497) (lf 8043537106642709839900) (lf 3154452497) (lf 3154452497)) (node (lf 65426781003847) (lf 14227996768) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781943) (lf 1099000917913403462) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1116999920441557020) (lf 1062970465587003448) (lf 12282159239)) (node (lf 32439015923739) (lf 9150359772062875484200) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 1044909887320743944) (lf 778327) (lf 778327)) (node (lf 139105067245805) (lf 8707610875103090622472) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319067) (lf 116561320296506) (lf 1319067) (lf 1319067)) (node (lf 1153027620231151776) (lf 819749696624312364) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642343) (lf 1004423673115541524) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 8560054939110678544396) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3162451) (lf 9003001981259928535060) (lf 1613957)) (node (lf 102816082649227) (lf 981880382318559248) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339945998) (lf 864793390553235514) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 111830139851395719213236274) (lf 891817742196850748) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3154239495) (lf 3187075) (lf 7748479285549995622450) (lf 3154239495)) (node (lf 1466419) (lf 9297933718055750565916) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1135026961187209306) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955257345633878072) (lf 1044957723190165586) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030750216) (lf 92366493474856) (lf 9002920938456868274236) (lf 10330573028833030750216)) (node (lf 1548349) (lf 819747498674798632) (lf 1548349) (lf 1548349)) (node (lf 876611) (lf 846753702135431180) (lf 876611) (lf 876611)) (node (lf 9445872510601273245884) (lf 846751500763332616) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346525) (lf 119860996104282) (lf 4362346525) (lf 4362346525)) (node (lf 1459221259480481796) (lf 94564443078700) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241449) (lf 1004410480183771174) (lf 15638241449) (lf 15638241449)) (node (lf 3391773) (lf 7969840193544191967244) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3539291) (lf 8117540261217354580006) (lf 13355901063)) (node (lf 4094009357) (lf 116561117970448) (lf 4094009357) (lf 4094009357)) (node (lf 120410953375891) (lf 981901279884951616) (lf 120410953375891) (lf 120410953375891)) (node (lf 1675407239156768868) (lf 1004413780731969604) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5570224147) (lf 13087146019) (lf 8560262125584258891826) (lf 5570224147)) (node (lf 1466517) (lf 9150449837458353291292) (lf 1466517) (lf 1466517)) (node (lf 50033349713947) (lf 630578720997998600) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615723) (lf 1062972122370768988) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 963877534184423468) (lf 7969939303522319876164) (lf 1286173)) (node (lf 12685107373) (lf 92365419823144) (lf 12685107373) (lf 12685107373)) (node (lf 1876069) (lf 1044940126306500620) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 8707709954294892953608) (lf 2023615) (lf 2023615))) (node (node (lf 1876141) (lf 1135026965952036954) (lf 1876141) (lf 1876141)) (node (lf 1908935) (lf 94565516967980) (lf 1908935) (lf 1908935)) (node (lf 16040943819) (lf 891817740988891178) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 8707908114877520871436) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548869) (lf 3375425) (lf 945837291111645204) (lf 548869)) (node (lf 1035927981128999046) (lf 783718697226534928) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12175328513094792527882) (lf 9150548926545760272430) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 1044957721042681906) (lf 16980484269) (lf 16980484269))) (node (node (lf 10403029131) (lf 3228009) (lf 8707709972986590625834) (lf 10403029131)) (node (lf 131403384971431) (lf 136347495694352) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311307415701) (lf 136347495694414) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147479) (lf 972886377539240006) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 138551552344080) (lf 1062957271447273528) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 1134992876326748188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766869) (lf 891817738707189768) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727732019261) (lf 9002641686692668473352) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 103914654638221) (lf 1135014320159031342) (lf 9003056058540317540434) (lf 103914654638221)) (node (lf 516151) (lf 7084333445201925619756) (lf 516151) (lf 516151)) (node (lf 7449927751) (lf 882786897200971796) (lf 7449927751) (lf 7449927751)) (node (lf 3195139) (lf 8117234002149041668108) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3342663) (lf 8707745989688981749780) (lf 872488965)) (node (lf 15637749897) (lf 116559775629328) (lf 15637749897) (lf 15637749897)) (node (lf 1941725) (lf 116560447143990) (lf 1941725) (lf 1941725)) (node (lf 7584194665) (lf 122610311200824) (lf 7584194665) (lf 7584194665))) (node (node (lf 95118293049483) (lf 3178869) (lf 9002983978956046925866) (lf 95118293049483)) (node (lf 7583686673) (lf 9297915703657241051164) (lf 7583686673) (lf 7583686673)) (node (lf 103367511432038939215151126) (lf 138552693194864) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393833) (lf 990902975072010314) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1543675913) (lf 878296496611885096) (lf 1099008059235991608) (lf 1543675913)) (node (lf 94905178124558541550665770) (lf 7084333443002902364200) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010313249) (lf 1098983321566609416) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719085) (lf 7969759126551875895304) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826977) (lf 107214866874426) (lf 1826977) (lf 1826977)) (node (lf 581699) (lf 7084387488397454164012) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 1062930883168428052) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326221) (lf 8560090967907697573900) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 7969759143044550311974) (lf 4764803079)) (node (lf 837765199746654346) (lf 1135002771930857488) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 50033618214931) (lf 116560715710522) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 1004418178241675324) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 3416479) (lf 8707709977384637136946) (lf 11745222791)) (node (lf 12550856883) (lf 783712104586002460) (lf 12550856883) (lf 12550856883)) (node (lf 1549304248956297302) (lf 1135043453861691488) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956283625) (lf 1004423677678944344) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959644171) (lf 783720896249823267) (lf 9002956967253887303740) (lf 3959644171)) (node (lf 33539064438813) (lf 954865386858692648) (lf 33539064438813) (lf 33539064438813)) (node (lf 106994141370981130044981282) (lf 1004410478438940684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138689183988937637950) (lf 945830694041878536) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 794657) (lf 14228676720) (lf 794657) (lf 794657)) (node (lf 12027736550504854511682) (lf 981901278542774316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449976939) (lf 1004421475300212774) (lf 7449976939) (lf 7449976939)) (node (lf 3408159) (lf 7969876222341210996748) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1140924423) (lf 3318163) (lf 8707908129171172032550) (lf 1140924423)) (node (lf 12684992683) (lf 1116998268757737488) (lf 12684992683) (lf 12684992683)) (node (lf 8929206032956583854226) (lf 963875879816708160) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664576213) (lf 990899682979577924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 92363473354768) (lf 9003001997752602951730) (lf 10134659219)) (node (lf 2007229) (lf 981901277469032476) (lf 2007229) (lf 2007229)) (node (lf 121510733439179) (lf 1004384089891045384) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255266907) (lf 1062977062656868447) (lf 8255266907) (lf 8255266907))) (node (node (lf 18143888187405) (lf 94565516730412) (lf 8560280149878373056580) (lf 18143888187405)) (node (lf 139100906021037) (lf 116559507619880) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852630117) (lf 1062926485121916940) (lf 7852630117) (lf 7852630117)) (node (lf 2105473) (lf 8707745983091911983112) (lf 2105473) (lf 2105473))) (node (node (lf 56628540137479) (lf 136347495825443) (lf 56628540137479) (lf 56628540137479)) (node (lf 1777861) (lf 1135001672419770412) (lf 1777861) (lf 1777861)) (node (lf 15772246187) (lf 1004421475568648234) (lf 15772246187) (lf 15772246187)) (node (lf 3195187) (lf 9002758786880050085908) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 1062930883168108564) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 92364211552272) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173196812426) (lf 1116988373153349678) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211023) (lf 122608163455032) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3506539) (lf 7748515309948968140842) (lf 11476885643)) (node (lf 1071961176664260750) (lf 1135043453861691408) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470204565) (lf 117661972037718) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986667575) (lf 1044943978019749958) (lf 7986667575) (lf 7986667575))) (node (node (lf 188423) (lf 878301993364799516) (lf 1098987168514752568) (lf 188423)) (node (lf 8120639543) (lf 6862963506918730334248) (lf 8120639543) (lf 8120639543)) (node (lf 16980353237) (lf 909801897895477256) (lf 16980353237) (lf 16980353237)) (node (lf 68727329366109) (lf 6936642379230459625480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6936696433977169445004) (lf 116561320263734) (lf 8707908156658962727000) (lf 6936696433977169445004)) (node (lf 1564855) (lf 9150368781461153497132) (lf 1564855) (lf 1564855)) (node (lf 16577798375) (lf 1004411578487455764) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 747674507715854348) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 9002902902068126203924) (lf 4630618117)) (node (lf 58827026571307) (lf 94565516541968) (lf 58827026571307) (lf 58827026571307)) (node (lf 14832672909) (lf 963870382258569270) (lf 14832672909) (lf 14832672909)) (node (lf 1990771) (lf 127558314950712) (lf 1990771) (lf 1990771))) (node (node (lf 11611119757) (lf 3309941) (lf 9003074050948594499626) (lf 11611119757)) (node (lf 4362444817) (lf 7084324429206577840156) (lf 4362444817) (lf 4362444817)) (node (lf 118211661586583) (lf 9298140915524447191126) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 1044957722653294666) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825475605) (lf 864783491928686632) (lf 8117450201319434911804) (lf 3825475605)) (node (lf 103916399583387) (lf 9150368779262130241576) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 1004384090159480844) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527037) (lf 801715504221143048) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826971) (lf 107215269527616) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 9150422824656682041388) (lf 1630403) (lf 1630403)) (node (lf 13282196222757368004648) (lf 1004396186532397094) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277077) (lf 891789696731381772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 1044926379994841126) (lf 4765048839)) (node (lf 1053944579064422538) (lf 100063074762768) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12470512453668770955282) (lf 102262098362426) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9224480056519836713138) (lf 1044957721713770556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18143082815497) (lf 3383707) (lf 8560172053591711318066) (lf 18143082815497)) (node (lf 16308986035) (lf 9150404801462079504412) (lf 16308986035) (lf 16308986035)) (node (lf 16711885013) (lf 105014501302310) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 1062968266563715135) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550643867) (lf 819749694678155308) (lf 9002983988851651575868) (lf 12550643867)) (node (lf 68723839311917) (lf 9297996775047603634216) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876163) (lf 909832137485139980) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 1062924286098341896) (lf 2105567) (lf 2105567))) (node (node (lf 12886220956) (lf 981902379597906006) (lf 12886220956) (lf 12886220956)) (node (lf 98531217821735768159698950) (lf 1135023665873649708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960491) (lf 1044957720237375526) (lf 7449960491) (lf 7449960491)) (node (lf 3522847) (lf 9002893890470824935436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11342520455) (lf 3473761) (lf 9002812842170206535722) (lf 11342520455)) (node (lf 130304812884139) (lf 117661971955728) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704738771155) (lf 105560633245760) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028053) (lf 1044942872669577284) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161207443) (lf 107213926793232) (lf 882808885621522488) (lf 14161207443)) (node (lf 1499191) (lf 1135023664799907868) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 860285394489851912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1099005867393450088) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 1116999921515298860) (lf 9003056050843736145988) (lf 51129237020685)) (node (lf 16980123837) (lf 9150548923247225389096) (lf 16980123837) (lf 16980123837)) (node (lf 16443580645) (lf 860278798225293332) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 8117540244724680163336) (lf 8658067521) (lf 8658067521))) (node (node (lf 100617059377319) (lf 1135043458626453624) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564237449) (lf 819750797209681966) (lf 14564237449) (lf 14564237449)) (node (lf 68727060930661) (lf 1062972119015325738) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326259) (lf 7969759133148945661972) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 7453331363877431509012) (lf 1597573)) (node (lf 57727112241161) (lf 92366493253648) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663117) (lf 7084387493895012302902) (lf 1663117) (lf 1663117)) (node (lf 7449927727) (lf 108864469516344) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559947) (lf 3260781) (lf 9002893906963499352106) (lf 15944059559947)) (node (lf 4362461229) (lf 6862945485923151052828) (lf 4362461229) (lf 4362461229)) (node (lf 9003002017000365523092) (lf 119860995293274) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 1062958370959122502) (lf 16712130743) (lf 16712130743))) (node (node (lf 5838659603) (lf 963877533110681628) (lf 1044953867785797688) (lf 5838659603)) (node (lf 8120639529) (lf 7895981175048344272936) (lf 8120639529) (lf 8120639529)) (node (lf 1135028616763703452) (lf 1004421473286946824) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672658419804) (lf 747672308692598792) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414155484147122316) (lf 107214598438966) (lf 9003056064037875679324) (lf 8117414155484147122316)) (node (lf 96718788228421268288241696) (lf 819749695416352812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 972858889748545556) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 6936741460621285212172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122437) (lf 3440975) (lf 8117540251321749930004) (lf 1122437)) (node (lf 102816082665643) (lf 837765192095219728) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 100063075106870) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986896979) (lf 129757338239032) (lf 7986896979) (lf 7986896979))) (node (node (lf 3154255887) (lf 3424633) (lf 1044932977064607794) (lf 3154255887)) (node (lf 7583834153) (lf 8043555121041219354652) (lf 7583834153) (lf 7583834153)) (node (lf 9076798002144061571222) (lf 1117010363386036310) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 1099000918181838922) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5973155861) (lf 963877533915988008) (lf 8560181066288524214332) (lf 5973155861)) (node (lf 9224227824150620029098) (lf 819747496393097256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 1004396184787566604) (lf 942181) (lf 942181)) (node (lf 9445872513900345131196) (lf 8117369107938839773192) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627507527822) (lf 13087014990) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 178127595151426) (lf 864785692898099244) (lf 178127595151426) (lf 178127595151426)) (node (lf 136904835915945) (lf 122606687027238) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424537) (lf 1062926485121597452) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 8560136018197622521894) (lf 13355786375)) (node (lf 7315234859) (lf 102261024309264) (lf 7315234859) (lf 7315234859)) (node (lf 118211795902611) (lf 9298276008120105762874) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250681444) (lf 891820484734795844) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1543675923) (lf 3506559) (lf 9002920932959310135346) (lf 1543675923)) (node (lf 1089973376620322962) (lf 9297996768450533867548) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398278171) (lf 122610042732607) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410315186392) (lf 1099000919121363032) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12550627467) (lf 107213927071788) (lf 9003056046445689634876) (lf 12550627467)) (node (lf 12953559227) (lf 864783494948585512) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 972854491702034444) (lf 1990891) (lf 1990891)) (node (lf 2056415) (lf 7748479262460251439112) (lf 2056415) (lf 2056415))) (node (node (lf 1417385) (lf 1135024766928781398) (lf 1417385) (lf 1417385)) (node (lf 1035945575395639430) (lf 981879283209945132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 1099000915765919782) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 8560262104693537964044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006739467) (lf 3162467) (lf 972870983906426922) (lf 1006739467)) (node (lf 1062952877763674252) (lf 136353669906448) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510330785941) (lf 1135012667536048192) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 1062972120760156228) (lf 16712114389) (lf 16712114389))) (node (node (lf 1220629) (lf 107215269134352) (lf 972880879511109688) (lf 1220629)) (node (lf 65424767508519) (lf 9150548916650155622428) (lf 65424767508519) (lf 65424767508519)) (node (lf 68725987057755) (lf 74773166489608) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 6272523563778688778248) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 878307492130979886) (lf 9003074066341757288518) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 92366493712424) (lf 12684992669) (lf 12684992669)) (node (lf 1941733) (lf 860285395295158292) (lf 1941733) (lf 1941733)) (node (lf 8657969249) (lf 9003001974662858768392) (lf 8657969249) (lf 8657969249))) (node (node (lf 127005875314855) (lf 819740897712504848) (lf 127005875314855) (lf 127005875314855)) (node (lf 1908873) (lf 837765195719196718) (lf 1908873) (lf 1908873)) (node (lf 13429734148749317144620) (lf 882810542271004722) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522871) (lf 9002776801278559600660) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 882786895388934164) (lf 90117)) (node (lf 819750800968704134) (lf 1116978477548142608) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 58829979607051) (lf 116559910404142) (lf 58829979607051) (lf 58829979607051)) (node (lf 15906726061) (lf 1004418177570586674) (lf 15906726061) (lf 15906726061))) (node (node (lf 5033385995) (lf 3342691) (lf 7231970447087142141994) (lf 5033385995)) (node (lf 61026049777679) (lf 119853210615824) (lf 61026049777679) (lf 61026049777679)) (node (lf 134705007239381) (lf 1117010363385823310) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 909835982755938374) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 13087014928) (lf 891820483057057848) (lf 14295408787)) (node (lf 1107989974220161190) (lf 1116978477548699676) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1567305453124927516) (lf 882810539452432392) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727732084845) (lf 7969624018563054534664) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186381) (lf 107214061436974) (lf 8560262143176444936274) (lf 103914386186381)) (node (lf 1564735) (lf 9298275998224501112872) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 860290892853379092) (lf 7449944167) (lf 7449944167)) (node (lf 141304157634752) (lf 6936642381429482881036) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 1597579) (lf 3227975) (lf 8707709960891962720276) (lf 1597579)) (node (lf 11342766217) (lf 837764092583575568) (lf 11342766217) (lf 11342766217)) (node (lf 1810629) (lf 9150449851752004452406) (lf 1810629) (lf 1810629)) (node (lf 7584211053) (lf 118760074313784) (lf 7584211053) (lf 7584211053))) (node (node (lf 9887652997286160605194) (lf 3457393) (lf 9002956957358282653738) (lf 9887652997286160605194)) (node (lf 7583686697) (lf 756690505747988508) (lf 7583686697) (lf 7583686697)) (node (lf 47834326425623) (lf 136353669906528) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 1004418179181199434) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 1135014318951071772) (lf 1098999263142838328) (lf 14429642887)) (node (lf 67623924949035) (lf 9297933724652820332584) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 1044957718224109576) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 765686707202113544) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319063) (lf 963877535123947578) (lf 1319063) (lf 1319063)) (node (lf 140750441922720) (lf 819749697698054188) (lf 140750441922720) (lf 140750441922720)) (node (lf 66527500754985) (lf 1044940126843371540) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195149) (lf 8707628891700623392780) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1105927) (lf 3195219) (lf 8707908119275567382548) (lf 1105927)) (node (lf 129205167055019) (lf 95663954444304) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339913230) (lf 9150449853951027707962) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 891816086688284732) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 3219847) (lf 7969840214434912895026) (lf 5301723143)) (node (lf 63225878470707) (lf 7084333436405832597532) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510288983) (lf 9298276025712291807322) (lf 6510288983) (lf 6510288983)) (node (lf 136905775554793) (lf 1062972121699680338) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 107213658914856) (lf 7969939299124273365052) (lf 1269787)) (node (lf 35738222026797) (lf 9150404808059149271080) (lf 35738222026797) (lf 35738222026797)) (node (lf 876579) (lf 1004406080392364044) (lf 876579) (lf 876579)) (node (lf 1056887) (lf 882780298319167496) (lf 1056887) (lf 1056887))) (node (node (lf 6509830173) (lf 14228676704) (lf 6509830173) (lf 6509830173)) (node (lf 1745093) (lf 94565516820524) (lf 1745093) (lf 1745093)) (node (lf 16712016041) (lf 1004411579695415334) (lf 16712016041) (lf 16712016041)) (node (lf 3490077) (lf 8560136003903971360780) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3178845) (lf 8560262118987189125158) (lf 13356032135)) (node (lf 7315365933) (lf 963875879145439248) (lf 7315365933) (lf 7315365933)) (node (lf 8929206034056162730178) (lf 116561118232640) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028083) (lf 1004418178778546244) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422773267) (lf 136352529055779) (lf 8707836078174203740210) (lf 3422773267)) (node (lf 2007219) (lf 963856087936253980) (lf 2007219) (lf 2007219)) (node (lf 67626072629275) (lf 1004379691844468744) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615707) (lf 1099000919389798492) (lf 8389615707) (lf 8389615707))) (node (node (lf 15944730714125) (lf 981891932693938220) (lf 8560262135479863541828) (lf 15944730714125)) (node (lf 12685107357) (lf 92366493564968) (lf 12685107357) (lf 12685107357)) (node (lf 7315726437) (lf 1044912086343999500) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 9002857859474782650376) (lf 1958111) (lf 1958111))) (node (node (lf 125355869667460) (lf 13087146080) (lf 125355869667460) (lf 125355869667460)) (node (lf 1630345) (lf 1116987273641721900) (lf 1630345) (lf 1630345)) (node (lf 16040943787) (lf 1004411579963850794) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 9003056020057410568204) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 972858889278521364) (lf 90119)) (node (lf 1035927981531652230) (lf 819747494782369808) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175328519691862294538) (lf 981880383795314734) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135037413930598572) (lf 1062972119552196658) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476770955) (lf 3260777) (lf 9002857878166480322602) (lf 11476770955)) (node (lf 131403384971407) (lf 138546787385360) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704738771093) (lf 138546787385422) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147447) (lf 1004421477447696454) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 878294296783290396) (lf 972886377069330488) (lf 954848892909928580)) (node (lf 4362543159) (lf 9298275991627431346204) (lf 4362543159) (lf 4362543159)) (node (lf 121510733455517) (lf 891787499385962504) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889558125) (lf 6124985639985762959368) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914386137229) (lf 878304194132918326) (lf 8560280160873489334360) (lf 103914386137229)) (node (lf 516143) (lf 954858790057263148) (lf 516143) (lf 516143)) (node (lf 7986798663) (lf 1004410478975811604) (lf 7986798663) (lf 7986798663)) (node (lf 3219847) (lf 8559955859918876213260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 9002893894868871446548) (lf 1409359877)) (node (lf 127554691580040) (lf 963864884028997648) (lf 127554691580040) (lf 127554691580040)) (node (lf 1810573) (lf 116560447275062) (lf 1810573) (lf 1810573)) (node (lf 8657969261) (lf 127550328660024) (lf 8657969261) (lf 8657969261))) (node (node (lf 10537246859) (lf 3195253) (lf 9003001993354556440618) (lf 10537246859)) (node (lf 4362444841) (lf 6420241642551826022428) (lf 4362444841) (lf 4362444841)) (node (lf 103367511432038939215052822) (lf 1135043459767304312) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393785) (lf 1004423676739420234) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3825393685) (lf 878297596123529256) (lf 7305793462074738245692) (lf 3825393685)) (node (lf 94905178124558541550665754) (lf 954858789788827688) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695256) (lf 1098953083654496264) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 141304224653533) (lf 8117333079141820743688) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269911) (lf 1116999922454822970) (lf 1269911) (lf 1269911)) (node (lf 614467) (lf 954865387127128108) (lf 614467) (lf 614467)) (node (lf 13282196226605860044900) (lf 1062972117538930708) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457297) (lf 9002812825677532119052) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 9002812839971183280166) (lf 2617368583)) (node (lf 1053944579064430763) (lf 837769590141796368) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12470512453668972421186) (lf 963872581281824826) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880275) (lf 972880879511134268) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 3506557) (lf 9002857882564526833714) (lf 9346855575561)) (node (lf 12282388627) (lf 7084369465202851627036) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 1135043453861691504) (lf 14564384981) (lf 14564384981)) (node (lf 141303956283609) (lf 1044953867785797695) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 6107389979) (lf 783720897659125804) (lf 8117540273311982485564) (lf 6107389979)) (node (lf 68723570860077) (lf 837761896110571560) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 891817738975625228) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 972852292208754696) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 136353669906467) (lf 6509830161) (lf 6509830161)) (node (lf 12027664488512300269574) (lf 116559776055340) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742795) (lf 1004423674323501094) (lf 7315742795) (lf 7315742795)) (node (lf 3440927) (lf 8117450174931155845132) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1140924421) (lf 3375457) (lf 7748434245155675324458) (lf 1140924421)) (node (lf 11611234445) (lf 1135012667535654928) (lf 11611234445) (lf 11611234445)) (node (lf 8929206034056095482002) (lf 9150548936441364922432) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549875) (lf 990899676537126980) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 107213658325008) (lf 8707908135768241799218) (lf 10403094675)) (node (lf 16443220117) (lf 116558702313500) (lf 16443220117) (lf 16443220117)) (node (lf 138003407790235) (lf 860278797419986952) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 1062977070374420584) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129505521685) (lf 107213927350316) (lf 8707854102468317904964) (lf 51129505521685)) (node (lf 139100906021021) (lf 116559507750952) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 1062972117002059788) (lf 7315693637) (lf 7315693637)) (node (lf 8658067577) (lf 8117477194329896861704) (lf 8658067577) (lf 8658067577))) (node (node (lf 88859811120685952419553314) (lf 136352529055856) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1908933) (lf 9298276000423524368428) (lf 1908933) (lf 1908933)) (node (lf 9224444023324234301610) (lf 1004423674591936554) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227955) (lf 765693304271880212) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1098959680723943444) (lf 1106053)) (node (lf 7046766631) (lf 116559507161104) (lf 7046766631) (lf 7046766631)) (node (lf 1663173) (lf 1135002771931267118) (lf 1663173) (lf 1663173)) (node (lf 7584210991) (lf 107764957872184) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3178861) (lf 8117450191423830261802) (lf 13624500363)) (node (lf 1071961176664227982) (lf 6346436651858344083484) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9003002018649834406084) (lf 117661972168790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130803) (lf 1044943972181205062) (lf 16712130803) (lf 16712130803))) (node (node (lf 450583) (lf 878304192388087836) (lf 972888576092618808) (lf 450583)) (node (lf 4362543145) (lf 7084324435803647606824) (lf 4362543145) (lf 4362543145)) (node (lf 14832803997) (lf 1004413776705437704) (lf 14832803997) (lf 14832803997)) (node (lf 68727329366077) (lf 8117233999950018412552) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117288054694580748428) (lf 963877534855512118) (lf 9003056061838852423768) (lf 8117288054694580748428)) (node (lf 1564847) (lf 9297942734051098345516) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 909808494965243924) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 6936723446222775697420) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3293515) (lf 8117477200926966628372) (lf 4630683653)) (node (lf 32438747488267) (lf 1116987273641295888) (lf 32438747488267) (lf 32438747488267)) (node (lf 15906611341) (lf 963870383332311094) (lf 15906611341) (lf 15906611341)) (node (lf 8255348851) (lf 129749620351032) (lf 8255348851) (lf 8255348851))) (node (node (lf 774704907278172292) (lf 3342709) (lf 846774590507515954) (lf 774704907278172292)) (node (lf 7583834157) (lf 774704903049543708) (lf 7583834157) (lf 7583834157)) (node (lf 135804116066455) (lf 117655261151318) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528305946681) (lf 1062960569982378058) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5972959253) (lf 878307491728326696) (lf 8560172059089269456956) (lf 5972959253)) (node (lf 138001394393259) (lf 9297942731852075089960) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450662432) (lf 860278797688422412) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139104664395965) (lf 6936777487219280986120) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237135) (lf 1116999922857476160) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 9297996777246626889772) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044840) (lf 860285396503117862) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293461) (lf 972854491232010252) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3178841) (lf 1062940778772758566) (lf 9597689991)) (node (lf 1417261) (lf 1116992771199516688) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 1135009369001033786) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2007157) (lf 1062972120223285308) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 3408255) (lf 9002893911361545863218) (lf 1140957193)) (node (lf 16308920467) (lf 837755299040804892) (lf 16308920467) (lf 16308920467)) (node (lf 136354006221012) (lf 14965792824) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410315284712) (lf 1062968272133914712) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698127515) (lf 878301994438541356) (lf 8560280145480326545468) (lf 14698127515)) (node (lf 68723839311901) (lf 864783492666884136) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 909804096918732812) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 1098953083654176776) (lf 2105535) (lf 2105535))) (node (node (lf 319523) (lf 117660831187030) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 963864884700430380) (lf 15503909063) (lf 15503909063)) (node (lf 8255266891) (lf 1062954526560845862) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 8707754992490189996044) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342520453) (lf 3490145) (lf 846770192461004842) (lf 11342520453)) (node (lf 12684992653) (lf 119860995244048) (lf 12684992653) (lf 12684992653)) (node (lf 119311307530389) (lf 1116998268757999680) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980582645) (lf 1044957722250641476) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 107214061027344) (lf 891816085010481208) (lf 14161240211)) (node (lf 31339772796967) (lf 8043744272225569259548) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1004400582565707784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 1099008059235991647) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 1135014320024813612) (lf 9003074065242245660740) (lf 51131384569877)) (node (lf 106115557073053) (lf 9298122875837170237480) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638241477) (lf 1004393986301149204) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 8560262102494514708488) (lf 8658034801) (lf 8658034801))) (node (node (lf 96218610196615) (lf 756690501989793808) (lf 96218610196615) (lf 96218610196615)) (node (lf 15637979273) (lf 7084387489496965791790) (lf 15637979273) (lf 15637979273)) (node (lf 68727060930605) (lf 1099000916034355242) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359031) (lf 8117333085738890510356) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 7748479269057321205780) (lf 1138823)) (node (lf 3825541129) (lf 1116985074618007568) (lf 3825541129) (lf 3825541129)) (node (lf 14832722117) (lf 8043618185729653817398) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 108858027065400) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957921293) (lf 3309933) (lf 7969885246033140170794) (lf 24740957921293)) (node (lf 3154485265) (lf 7084306414808068325404) (lf 3154485265) (lf 3154485265)) (node (lf 9003002018649834291348) (lf 119860995424346) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577880279) (lf 1062972120894373958) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838921751) (lf 981891931620196380) (lf 1062968266563715128) (lf 5838921751)) (node (lf 1531963) (lf 8043555127638289121320) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 990866691188293640) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 6936723444023752441864) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 1116999922186387510) (lf 9003074085033454960744) (lf 8117414157133615890572)) (node (lf 141300197728417) (lf 954863188103839788) (lf 141300197728417) (lf 141300197728417)) (node (lf 15503777959) (lf 1004421474092253204) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 7231889365801174908940) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 8707836061681529323540) (lf 10000375941)) (node (lf 96218878664843) (lf 864786790262095888) (lf 96218878664843) (lf 96218878664843)) (node (lf 61028197556239) (lf 1116992771199991862) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255332435) (lf 134155384815672) (lf 8255332435) (lf 8255332435))) (node (node (lf 5301739535) (lf 3449251) (lf 1062947375842525234) (lf 5301739535)) (node (lf 7583637521) (lf 774704904257503260) (lf 7583637521) (lf 7583637521)) (node (lf 9076798002144061472918) (lf 9298276023513268551766) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 1004421478253002834) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5973155849) (lf 981891932425502760) (lf 7969903270327254335548) (lf 5973155849)) (node (lf 9224227824150620029082) (lf 954863187835404328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 1004400582834143244) (lf 876647) (lf 876647)) (node (lf 9445872513900345000124) (lf 8560090965708674318344) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1318945) (lf 136352529055822) (lf 1318945) (lf 1318945)) (node (lf 178125514752004) (lf 864785693971841068) (lf 178125514752004) (lf 178125514752004)) (node (lf 15638257833) (lf 860290894061338662) (lf 15638257833) (lf 15638257833)) (node (lf 3490073) (lf 1098955282677432332) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 8707709970787567370278) (lf 11208351879)) (node (lf 33538124898317) (lf 102262098051088) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605361361107) (lf 105559559356480) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250681444) (lf 1004411581708681284) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812111379) (lf 3539327) (lf 8560235103986494619698) (lf 1812111379)) (node (lf 1548467) (lf 954868684588318748) (lf 1548467) (lf 1548467)) (node (lf 67626206978123) (lf 122610311200831) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153058410180968664) (lf 1044956066809110620) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14698111115) (lf 116559775629347) (lf 9003074060844199149628) (lf 14698111115)) (node (lf 106115557187757) (lf 9150449844055423057960) (lf 106115557187757) (lf 106115557187757)) (node (lf 1925315) (lf 1004421473555382284) (lf 1925315) (lf 1925315)) (node (lf 2056383) (lf 7969840191345168711688) (lf 2056383) (lf 2056383))) (node (node (lf 1384581) (lf 119859854442586) (lf 1384581) (lf 1384581)) (node (lf 1630405) (lf 981879284283686956) (lf 1630405) (lf 1630405)) (node (lf 16846266603) (lf 122606955462698) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 8707836057283482812428) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2885787659) (lf 3195235) (lf 990885382684344362) (lf 2885787659)) (node (lf 1433647) (lf 138552693194768) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 9298276011418640646208) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1098986074036666436) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1946329107) (lf 13086867472) (lf 990895278289027128) (lf 1946329107)) (node (lf 30239992635415) (lf 9298122869240100470812) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 122604673761288) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 6567671468958578475016) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 107214061289518) (lf 8560262138778398425162) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 1116985074618466344) (lf 16980091053) (lf 16980091053)) (node (lf 16443547845) (lf 1004400583371014164) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 8707908112678497615880) (lf 8657838145) (lf 8657838145))) (node (node (lf 100617059360903) (lf 837755296490422288) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143113) (lf 954868685796278318) (lf 15638143113) (lf 15638143113)) (node (lf 13429788193594314407980) (lf 882803389875388466) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359035) (lf 801722101290909716) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3326269) (lf 891794094777892884) (lf 155653)) (node (lf 1035927981531660455) (lf 1134992876326060048) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12175328519692063694914) (lf 1135023666007867438) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484325) (lf 1004421476105519154) (lf 16980484325) (lf 16980484325))) (node (node (lf 5033517067) (lf 3178857) (lf 7453331375972059414570) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 1117012562409111568) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510599237781) (lf 119853210615886) (lf 121510599237781) (lf 121510599237781)) (node (lf 8121147507) (lf 1004413780866187334) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537312389) (lf 13087146000) (lf 972885277557686328) (lf 10537312389)) (node (lf 1107989974220161174) (lf 1134992876326617116) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1567320846287716380) (lf 882780300131205128) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727732084797) (lf 8117197971152999383048) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 88521223348365) (lf 107214061568046) (lf 8707836095766389784658) (lf 88521223348365)) (node (lf 532543) (lf 6715398563727063498796) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1004406080929234964) (lf 7047274567) (lf 7047274567)) (node (lf 3162371) (lf 7231790286609372577804) (lf 3162371) (lf 3162371)))) (node (node (node (lf 873778601320824964) (lf 3260743) (lf 9002857866071852417044) (lf 873778601320824964)) (node (lf 15637749927) (lf 864785690750451728) (lf 15637749927) (lf 15637749927)) (node (lf 1941701) (lf 9298023804341949300790) (lf 1941701) (lf 1941701)) (node (lf 7584211049) (lf 118753631862840) (lf 7584211049) (lf 7584211049))) (node (node (lf 9887652997285959254020) (lf 3482023) (lf 8117540263416377835562) (lf 9887652997285959254020)) (node (lf 4362461201) (lf 756690506821730332) (lf 4362461201) (lf 4362461201)) (node (lf 65426780905495) (lf 138552693194848) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150697582724241866934) (lf 972888576562495562) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 774711497837576227) (lf 1062977062656868408) (lf 14429905047)) (node (lf 67623924949019) (lf 6715398561528040243240) (lf 67623924949019) (lf 67623924949019)) (node (lf 1827035) (lf 1062954524547579912) (lf 1827035) (lf 1827035)) (node (lf 139105067180253) (lf 6936741458422261956616) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319055) (lf 981891933633462330) (lf 1319055) (lf 1319055)) (node (lf 1597507) (lf 9150404810258172526636) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 1044916484390510612) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244301) (lf 9002776796880513089548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1006706695) (lf 3227987) (lf 9003056024455457079316) (lf 1006706695)) (node (lf 129204361715851) (lf 95665028186128) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 963886880972783674) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1004411581171810364) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 3375485) (lf 8117414167024857743410) (lf 5301985295)) (node (lf 11289920813158002606098) (lf 954858788983521308) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120901719) (lf 136347495825504) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554777) (lf 1099000918718709842) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3959660571) (lf 1116999921246863400) (lf 8117513251714218213436) (lf 3959660571)) (node (lf 35738222026781) (lf 9297978760649094119464) (lf 35738222026781) (lf 35738222026781)) (node (lf 942147) (lf 882810539720867852) (lf 942147) (lf 942147)) (node (lf 1007735) (lf 891787497708126216) (lf 1007735) (lf 1007735))) (node (node (lf 270353) (lf 14227996707) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 1116987273641574444) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 1004413778718703654) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3522845) (lf 8707709956493916209164) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3244381) (lf 8707836071577133973542) (lf 7305658333200028598407)) (node (lf 7315234829) (lf 105559559241744) (lf 7315234829) (lf 7315234829)) (node (lf 8043744303020015894674) (lf 116561118363712) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641320661) (lf 972885278027612228) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570256915) (lf 138551552344099) (lf 9002983983354093436978) (lf 5570256915)) (node (lf 16443138197) (lf 85768350056476) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357961242) (lf 860268901815189512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615675) (lf 1062977062656868415) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025429) (lf 107213927219244) (lf 8707836088069808390212) (lf 33537051025429)) (node (lf 16980091067) (lf 1134999473396236328) (lf 16980091067) (lf 16980091067)) (node (lf 7852597349) (lf 1044957718492545036) (lf 7852597349) (lf 7852597349)) (node (lf 1827007) (lf 7969876220142187741192) (lf 1827007) (lf 1827007))) (node (node (lf 1368103) (lf 136352529055840) (lf 1368103) (lf 1368103)) (node (lf 14564253833) (lf 1135001672419639340) (lf 14564253833) (lf 14564253833)) (node (lf 16846250187) (lf 1004413778987139114) (lf 16846250187) (lf 16846250187)) (node (lf 3326257) (lf 9003074034455920082956) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 990873288056438804) (lf 155655)) (node (lf 1384489) (lf 837761893560287248) (lf 1384489) (lf 1384489)) (node (lf 15772377291) (lf 9298140893534214635566) (lf 15772377291) (lf 15772377291)) (node (lf 1957999) (lf 1098983324385181746) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3309929) (lf 7305793452179133595690) (lf 13624254603)) (node (lf 855780147877691534) (lf 136347495825424) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330671253) (lf 136347495825486) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896951) (lf 990900776048754758) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 878296495806578716) (lf 1044943972181000248) (lf 1237015)) (node (lf 66524816023607) (lf 6420241649148895789096) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353243) (lf 1004411577682149384) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558077) (lf 6567707497755597504520) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 121506572181645) (lf 878307492667850806) (lf 8707854113463434182744) (lf 121506572181645)) (node (lf 1581247) (lf 783720899605282860) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 891817739512496148) (lf 6912794663) (lf 6912794663)) (node (lf 3252619) (lf 8707529812508821061644) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 8117459186528457113620) (lf 4630585349)) (node (lf 1400875) (lf 981879282806915088) (lf 1400875) (lf 1400875)) (node (lf 1941645) (lf 1117009268035223606) (lf 1941645) (lf 1941645)) (node (lf 8657969257) (lf 127556167467064) (lf 8657969257) (lf 8657969257))) (node (node (lf 11610988683) (lf 3228021) (lf 8707908131370195288106) (lf 11610988683)) (node (lf 3020234769) (lf 6715389547731715719196) (lf 3020234769) (lf 3020234769)) (node (lf 119311441748167) (lf 981902372954128470) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122665) (lf 1044946177043005514) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5972877333) (lf 878301994170105896) (lf 7453367414664683094076) (lf 5972877333)) (node (lf 94905178124558541550600218) (lf 783718700582027304) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517664) (lf 1099000913752653832) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224653501) (lf 8707628889501600137224) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269903) (lf 1135014320964337722) (lf 1269903) (lf 1269903)) (node (lf 680003) (lf 837764095133827116) (lf 680003) (lf 680003)) (node (lf 108807751488355205487820840) (lf 1099000914557960212) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178773) (lf 846753699786588172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 846767993437749286) (lf 4764852231)) (node (lf 1053937981860438154) (lf 864791188308672528) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12470404365078690807826) (lf 9150548933142830039098) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315731) (lf 1004421476776607804) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973581) (lf 3539325) (lf 7969876243231931924530) (lf 1140973581)) (node (lf 16308953267) (lf 954863187030097948) (lf 16308953267) (lf 16308953267)) (node (lf 136903762043093) (lf 122605479125012) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641238745) (lf 1044953867785855064) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537361555) (lf 878297596391964716) (lf 8560262131081817030716) (lf 10537361555)) (node (lf 68723570860061) (lf 837761897184313384) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 891789698409218060) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 990866690986672136) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 136353670520952) (lf 6510092321) (lf 6510092321)) (node (lf 12027736546106338197510) (lf 116559776186412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 1044940128051331110) (lf 7315742763) (lf 7315742763)) (node (lf 3473695) (lf 8560172032700990390284) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2751602697) (lf 3408225) (lf 7969795174040592597034) (lf 2751602697)) (node (lf 15906218155) (lf 6443089936) (lf 15906218155) (lf 15906218155)) (node (lf 121510599237843) (lf 981890278326222912) (lf 121510599237843) (lf 121510599237843)) (node (lf 16443662549) (lf 1004423676336767044) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013707411) (lf 94560953065488) (lf 9003056040948131495986) (lf 12013707411)) (node (lf 2007189) (lf 116558702444572) (lf 2007189) (lf 2007189)) (node (lf 9224371956933029675210) (lf 1004393985495842824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 1099005865245966440) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129505521677) (lf 1116987273641295907) (lf 9003002007648207601732) (lf 51129505521677)) (node (lf 12953559213) (lf 1135023665605214248) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 1098955282677751820) (lf 7852564549) (lf 7852564549)) (node (lf 8658067569) (lf 8117513223126915891208) (lf 8658067569) (lf 8658067569))) (node (node (lf 88859811084653856798556166) (lf 138551552344176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613961) (lf 7084369475098456277038) (lf 1613961) (lf 1613961)) (node (lf 1941613) (lf 1044940128319766570) (lf 1941613) (lf 1941613)) (node (lf 3277107) (lf 6936741465019331723284) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7231970434992514236436) (lf 1138821)) (node (lf 31338833174537) (lf 963862685005709328) (lf 31338833174537) (lf 31338833174537)) (node (lf 1810635) (lf 1116988373153480750) (lf 1810635) (lf 1810635)) (node (lf 7449960527) (lf 107758515421240) (lf 7449960527) (lf 7449960527))) (node (node (lf 7453250302387237781643) (lf 3195245) (lf 8560172049193664806954) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 6420223628153316507676) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117540287063797563540) (lf 1117010369560117334) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130791) (lf 1044957722384859206) (lf 16712130791) (lf 16712130791))) (node (node (lf 712727) (lf 107212853329948) (lf 972892974139195448) (lf 712727)) (node (lf 66524816023593) (lf 774711500119310376) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053717661) (lf 1004418174752014344) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727329235005) (lf 8707529810309797806088) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615939732) (lf 981891933365026870) (lf 9003074076237361938520) (lf 8117414157133615939732)) (node (lf 1581121) (lf 6863008545114027376684) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1004413777510744084) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 7969741114352389636108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9002920916466635718676) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1135001672419213328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970471896088716) (lf 9150548930943806783542) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679251) (lf 129755190755384) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 3252619) (lf 882803388063350834) (lf 1171471)) (node (lf 7583670289) (lf 954857689471877148) (lf 7583670289) (lf 7583670289)) (node (lf 9076798002144061571270) (lf 1117010363385905238) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621024345) (lf 1062972121162809418) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 3825377289) (lf 107213658636328) (lf 8707746011679214305340) (lf 3825377289)) (node (lf 138001260109995) (lf 6863008542915004121128) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 1004393985764278284) (lf 843877) (lf 843877)) (node (lf 139104127525053) (lf 7748434226463977652232) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826967) (lf 14228676686) (lf 1826967) (lf 1826967)) (node (lf 1728707) (lf 864785691690139692) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860028456) (lf 1004400584578973734) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326229) (lf 990868890009927692) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3227993) (lf 7969840207837843128358) (lf 10134560903)) (node (lf 4094009387) (lf 1135007169977434128) (lf 4094009387) (lf 4094009387)) (node (lf 120410953392339) (lf 1116994970223247418) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867123) (lf 1099000917242314812) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035172900632860393480) (lf 3441023) (lf 9002902918560800620594) (lf 10035172900632860393480)) (node (lf 133602945163411) (lf 837755300114546716) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 122609103093823) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284696) (lf 1062968266563772504) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627475) (lf 878304193461829676) (lf 9003002003250161090620) (lf 12550627475)) (node (lf 68723570745373) (lf 954868685393625128) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 1004413776973873164) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 7231970428395444469768) (lf 2056439) (lf 2056439))) (node (node (lf 352291) (lf 117660831318102) (lf 352291) (lf 352291)) (node (lf 14430036103) (lf 963864885774172204) (lf 14430036103) (lf 14430036103)) (node (lf 7181262891) (lf 1062972118746890278) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 9002902897670079692812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92368171745412) (lf 3514795) (lf 882798990016839722) (lf 92368171745412)) (node (lf 15906349229) (lf 14227865616) (lf 15906349229) (lf 15906349229)) (node (lf 121510330785989) (lf 1135012667535917120) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205973) (lf 1062957277017636932) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161436819) (lf 107214597963792) (lf 909830483788398648) (lf 14161436819)) (node (lf 31339772796951) (lf 963856088607408156) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956382669815962) (lf 74771019005960) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1099008066416705644) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 878301994572759086) (lf 8560262136579375169606) (lf 51131384569869)) (node (lf 139101174472877) (lf 981877084186689576) (lf 139101174472877) (lf 139101174472877)) (node (lf 1908965) (lf 860280997248581652) (lf 1908965) (lf 1908965)) (node (lf 8658034785) (lf 8707836055084459556872) (lf 8658034785) (lf 8658034785))) (node (node (lf 127005338443943) (lf 774704900767711248) (lf 127005338443943) (lf 127005338443943)) (node (lf 1908953) (lf 7896044228741662457902) (lf 1908953) (lf 1908953)) (node (lf 13429788193594314408036) (lf 97862910672946) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424567) (lf 8560054943508725055508) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 7969840197942238478356) (lf 1204359)) (node (lf 7046897705) (lf 1134999473395925008) (lf 7046897705) (lf 7046897705)) (node (lf 15906611403) (lf 837769593765707830) (lf 15906611403) (lf 15906611403)) (node (lf 16040943791) (lf 122608834625592) (lf 16040943791) (lf 16040943791))) (node (node (lf 80999653353768227677749252) (lf 3342701) (lf 8707755008982864412714) (lf 80999653353768227677749252)) (node (lf 7583686701) (lf 954855490448588828) (lf 7583686701) (lf 7583686701)) (node (lf 1761367) (lf 1117012568583372890) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1098987173548294214) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159251) (lf 107212853477404) (lf 1098997064119550008) (lf 12282159251)) (node (lf 33539064487979) (lf 774711501327269928) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1004423672310235144) (lf 794719) (lf 794719)) (node (lf 114852675792889672121417788) (lf 7969741112153366380552) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221199) (lf 1135014320695902262) (lf 221199) (lf 221199)) (node (lf 106115624304800) (lf 7896026213243641315372) (lf 106115624304800) (lf 106115624304800)) (node (lf 9076870068535266164902) (lf 990873288056496148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 7305676342096147333132) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3490127) (lf 9002983966861419020308) (lf 1155205)) (node (lf 129204361732267) (lf 116559909863440) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197523471) (lf 1135007169977909302) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255332403) (lf 882810542942093372) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154239499) (lf 3506553) (lf 1098976173398360114) (lf 3154239499)) (node (lf 7583834129) (lf 774704905331245084) (lf 7583834129) (lf 7583834129)) (node (lf 9076798001593970114710) (lf 1117012562409160794) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643491687329514818043960) (lf 1004423677276291154) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10330573015638220111880) (lf 107213658783784) (lf 8117477222917199183932) (lf 10330573015638220111880)) (node (lf 9224227824150619963546) (lf 7896026211044618059816) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 105012756152332) (lf 942183) (lf 942183)) (node (lf 9445872513899808129212) (lf 8707664918298619166728) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270365) (lf 138551552344142) (lf 270365) (lf 270365)) (node (lf 1459221259480481796) (lf 9150449846254446313516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16712016101) (lf 1004406082137194534) (lf 16712016101) (lf 16712016101)) (node (lf 3522841) (lf 7231970430594467725324) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 7969876236634862157862) (lf 13355835527)) (node (lf 59927477723179) (lf 1116994970222805008) (lf 59927477723179) (lf 59927477723179)) (node (lf 133604958691475) (lf 105560633098304) (lf 133604958691475) (lf 133604958691475)) (node (lf 1675405039932162148) (lf 909834889686761540) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3422724115) (lf 107212852977692) (lf 8707809056576439468082) (lf 3422724115)) (node (lf 12685041813) (lf 864776896805077020) (lf 12685041813) (lf 12685041813)) (node (lf 51133398212635) (lf 127558314950719) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 1044957723861254236) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 116559775817772) (lf 7969885260326791331908) (lf 14698373275)) (node (lf 106115557187741) (lf 9298023796645367906344) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 990868890211549196) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 8117414143935113560072) (lf 2023663) (lf 2023663))) (node (node (lf 1876137) (lf 119859854573658) (lf 1876137) (lf 1876137)) (node (lf 13356277897) (lf 9150566939844758159404) (lf 13356277897) (lf 13356277897)) (node (lf 15906726091) (lf 882810541734133802) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 9002983962463372509196) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033271307) (lf 3228003) (lf 1044928579018096682) (lf 5033271307)) (node (lf 3154468903) (lf 117654187327504) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 117661971955790) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549861) (lf 1098986069003329604) (lf 16980549861) (lf 16980549861))) (node (node (lf 1946329093) (lf 14228676624) (lf 1044938474622779448) (lf 1946329093)) (node (lf 93696104730989123407855638) (lf 981870487116922908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 846751500964691976) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 630578718380752904) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 116561320198190) (lf 9003002010946742485066) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 1134999473396383784) (lf 16980091037) (lf 16980091037)) (node (lf 2007269) (lf 81370236256276) (lf 2007269) (lf 2007269)) (node (lf 17249050873) (lf 9003074032256896827400) (lf 17249050873) (lf 17249050873))) (node (node (lf 127005875364007) (lf 864776894657298448) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874094915720) (lf 864786793483468846) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 13429788191944845590572) (lf 1004410480989077554) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3391803) (lf 8117369114535909539860) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 909808493555810324) (lf 286725)) (node (lf 1035923583082487942) (lf 774711497837576208) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12175256455500754599946) (lf 963865984212058158) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 1004423675128807474) (lf 15906676909) (lf 15906676909))) (node (node (lf 9597722763) (lf 3211625) (lf 8560136020396645777450) (lf 9597722763)) (node (lf 96218744414351) (lf 7516979216) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704738771141) (lf 7516979278) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121147495) (lf 1004418178912763974) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 136352529055760) (lf 1044942872669356088) (lf 14295474325)) (node (lf 1107989974220062870) (lf 1116978477548830748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853205) (lf 1004410478170505224) (lf 14832853205) (lf 14832853205)) (node (lf 68727732019293) (lf 8707493781512778776584) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506840682645) (lf 1116999921649516590) (lf 9002984000946279481426) (lf 121506840682645)) (node (lf 516155) (lf 6862972516317008347180) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 882810540257738772) (lf 7047274535) (lf 7047274535)) (node (lf 3187075) (lf 7969660049559096819724) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8117450179329202356244) (lf 1089541)) (node (lf 128104447402121) (lf 94563234840592) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613965) (lf 981901279213862966) (lf 1613965) (lf 1613965)) (node (lf 70926084186217) (lf 122610042732600) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887652997286160605188) (lf 3539315) (lf 8707836073776157229098) (lf 9887652997286160605188)) (node (lf 7583834159) (lf 9150341751067296202780) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038939215151174) (lf 136353669906544) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 1004421477716131914) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 774711499381112872) (lf 1099005860212703288) (lf 963870385950048390)) (node (lf 94902964506261946789871642) (lf 6862972514117985091624) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827031) (lf 1062924286098661384) (lf 1827031) (lf 1827031)) (node (lf 139105067180221) (lf 7231889363602151653384) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564833) (lf 107214866743354) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 9297978762848117375020) (lf 565315) (lf 565315)) (node (lf 66527500738601) (lf 1044957719029415956) (lf 66527500738601) (lf 66527500738601)) (node (lf 3293453) (lf 7969795157547918180364) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 9003074038853966594068) (lf 2617319431)) (node (lf 129205167022219) (lf 1116988373152940048) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026216531) (lf 116560715579450) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 1004413780195098684) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 3391869) (lf 8560136024794692288562) (lf 11745222795)) (node (lf 11289920815357025861650) (lf 783712103512260636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8120967257) (lf 138546787516512) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456473) (lf 990910671653404760) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 6107144219) (lf 1135014319756378152) (lf 8560235109484052758588) (lf 6107144219)) (node (lf 68723839311931) (lf 7084387486198430908456) (lf 68723839311931) (lf 68723839311931)) (node (lf 942115) (lf 882782499154460684) (lf 942115) (lf 942115)) (node (lf 974959) (lf 909801896486043656) (lf 974959) (lf 974959))) (node (node (lf 532513) (lf 14227996739) (lf 532513) (lf 532513)) (node (lf 47834057990151) (lf 963886880033259564) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 1004418176765280294) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 9002857861673805905932) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3277149) (lf 9002983976757023670310) (lf 1122313)) (node (lf 59927477723149) (lf 105560632983568) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929188018558074372242) (lf 1135023667215827008) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114419) (lf 1004421477313478724) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 107212852920336) (lf 8560280139982768406578) (lf 5570453523)) (node (lf 1548437) (lf 963886878959517724) (lf 1548437) (lf 1548437)) (node (lf 104576584825608357357895706) (lf 666607518017028104) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255332443) (lf 1062977068226936936) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237069845) (lf 94565516541987) (lf 9002983993249698086980) (lf 51129237069845)) (node (lf 103916399599773) (lf 963886879764824104) (lf 103916399599773) (lf 103916399599773)) (node (lf 7047258181) (lf 1062954524816015372) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 8117450172732132589576) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 30239724216359) (lf 138551552344160) (lf 30239724216359) (lf 30239724216359)) (node (lf 15637995657) (lf 1116987273641852972) (lf 15637995657) (lf 15637995657)) (node (lf 16846250155) (lf 1004418177033715754) (lf 16846250155) (lf 16846250155)) (node (lf 3162419) (lf 747678905762365460) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 1044916484390191124) (lf 155659)) (node (lf 3825541159) (lf 864783491727163408) (lf 3825541159) (lf 3825541159)) (node (lf 14698504331) (lf 95665028595758) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 1099000916571226162) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 3342697) (lf 7453367404769078444074) (lf 11476787339)) (node (lf 1071961176664260774) (lf 138546787516432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206549) (lf 981902380738756694) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986798647) (lf 1004423676470984774) (lf 7986798647) (lf 7986798647))) (node (node (lf 188435) (lf 878297595318222876) (lf 1062958370958917688) (lf 188435)) (node (lf 3825655849) (lf 6715389554328785485864) (lf 3825655849) (lf 3825655849)) (node (lf 14832853149) (lf 909832137216704520) (lf 14832853149) (lf 14832853149)) (node (lf 70926889492573) (lf 666607515399782408) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121508719730829) (lf 107214598160438) (lf 9003002018643323879512) (lf 121508719730829)) (node (lf 1564859) (lf 783720900679024684) (lf 1564859) (lf 1564859)) (node (lf 16040927463) (lf 891794096455729172) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 9002677717688710758412) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 8707754996888236507156) (lf 1409392645)) (node (lf 32438747504683) (lf 94564442800144) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906611397) (lf 1135023666544738358) (lf 15906611397) (lf 15906611397)) (node (lf 13577380161132323242088) (lf 127550328922168) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246853) (lf 3277173) (lf 9003056036550084984874) (lf 10537246853)) (node (lf 7583670313) (lf 6862963500321660567580) (lf 7583670313) (lf 7583670313)) (node (lf 135804250415315) (lf 9150566962934502342742) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 1044946171204460618) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2214764553) (lf 878304193193394216) (lf 7748515319844572790844) (lf 2214764553)) (node (lf 138001394393267) (lf 783718701655769128) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537184) (lf 666609717040283660) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527069) (lf 9002776794681489833992) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564827) (lf 116561320345664) (lf 1564827) (lf 1564827)) (node (lf 1614019) (lf 837764096207568940) (lf 1614019) (lf 1614019)) (node (lf 13282160193960349040680) (lf 860280998456541222) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227925) (lf 882782497342423052) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764917767) (lf 3490135) (lf 972868784883171366) (lf 4764917767)) (node (lf 1053944578930204810) (lf 100062001020944) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 12470512451469747699730) (lf 9298140900131284402234) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16309182643) (lf 1004423675799896124) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973577) (lf 3359103) (lf 8117450195821876772914) (lf 1140973577)) (node (lf 12550824083) (lf 819740901605031964) (lf 12550824083) (lf 12550824083)) (node (lf 16711885015) (lf 122606687084582) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185305) (lf 1044957723592818776) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361547) (lf 819749693805658147) (lf 8707836083671761879100) (lf 10537361547)) (node (lf 35738221912093) (lf 9150422822457658785832) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990885) (lf 1004411577950584844) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 1044909887320424456) (lf 2105583) (lf 2105583))) (node (node (lf 12953329821) (lf 138552693776508) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504384708614) (lf 1117009267364134956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960523) (lf 1044926379995160614) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 8707745985290935238668) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 8707664936990316838954) (lf 9740061023700435124228)) (node (lf 103915460059277) (lf 7516831760) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307530437) (lf 9298140903429819285568) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104933028069) (lf 1044942878508122180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161191059) (lf 94562496643088) (lf 9003074055346641010738) (lf 14161191059)) (node (lf 134153036513428) (lf 1117009266290393116) (lf 134153036513428) (lf 134153036513428)) (node (lf 8191345281055680184474) (lf 860280996443275272) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 1099005860212703327) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 1116987273641484332) (lf 8707908145663846449220) (lf 33537050976269)) (node (lf 12953559197) (lf 963862685677174824) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 1099000914021089292) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 9002956938666584981512) (lf 8658067553) (lf 8658067553))) (node (node (lf 88859811120682653817520134) (lf 1135043453861691459) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143173) (lf 7896026214343152943150) (lf 15638143173) (lf 15638143173)) (node (lf 68727060930667) (lf 1044957720505810986) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309875) (lf 7231889370199221420052) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7305757411287486660628) (lf 1204357)) (node (lf 57728185999399) (lf 92365419511824) (lf 57728185999399) (lf 57728185999399)) (node (lf 1941707) (lf 1135002771931398190) (lf 1941707) (lf 1941707)) (node (lf 7449960495) (lf 122608700391480) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 3244397) (lf 8707746001783609655338) (lf 1155085)) (node (lf 3154485289) (lf 6715371533333206204444) (lf 3154485289) (lf 3154485289)) (node (lf 9002984002601856041108) (lf 1135024768069632086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 1062958376529264710) (lf 16712130775) (lf 16712130775))) (node (node (lf 3691175955) (lf 116561320050716) (lf 990910671452045368) (lf 3691175955)) (node (lf 8120705081) (lf 954857690277183528) (lf 8120705081) (lf 8120705081)) (node (lf 16980353181) (lf 972852292678778888) (lf 16980353181) (lf 16980353181)) (node (lf 68726792364093) (lf 9002677715489687502856) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939724) (lf 107214598307894) (lf 8707908158857985982556) (lf 8117414157133615939724)) (node (lf 4362575929) (lf 7084369473998944649260) (lf 4362575929) (lf 4362575929)) (node (lf 16577781959) (lf 1004418175557320724) (lf 16577781959) (lf 16577781959)) (node (lf 3326211) (lf 765688906225369100) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 8117513229723985657876) (lf 10000343173)) (node (lf 90068884532266470469812234) (lf 819750793317302288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 9150566945342316298294) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679219) (lf 129749620613176) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973575) (lf 3375481) (lf 972875381952938034) (lf 1140973575)) (node (lf 4362412049) (lf 7895981168451274506268) (lf 4362412049) (lf 4362412049)) (node (lf 8191327264458147414166) (lf 1135024762163822678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 1098989367538212938) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972860937) (lf 116561320149032) (lf 9002893916859104002108) (lf 5972860937)) (node (lf 7010609527555859234970) (lf 7084369471799921393704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 860280996711710732) (lf 876645) (lf 876645)) (node (lf 9445872513900345131228) (lf 7969795155348894924808) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1826959) (lf 117660831105102) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 954868685662060588) (lf 1613893) (lf 1613893)) (node (lf 16712016103) (lf 105014500982822) (lf 16712016103) (lf 16712016103)) (node (lf 3375385) (lf 1044912086343680012) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 8117414160427787976742) (lf 11208302727)) (node (lf 3020251149) (lf 864793387331960848) (lf 3020251149) (lf 3020251149)) (node (lf 133605092925651) (lf 1135009369001164858) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867109) (lf 891820491177246788) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1204243) (lf 3473791) (lf 7748542335944778924082) (lf 1204243)) (node (lf 133603213598867) (lf 9150422815860589019164) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 122609640030271) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933528) (lf 1062972122102333528) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698111123) (lf 878307491996762156) (lf 8707908141265799938108) (lf 14698111123)) (node (lf 11658900736126696652828) (lf 864783493874843688) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1892547) (lf 1004418175020449804) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 7453331357280361742344) (lf 2056431) (lf 2056431))) (node (node (lf 417827) (lf 1117010368419266646) (lf 417827) (lf 417827)) (node (lf 15503777927) (lf 9150548925446248644652) (lf 15503777927) (lf 15503777927)) (node (lf 109412288176133265261412394) (lf 1098983323579875366) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3260711) (lf 8117540246923703418892) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138699) (lf 3539297) (lf 909820588183715882) (lf 1138699)) (node (lf 15906218125) (lf 14227996688) (lf 15906218125) (lf 15906218125)) (node (lf 134705007206611) (lf 1116998268758130752) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114405) (lf 1062957271447494724) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 107214866432016) (lf 945859281344233528) (lf 7748434236364146507923)) (node (lf 65424767508531) (lf 963856089681149980) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810525) (lf 105012487716872) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 5460866824533992112136) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127537679366701088780) (lf 878304193596047406) (lf 8707836089169320017990) (lf 85837127537679366701088780)) (node (lf 139101174472861) (lf 9298140890235679752232) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613413) (lf 1004396185324437524) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 9002983960264349253640) (lf 8658034753) (lf 8658034753))) (node (node (lf 100616656707719) (lf 783712100156669968) (lf 100616656707719) (lf 100616656707719)) (node (lf 1777801) (lf 837765194645454894) (lf 1777801) (lf 1777801)) (node (lf 110016824881924623630630956) (lf 122607492333618) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506487) (lf 8707628896098669903892) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 8117414150532183326740) (lf 1597575)) (node (lf 7046766601) (lf 783720896249823248) (lf 7046766601) (lf 7046766601)) (node (lf 14832722061) (lf 954868686333149238) (lf 14832722061) (lf 14832722061)) (node (lf 16040911023) (lf 122609103093816) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 9002920928561263624234) (lf 9887580933094851559428)) (node (lf 4362461225) (lf 7895963154052764991516) (lf 4362461225) (lf 4362461225)) (node (lf 48934106587207) (lf 1135026967092887642) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 1098987168514957382) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 107212853608476) (lf 1044956066809086008) (lf 14429642899)) (node (lf 67624059232307) (lf 774711502401011752) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 1044940126038065160) (lf 778331) (lf 778331)) (node (lf 114852675792886373586534460) (lf 8560036922513145774088) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664369572614215221262) (lf 107214866595898) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 140750441922748) (lf 8043600165833586163756) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908841) (lf 990873288258060308) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 7969759128750899150860) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3539279) (lf 8560280123490093989908) (lf 1220741)) (node (lf 102815948431499) (lf 963865983540641808) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322920488879339946054) (lf 864793389479493690) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7718199347) (lf 882808887433527356) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 3539321) (lf 7231970451485188653106) (lf 5301723147)) (node (lf 11216124835161132335144) (lf 9150359765465805717532) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1777753) (lf 1135026961187078234) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445145505848) (lf 1044950569250971730) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028833030750228) (lf 92366493253667) (lf 8560199080687033729084) (lf 10330573028833030750228)) (node (lf 9224227823600260169882) (lf 819747497601056808) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 122604942196748) (lf 942187) (lf 942187)) (node (lf 9335178535360133824700) (lf 9002812823478508863496) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214830097) (lf 117661972848726) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 9298023798844391161900) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835899561) (lf 882810541465698342) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375389) (lf 7305757406889440149516) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 7969885243834116915238) (lf 11208417415)) (node (lf 59926403964941) (lf 1135009369000722448) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 963886881375436864) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407238955417700) (lf 909834883244310596) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 5570207763) (lf 119859854393379) (lf 8117540267814424346674) (lf 5570207763)) (node (lf 16443220147) (lf 864776897878818844) (lf 16443220147) (lf 16443220147)) (node (lf 67626072694859) (lf 860264503768612872) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615731) (lf 1062970465587028060) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 116561320181804) (lf 8117459212916736180292) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 116559507472424) (lf 139101174472891) (lf 139101174472891)) (node (lf 1089999768121016514) (lf 1004423672578670604) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2023647) (lf 8560136001704948105224) (lf 2023647) (lf 2023647))) (node (node (lf 1417349) (lf 1117012567442522202) (lf 1417349) (lf 1417349)) (node (lf 1777863) (lf 9298140892434703007788) (lf 1777863) (lf 1777863)) (node (lf 15906726059) (lf 1004410480452206634) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 8560280119092047478796) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2885804043) (lf 3260771) (lf 1062942977796014122) (lf 2885804043)) (node (lf 3154468879) (lf 117655261069328) (lf 3154468879) (lf 3154468879)) (node (lf 134704470319253) (lf 14227865678) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549845) (lf 1099000917779185732) (lf 16980549845) (lf 16980549845))) (node (node (lf 1243008891726479364) (lf 117660831105040) (lf 1062952873400696888) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 9150566931048665137180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 860290892048072712) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 6936606350433440595976) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86322065875085) (lf 963877534318641198) (lf 9003056054142271029322) (lf 86322065875085)) (node (lf 139100905906333) (lf 1116985074618597416) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876165) (lf 122605479067668) (lf 1876165) (lf 1876165)) (node (lf 17249050817) (lf 6272559594774731063308) (lf 17249050817) (lf 17249050817))) (node (node (lf 127005338427527) (lf 85768349646864) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 9150449847353957941294) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358828) (lf 1004411580500721714) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3440955) (lf 9002812830075578630164) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p34163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x446c38882e10cbe18dc85b51e7909623443db47878afa44748fc88130f0e21048fd84d509d2479c88a900b0c6a114407382e1216d47ee8fb85510a9a10428fcc561077947de2b0857f220a0ee48fb88170f1a225c3d288130f0e21e42a28f4b0afe44141d3808d1f6600a4049907923f201dc2be911d0b9a483c8fd90b6a4331c442fe45458a8a1f6a90bc415222517de40f88128a8b17dc2a28fb3011641e490c85790afa447490d8637216e14fc88d8259241f158490745458afa447490d8637216e151c2a2853f0a7a15e490b911aa41f17f4389920ea42f00c490b82db04ce43e290dd1f70bee15842bf9105074e0ee4409878710f2486c889809320f207542e685490b0a48761f1910a87730e9c1dc521b8b9617dc2bf9105074e15f488e856110f20f8c88585850a9248640ea921b20f243e4389808b0bfa099c7d9521b83ae0b6c85b5219874e158444b878d102e0ee2906c893118221e2905c6290bf1211e388865e8fb70fb488247d38b9617e23c5c16101fd17de3e9857d223a15442bc8039223600943c5862904a615fc8828579223615843ed8fb304e609ac87c90790e2617342fb8893112e1e1c3c687e7102e0e9c8f79201201646f407690b68fb7094c0189201102e1e3444b85fb0bf21c4c2e690f904d241e23c5c7d30afe44142be85610f163ecc01887db108e48061d383c0908f15e488d85510072009406b911d0ac2153440988170f0e1e343f38897108e0b6c85b81d70c6e0b1c18d824f20f246ee2e6825f0bf1211e2bc911b223a43e442388878e2617ea3edc5790c52446a3c5c7d30af2446c3ed90f9108e18a42bc911b0afa4474389878b0bf5211e87c857904c6446a3c5c0390ac222543c58887108e01d23edc0390fa6154401287db2016035c2bf9105074e15e488d857d223a15842a691ef1026205c31487870f1a1f9c44b82db240242dc2fc81d70c6e0b1c12c831b049e41e2423c20d044616bc2c3904e8fb7062c05947d3908e15e488d87d321f215fc882803305ce402a3e9c057209e084c2b0857d223a010c02b904f00b2442c2c2801d108e482c83c825d0b9a1c4c3e9878723751f4e12e85cd0006074c2a787d30fb61f9c0f78237237a0bc418d82d9216d482e423805500a6004c7118e270afe441401880331f66402c13580b302fe06140dc484780aa014c009857d223a15842a68e231c4e15fc88285792236483483c88471f6609ac126824f04f6482c87c92190372054436752198e2601648858057209e074c2c283a90086004c0598185077a402c409881710321e1c3c6879124021f4c44b88af0bea07b42d48660a4170154029801324160cc40dc484780ae413c2bf91050af2446c02c910b0b0a0ea413285610af2446c1de88170f1a21940e9857d223a15442a692170a7e172c889841109aa211c87c8713082a445c0ba8504908f20643c88579223615841738846a42f15841de88130f0e21e42bc911b0a92485431b8713216e483e16d90f8a41b015c827857f220a15e488d80592216074c2c283a9008615f488e85610b9a4834129920f04a617340e9827321f21c4c314821304fa17dc0f691b3112548362bf91050af2446c2e6805922160ea42be911d0ac2483487c825d0e2648561de85fd2427205c908c8b5112d483602b904f0afe44142bc911b0b9a016488581d30752158412c920d241f3ecc03d83bd10261e1c3ed827d0469483602a80530026388c713920b0372060e0c180b2a417062405952098afe4412903c27d20f1211e423900aa40b1614901c6290b5d47d68fa87da908f211c45791e70cbe1c4488b52018b96444c2a0853f083e47bc88b88190e2247fe3c888af0cbd47ee16081d70ac215442a58e230c6e15242c285872216413c03183d923f608248fec6a3024a0c128fdc2231e96034c13280a0a3f3097c8fbc579223520ae41591f59182204a8f9c0d31e9547c62138fb2a3df15b401983c0a3db037c07f51eb8d46049425c51e98386067c29787c711a221aa8f3c4d509d244541d6863501be11423d8c89f0f6147960cf885b11921f228f1c82b11821e82361c6c30d921d9a8f0c1150d12050435f91df8f7621d445e51dd834a068c149875d060d476e1c481130d160bfc35f87f311a222da367c08b01651b1e36386cf0ecd17fe02f82088bf717fc29b85faa3b3172c2fe51d7a0020ba480951d585d20b6c7ff51d38df60ce28e8c007000a4742075c0eb01d206e23a0c39305211cfe39f874b0e81474631b82c4904f21a441351b7a36e1f6a8e7c8c11055207e3c3881ea39b001c000858703d946f600380052379472e40f88c11109472646087daa38f1c4c2fe51c58f22211a8e1c585079947062d891bf8f16221a8dec31d0c6e0b1a3f6c7910fd920863c588208fab1f5446187e8a377224c2fe47958f2a1f7a8dcc82b236f2304449483391861f52146c39305191e563ca8832a36b1dcc35d51b391821f4a3f5c7eb0fbb22d43ee51b18ede1de42fa51af8b0e16c23d5c8a50f55048e08f8123004946b6090811d00490e861c683a0a357018c10451a98ff62344462508984ca095c84451a79f6a034c7a651a5834606ac0cb51a3803e155c105519f8ea61d2c0a8833a92f3467c4d888f9055225e28cfd19f130a0a9448251a1854e0af451c519f854e0af447943bb874e0eea8cec1cd0731) (ReplayFast.packedGroup 6 0x1f2e40887ca901f204440748039022200a3fcc8110ff11ef640887bc833f21d40cf47c390ea1f0a41ec8751079201e43a885e8f7721d43dd4011900e0042402c80710091f9640387e48f53201c3d4479f900e1e7a3f8c8070fe11e4e43487928f4f21a43d3484990d22122451c8a5114520ee452883a909b22ec42648af9192231a42dc8c910b51ff646487fc90ff234443f479791a21e5a42cc8d110b1212e468884a906f234441b47fb91a21fea3f9c8d10fe5227e44f88ae90cf227c4334857913e215a432c8b510c920be45a882e8f4b22d43d24879918221e23c2c8c10f09210646088408e93235c3a448a791b61d22448c8d30e91220e46c8748910323543a4487f919e1d22320c8a70c81175e44885d68a9321fc2a4487d90fa152243dc87b0a9121e643c85488fa3220c2a447cf910215220cfc7cf033d1f363e6819e8f971f440cf47c78f96067a3cbc7c7033d00463cb80108f271e4c008478f8f1e00423c4c78900211e163c28010864f0e1c193432b870e0caa196c3870659139628f84e4894f148425344a98a4212a2255c521095510fe291843e8887148c22144078756101a205c3ab081510161d5840488a30eb4228452f8a3a14ba295c51d0a5514b628e852ca53b073494e5297844a4a5a939c22324e5497e1c7925ea45f072c917523b8baa48ea911c64f244547be1d391ee8f1b0ea43c648c38a4a230a8e9c38f23a50a3e1c9828e852b0e4c14a44ed8a4a13b2208c3b308210c0e1c88302860f0e44183430987220c22231c3b508c50cfe1c7833e86730e3c19c4337871e0cda235c3b508d511961da8464897b149c25e44bb8a4e12ea25cc52709710c061c88300860b0e4418243d987620f62234c3b508d112d629384b4896f149c25b439f871a0e7a1cec38d073913d629284f489e3149427844ef8a4a13ba279c52509e54a961d892a4a4ef15e493b5269876a49a21bbc1cf06ed47ae29391eaa3fb0e448fe52c591521972961c13f258321bc3dcc8bb0f710a4610182090b2a0a4295fd1ab0412164c1fe52bd851a032403a52bb80624aba3e4c7c9033d4ae60199200a56f03fc91a9200909f21d442747f591761fd295ac239066d4ace0a88190a5631974957d201255b206c45852ab839e0e82954c7b311614a9e2cc85930da5151602b8544a54b018c2cd83d8a54703240638024a54300642a881e2a53f155c00f8206a53b14743bd852ea5370ab41578a6688cf0ed423352998a96078a94bc593243e004c104529583820d14949c14502f14a460e1887702f21f1640887c4a51f4a3c50382b314314a3e15882bd163d14ce28e8532a51b21bc45cc8bb11714a2e18c831706222cda944c319062e24ca942d285251205cc0ba8ef6a5133c4c0b78f04a50f164c2e252859e223bfc0b88f5c808315fc02052838e9a1d5439b528196b62a9c1a28b4e88cf193c233527f876a0ebc24b527ba4f62482931d26315c22b5c1a18abea4fb149c34f83d30975119e07a8466928b251418989b2a4f726cc1a289aaa4f30ecc2f4855ea4c7498c5de8345176149de01e827703c549d62ab801f04110cee1c7833aa4e700e402b80749847173403d8549046a220c3f0c8070fc12d0e611831306162d0a611cb5b061e308a568caa7061e2b42938d26724d500de01b810b24df007403a526d8a4e134a935c057041149a6292852708c5499e2cc85950ecd499611c8338858b075c162526386920d3c6215261876a03bc233525f8de60cea92ec3b508cd496e446879d90d21e7292cc59304090cf61c7833ca4af0e3c379833ca4ab17a4049824e85270e4c1494fa3871a073c1ce4f999f463e6412c8fc49f47098c12a8fa2a113098484452538ace16c2928c0d3249f282450782a714314936147924b8c3e18742af524983aa01ec11b43c184be0f02923c3d907f9491657c8bd701362a02921d243027604dc7c052439f6604d47c343bf8ace0efa920cf231fd604dc83c523f8eaa1d2c36c4f219e42084c7bd523d8eda1c6a1dec031077948ee0ea8085046d0f062b585cd074e075403d8031046e47d41e0481b90d2206a3d9c8690f6548e618c865ca46f0e9c0b891ef0f2248d640e87b5900e1ed2020c04103c546ae2cd91aa86ef0ddc919c77f074148c63b88398a45f14743bc8530a45b0e9c1dec56b0779471e2b491c6a4571bb43be8766a4530ec429383d8a44f021411a47e791821f9a912c2a3057228ea911c0f508d50bf61c482fca4431e1c40a521f8aea078a90dc02d077901761d8805d07b10b5601291ad05aa0c12907c575241b09ac904c03d03c51f8e46887e2a3f71474298817723f321b43e0c8c90f811bb637786ed0abd0e8e1c68781074547de1c683a289cf051c27348c38dea116c2784897901a21ce43a8872833713442db86d0833306640d0819a8f37152490685fc8f23037407f478d8b1a01441e7478791861e6a282c5050aea446236dc4450925151603183fc8a0b15147a5857f220a1e1c2829113075615842bc911b077a205c3c688970b9615f488e86290bea17e43888265222e10ac7d946d78db61d3436b4787805a4822282c505074e1e1a282c5050f0f104c8824505a3ee15442a684110f0e15f48fc88170f1a21943c8900b082e135488b911d22361c44282817108323eca3c8c787222e47e440c8791115e15f488e85610af2)) (q (ReplayFast.packedGroup 6 0xe346eb87390e2630045ae82a114d509fe0ec8c191ae236dc5618dbb06f60b6c174827504d20de46d98dd71ba636bc2b4827f050318dc06e830b058a1f9c45483170cb909fe2b48d3319a20e3c1c1839107260e34565816302d248e45a38b3716522d7419182f505ee0a0413f870b24c948e631b80dd061e0b143f388a924712b2e1c8838d15360c3c5654ac39b6e35c469981a7035e0e4c1c6834102de0e5c0c88a9b15860a8c56f4c1985ce36ec1708db31b6e0bb41c78391071a0e5c9ec93db04da36bc18e830f18314f6e6dd8db71bae1d6c3a98391071a374c39c8713184b0c3c61253d985ce36ec1708db305da375c0ec875b071e1d4c1c68b47063a36bc1368dd30e721c4c5ae53d78ac6482a9eac07b01494f4e18e82c6a7a3206c90053cf811609229e6c17101fd4f2e2c28049079d4f262c29252a78f18fc073844ea78b18dc32e53c387220e4c02b8202a74713149d153c1870e1b9443f53bf8fe6202299cc6e50e3919ee01292a3267119a6334867b24954ef6263852ea6b3072c05d93590a654eee0e493b9827e1ee44378532a76f057437e84f0a69f1dbc9a753b5828a4ece372832aa7631dbc27c8530a75f06fc43588710f2e1eac0b180d4a75b0f0c24c53ab8d22046c17f53a986aa08bc98053a786aa0d345d753a589fe05ea9d1c1150d1212a29d0c62f11461d225b6c4ff16d94bb627f834d25d91d1e43788711172228c35f87470c5d1fe63fc8876a73f46b401282cb06094e76167833aa73713f465253998386051c27d92dda5ba14ba9bfc31126fd47a6372814523d14e5e18881130d160bfa9cad395224a1acc8cd53958d5e1adc8945393898a32429c8c17302ea3e1a5efcab917be13ec5604ab989f213fc55c538fa4aa13d40488157049e156c012538d870e1b94308887ea71717cc38f5389824a12f2960c1c925814e1e37192e6a70b07240a053838d121aea9c0c113022a2e729bfc11326e54df60a68190a6f70c649bcc11526e54dde5a68b8126022a929bac10703214dce3ba81c9098e4b029b8c15106794dbe0a9840d09e54db63bc85f30dc613e438e536b859e497a9a3c11b268d4cae9959200a6d3177c12653678a2e1cf2088c15102214d9606481fb05254d8e01a80b2a6c314742618115256a14ca9afc04703dd4d762f3824ea6b71b8c38e533da67a05e29acc44126af20ec4385355824a12ea9a9c2bb26a30ad4590534f8a5e4b2438d534d8ff2229a973c76f25cd4d2e9518292a6930ed41d984eea68f1a4417e440f881e056c27953458f9620fa9a1d1f726831d343a79332a67f4bac0bd533d8f862002976c1450dca4bb40bd533b807602ca99cc23b0e814cde1c387fb0f2e0cac086933585820c1243dd1bf10f54c0e0f8828f051a1d74981533383e20a4c981c1b3060d0d6e1ad9302a66302843d4881ca65f2074900532d8f261f7a995c5b1265346fc40a532780ce0794992c59f04554c8e964852ea60b21344375303a60a08e41d081a1034a4c0a990c75725dd495e425886b0a651e3e02b8024822308e492b410f8222043c16287ed0f1d4bfe0a292fe829f05340a78024a5ff0d3497f531f8226050298ec153032d4c6e3a687550e794c663d4889ca62f1a6c3b353158c361102989c63710f14c463a78292a61f2034986c8730a654c2e0df930726130d3430c530789fe1dbc298530584721d2c3a7833d035a4bba981d2ef0eae0cf2980c14525ff1b9419652fd8bbe092a971c83d1105067605a819d25c54b0629992c102814b2e3bc92cb245d4bee8df8894a5f30a34149861d049d4b461cc92d102814bde8d68306a5eb031422152f38dfa13d230cc6e5028a0e1c27f876f03861474435886d0ff61f04457832d065605e40bd871d0e36477403d85cd0c6e03742fc889323921f9c43c8235058a1a3c30c887ea5e31f9c43c82c50d1e183c43f42d78dee055416b833ea5df08e43a052ed8e3a4bae3e288cca5d3015c10352e7a59614c2972c11502814b7e0e192dea5c70cb41168740a5c3181433d8736a5bf48bc96ed1f902f54b6e44b8530a5b3006c12752d7828a05ea96ad2ad07714b4e9568660a5a31eec40652cf90824b12966c6e309c94b2e38e92c9915e21b2963c81b0f9d1f863f087d0a56b1e5c435529b839e47da029c05300aa06e2944c56f0b8949960cf8882a49b00d40599237803601d2918c56d2561489e2b79286a44b1b8c273521b8ede13fc29752198526187c2e252158d9e02cc063828ca3f700cc95851e9865a47864018876a3bb1c6c2b4871c9847075461142d587220b528edc51d23d147561d39214a3870e4c926519d838647ea5a1c4c523c1251618891da91b715a442348d98ad2486246bc38f25690aae155929a877f00b41df48d5a5122512469c39324c923469458b42919f0aec91248c9870a48c2463c3a72435230601992369177175491344e78a3e139a45ac1a723b922961d491c290eb00cc3c8419b8d2a066a434c2e723a908de0ea8236846b075411a45318a3a14c21e4c3a907910f3e1d483ce85ff0e2417f41ef83a607ba0f5c1d303d507b60e981ec88130eac2044329870e0ca2142c38b05090b1e0eb82c690bf0e148ce4399870a0e62408c0330775113e1d6844e87970ea41e543cd87520f321e8c3a907a1112e1d6844a88a70eb4229444d875a1132220c5230881) (ReplayFast.packedGroup 6 0x2841c68629054a07645dd4cff99fe226a6f6c5af25f617e26eecac31bda3bb42128ddc9bdb0e3c5618e9d1bda10947374ded884a069c9fa8e9d1a062ffc6a280d304ae223467fc7a727c533de0ec8a30871f2b0c1c78393034e0e4410285530406006c1288cff1bba109c678c38f0726069c1c882050aa6080c00d82511d3a37b467893c319ee38646774cff99fe37e40d38cf107260e441c782050aa6080c00d825127863a7467b8e19084a340a70cc393071a087c92884251a8933de3a983910ec20e3413c82e90da6234469e8cf701a638626fcc1a719e24f649e1827704e637e42138d029bf338b42138df89c5b0e3c2138e751c7a087c314831d169938661c9838d043e493a67fce9d1cde33fc2138d6099ff3a740d393c31a3e33c412983930722080c02180d327c61e8c3c38e2d00dd2b0e0d393f5076e3a740d38da31586347c9f092011026207440a91c90f5246fc8de85af0c5234947768417085a33bc6878cdf0baa021412b8acb81420aa411a4ac3a442087c91081a7076e3a746d188c7102e484440a91bf103a1ea46db8acb19fe2b0c6f04cff834e36dc9ee8eed27e63a0474b82530b96482a561ce9d034e36dc1c8839319fe16bc2c082051c3207645614cff834e36dc3148e97082e10b47408d4b010a034c12b80a0959748840d383b71d3a368c4638815237e20743cf80490b0a4f2403785af05520af45658cfea443069c1db8e9d1b46231c40b9211103a1e7c40991c91b6e3a449fc8ded00920754716806f01a6358421684191dce3ab42e68259117647d615485f89c5b3a7410d8e2ca37b087467b4cffa37a069c6db8cfea37b069c1db8e9d1b4610b47168db727f93a760d383910726089492c4e418e2247621abc71706ad36366ee93dd1cb9360e0169201244201ba3e7c8270f9d1f862ea87e1247535e61108815237e0c449294d75a3ea48025ffcdb71cae1614709820d1b4616c435893f695871d4c3b081351b1a0bb43698e9d0d620b9c56182551c812ea61c787530ec20e34024806f026a2ffc36982e305da35e46ba82e91752360a5ffc391071a2ffc5618d2986220c5c5cb4bff87260e34158829b15962ffa67fce191a7a01249f24cf187220e4c10180132531009e9f993f519de0e3c1c68cf7004e0b8c67882e919fe2ea61cb8ba8804f4fd41c883931a524f9c013801303b6080a013c02727c24a64672c20d2655009e9f993f519de4f84013803319ca4a641069253110a1f9c17082e719e246f467f529987220e4c94c8204a7fb38d49028e18a7f7004c0f153f99b6e3a449fa8d1f009200b41c9838d27ba3ab47768ee70b96480440e88170f3e48449f9825304d617e46b088cf27c94fce1c78391072636be1258daf04913bb613683229b474fcc737856d1dda4fd47168d1f05da04d46d153f3a7ea159c2b293f2a7ef4fd49f9cd031cf6384c17693f2a7eb088c9e153f3826a361a9f8c17301fd4fbe8df85aca7db04549c193eba3be04fa9f4c89f0cb913a62748462a7cf34a43588cf6a7cb034c03753d9871e0e441c98203040a00749ec53e380f602829f0cdb707220e4c2c085850416015c68453df9036231a9eec38f072617a40498250a7b7213c441530d8b9a21e23fbd30d0fed4f662aa82d8a5fb131c6564dbb8aca36ea6ebc3cf089e374e8e288249b9b130c65e4a7d898a131c53e4a819502130c5444dbf8a4603140cf4dbb8c6e30626dbc391072636ce2cd8063041536be2a9801b041535c62c283c89a6702142ea840a99d701f40524cd18c522d6260cc6af0cb92fb63fb87bb027d2b2e1c88393071a0c445f643838c8e1a0213fc0f50c9e0b620d7cc77062230820d3c38f071a09fc0d3803d159636bc60c921f045206bc1c18d7105c20b9c6d98dbb17530c7412a8ba8835f36dc1cb8dbb05b60b9c1748db31ae206bc6eb4c199b6e306466882e9072e36ea668cc191b9a36dc3a987611bae1b4c358827f0726334414c82b1148d33465c882a51465306613f8393071a30645c48a2505522eea60ccdcd04fe069c5658daf1b6e1d4c3b08393071a09546dd82e91bae1b4c3588a6905362ffa1c1c3831b6d2b2e1c78393279d069e6db827f071e1d4c3b08393071a34cc0d382e91bae30646688acb1b9a1b4c3588c4317fe08bc6d7832304ca374a565c1a705ce35c46db827f1596487c01c83829597069c1738d71159636da668cc191a66069c1738d7105d2375c16d8db31b6e09fc14085691ba60c8c12b8dae9833069c60c8cd105ce35c41748dd705b636cc6db81af835e0a02668cdb704fe0e441c68bbd06222e5a60cc1a705ce35c416d8db305d2375c6db827f0ea61d841c686d3035e0a0491c8b13159708a41c1c13519d506be1748dd70ada15a46df84251ba5069e6998db704fe0e3c0d381af07220e346dd838315960bb46b8819102de2ab45578ab1061a0d1c931867315812b2e13f8d331b760e0c6db81a7035e0e345658d71032205bc1cb8ab09597375c13f8d33070636dc3a98761007e2b2c6e686d30d622b0a565c27f1a660e0c6db838d243e08a4675839701a628921c1c26704b60e0a561c391071a1d6e5de830b17490e0e6e98daf06470e3c1c992fc84ff36dc13f82731b7607840ec920d1b5e49dc1c78393071a0e5c19182e31b660c745f98b470542295a191cdbb072e374c3ad87530726))) (q (q (ReplayFast.packedGroup 6 0x44c42e88610fea200c3e5939700964c0216ecef10ada480440c889f103a1ed440987e7074e3374293852505ba3b041da92231c12075c31b940f1dba4bf4a098da710ea037432e81bd02ce0b14a0a84ff0cbd5056293851b0a4a32b4642811b274602fc42687c6a82711cc91052fd8ea2149c3af85251d9e1b4497e8dcd9b9a32ba97ec5270a4a4bf2a07cef10a4e14941da92231c1218dc40c889f103a1ed42b6940f0e02504c2368ecf0cba4bf626292fca827149c29283b52446382491085191b4e058443a540f9de2149c29283b52446382431b865e85bb3bc42b692011026210431a844b08a2037c6d382dd1dba38c477887510ebe1b4ca0784c31d9e5046242926ca81f149464c8cbd090a1acc767540d822a0724261876f258614ba16ec2dd1de12d0e18c8b4285bb15b49008813108218d422880df1b4e35447048819113e197c38a82dd1ca1502e415922c908b172c42291c5105e20642058003245948a62a6824e80b3016491454098ad60ee2a03c0470f09501644d881b2459500e3888c9ea80311ec92451ffa3fe20629ffc097035206c429280f902e2064c26b8ae8a7fb0ad453953f988fa48825ffc25f17fd2bc62928af1193e13ec6524c0d854e30329fbc56b23a94fd690991c6a7e714949f3c0930bd2104212dc25b05ce3942251c8190775128625184a1087210dc93253e5803602ca9f0c6b31c61030e2118e72817f02fc0618784a7bb22e435f4e9587be3a529ecc5270a4a4742954d2a90cbd2bee1828307059a07e42af4af795f602942f98af699634dd4293852519614f4e2098e72a7130bb439b4cb1996213ec57d53758a4e149427c84ff15e5493e2168eeaa37b09f40f64eeda37a0bb48de8eed1ab635946b786af249d4a6629385250c6218d46ab925181de11aa927c56705c234fc69d821d0c6e3b9c32e888b913e222a8decd651dda34c40198567240220548df924f237a3b9a927cd5b0d6e34fa910c5270a4a4882776cd651dda350c3ac81b50ea206a40d8875f249e00cc69882ed05c234fc1d08d6f0da60cec18286b124da23449ba81d924c5493e6b291bd1dda350c2b38d3f2402207440a87b5237e3b9c35386b11ade0bb41718d311a76037407f817324da120c6af52498c8e49a2910c0ef08c948163da80fea3a30ed49114eed9dda46f610e8d3e9ddb3bb42b39201102a46fc77391bd1a7d34f62d78d3d00dd46f635882e91add46be40a91bf103a1e7c2c280490b5e0ad40374eed80660b9c6984ee78ace149c9e48d4f254a46bc69a471f8ede1c7a769caf11d5b13e45744e9d8dfa057419e4e978ada22a445887e7103647449004e918b963a062b58d028c7b18f437282c69cf70d9492f4e75877239be99485ae9cd3159c35b82170b61397610f920294fb29f45404c198aca306272bc31b049d38d602881ec909314fc22847ef9aa221243f74e2d889e00341e74e1382de47b26fcc6f109d937b635785aa9bc301f40504db780fa36da6dfc58500920f326dbc5cb0811368e2e6825f249136362c3935e9b0f16142d84d6790661e226b0c6a3271108fe11f8159066d313e62786ba9aa3039c31f84509a9736fc4414d45801e0b1a69ec2a903d934de2e685fc989f203c45f4ad9989e314c27d8ad89a4b18fc9e9407f858e1fc43e8404b83a601fc02580109a3f1534687c5590d0133c6678889b0bf934262e685f89a07480467bd2130bf133c640d91ee99df1ac432e4cdf8c6219725ffc5cd11b12ea603e84d708152b0e01082d88ea746fc901438f89fa47620d3c0d30141009e74e81a7071e009c3a98d6127ea00a468f4753834e4fd41c780270ea6069c6db8ac30052352c2c28d3d044237e444492111d0217342e58d369587069c1c780271752337c6db8d09076e1d4c8de86291c5a22249088e810b9a172c6878cf0804f1d4c1c78e9d034e2b0c5ff802d0ad6347c9f0802704a609ac67791bd0c5217346f64027804e069a5ffcd510832069c6db8cf717fe109c72b4cf7884e39725ffc7530b961614561838f084e10ac6818e690056361c2b1821f0c5216bc44492110bea1c441768e7a95874fd40d34753871e069c9fa8753158610945d4cba9005a00a46a24ba99a0600c466f4ac39ace00a46924753884e069c9fa8e9d1b461d4c0168d1f1a4a09dc0134753885a39d21c7ce9d034e36dc561838f041a1d4c67b93f5084e340c72b8e6f17fe39d4709888d04ee3bb43ce8ba899ef1d4c1c78ac31aa233dc2e685cb084e363267bc1a71d3a158c3148cf71bc217e444a91bf084e2ffa6f0c393071a377614d82b117f933de1c9838d14ce291414c8cf69aa33a742138e6e8ea70e3c1068ac31d3a069c6db8ddd27ea1d4c7378e911a3e3b9c6b0804901a609942098ead00fa02843d1878700dd1d4e0d393f5041a1d4c6f085cd0b9634dc3148d0e9a6f34dc9ee8d509a1f069c9fa826519ee034c68184131a1d1d4e0d38db71cea3a5c6928d670b0a0124069806f0f32207c1e7849d1c6a3a743a9876107d21b6476986b7150137866f08e818ac6069c31485f904a6096413293f31a6d38f631482650bf138b62c28df98ac6480a6f0c1a727ea08346db889b112a1e9c8df8e2d1bf2158c31482651c32069c6db8d091bc2034c9ee80a100fa3a02716c563240a352a70cc5850b5d37e644d87a71126472403d825f046a) (ReplayFast.packedGroup 6 0x161c2c28a8500624ac2542c5271bb24a9475046618062159c1d385270a4a198475c8ed924a648042d58813239e33746b283b52446383c0eb887919060aec5424c838a4e100464484c31905359629284931d8a135c64e4cdf8a4e14949284cdd8a4e149429f86311752494476246618062159c29292011032227c4e58493193a328c27c86609397159c293852501de337c23547d18822020429385251dc615943e889cb078639b466e8ebd076a488ca098e071d9218dc691c6af2561337620887d10786111424983f708221f4404083c3088a124c68e821f07be02042088ee30aca39b468e8e8f00922b460698d8293972bf40008005006200a47368d1d27f212241ee8ebd1d923a3c31a849f1bad1f463e88031005239b4423c3ed1a391f4677192211d7a18d40408afd0aca3aac03e83ab012e1d44293875f0a4a2b4421a8ee10b960fa43688ec90d5e325464e89cb0892127c3e8884700212b4656884251cd92b4669192211d7a18d457e85651d5601f41d592011026210443c8ad11aa23372568d2211d7a0eac2938ad1080231f2691c1d719bb0b847034afd8a4e161c2c28af39b964a94747484794e63a3a208c41101020bb44234ad188921e145398e8f093e012476483f71a3929ce29392a51b960f8c0238d1c90c300c405287a9265d21762ef860a8baf110441e85d6908f492404b81a9036214946d08d950326365c26b84a315d236546d092491b2e135c2928547813629ca251c4d70a4a2f2426b84a31b56158c2e58ba9239e224c90544a3894605d413a8d84894714945744411812e02040d481b105da36846ca81930822128c4208679036a1d7c17482e31b0a35ec6bf830502ea0b746cb84711b361adc56881d9157d128e33c807d0a4a1e841748d851afe05d405280311b1611ec2438d971b36135c35b8afe88230bb417482611b090b7626b8d5084e346fc2d541338e6209c4305408181022174208813325fa39cc2a38d650062348c0408527035206c429280f905ba3b740c98af315fa130c76784711d82128c42392008947348c04081330a4e10442928547035203e40d882dd03262bcc57e84c31d9e11c476080df25fa39cc6b280310a72128c22842dd9a46020424182dc908f20743da88468823020442e85471aca02040b782e91ca104ce691808102663b7424784831b4e0b7616e8ece84b70eec902881c82674bf473985471aca00c46918133077620743da80810a4e149426b8ec1076a488c23f8e091b4e03749e64133a5fa39cc2a38d650062348c04085270a4a3ac49f98def00f604cc760847f0c8e11dc6d3846b1dba05c401083bb082220742ee87a91dd6097c05241338a8e359475893f31bde01ec0ea92fd1ce600c41d38d230102337428d825b1dba123c2418da71d9e04cc09680df083a3bac9168813103a1e143d4807b0062097c1e080a50142052c37584e7016e479212dc5471aca4bf47398031077620743da87a9108e369c2a38d6527e637bc03d92fd1ce600c4040825b014a05d41758e50908f151c6b292fd1ce600c40b891ec8a8f348c04088471d9e120c76e84711d82106475884d708323ac44238ecf1d2a348c04088471d9e11c476092fd1ce6122c6d3803309063b741dd88131082037c2288547074e20744309393078e004431d85390a7e337428d8083249e46c640b92111032219c8d885030a0206f438784a0a36307248d884a0a727348c04088471d9e11c476092fd1ce6122c6d380330776204c42080df08a214fc8e7840527252186430939388323ac2980c6b911722202430d2fd1ce6020469188471d9e122c6d3803309063b742388ec101be135c22684a3a38a128a423c861108d4bf61e18d229c6338c42938ef1992a130c6514e318a4e374626393929a4702040da875103521d7c7188ef11c120c1417682e91b4e39441d081351a4637441878313183d37461cb8c1f16aa0bcc1118dd09de30b8c040486185da020242ec2ed1b4d030e2638c828103020473980c307e23b3c97e885d08263ac242ec85d08463b7242ec4d71d824fe4423cda705bb04e471840c381863ac404093d28187348c0408e7301863b741f48ecf25fa04dc26b8da727f23b02061c0c301033bc404080331b4e0b7476794131d8218d40188d65000a15b43a8875f0da6504476e83b910262064420889f08a2135c7588421108e3baa16ec0810066369c778856d0772206444f8e310d66197431b82e11c110206778856d2402206444f885d0c6a1974778885d0c6a15b490088131082218406f844f01f2111416e83b70d4e1314767926d01021262403c1c90eea14bc21dd28d0d7d020627b86350ada4804409884101be113c2628ecf0d12045440c889f103a1ed48e78cdd0a3647b432f81bd0dc61dac04086bf026a0fdc6914081828e22f445b8807033e21fc27380810876173c20448619de2217431a82dd0ada480440c889f103a1ea46d393010d4e197c4308edd28224f8476753019de2217431a923090c3149426b84fd0e223ac477593f3084217742088def1aca01dc12d80a490bb0b74778856d2402206444f88130fce207466e85270a36149476083b52446382431b804b1b4e4884a0984791d9e197476e8ef10c6e131426385270cbe13f40838af4809718dc3da856d074e21d406e865f0cba06f40a3863d058e0b1427e84e5069a)) (q (ReplayFast.packedGroup 6 0x324a072c09f01c6045c04080e50a86194c2a38ec30c6a198476b86a90f7b108c73c46a98d5e159495846618ea21d7c36994108b9f0b9c72945478852027a2a1c09f01c6039421482708a530b9c72a427185da3bd2072c0e3013e02040728271091a123c75c8e7f0c5209947484271822e09c42a186290a51150e1768ec48a53172c03e83ab0ac6149c2928265241614a4449889b239e1e9c20580a502c214643809201138a324c223879b084630da2a0c5870b0a0bb4542427185da3ae2072c0810ac6027c071811704e209942a08ea301ca0eb431a8629084639845e69201138a204c40b8879242217342fd8de50e2609a472345418102158c08b85290846172c1d580810ac648047318c370c6a18a49058893138a21e2294c5cb00fa136e292881d102e1ea426d42718102027c071848d090a09c4132852884e3158c29d85410b9639847538629077a1abc13888148a53027c071848d0102158c08b85291d4639841d6862919ee0ef2294c75f0ca61d4404f80e3090a1b442468081022e0eac29485631cc630dc73386350d5e482c314889313d221e2294c6291d21136e90880a50bfa129e0b084a38e021462208c587008e08640f644019d364a946ea416d8d1621fa08cc5df049d045e23c922081c7027c6ca84231b1600c404085672402205c90884291b56172c71e40e183ae21e431f86371b2e11dc6d640d185b60ba46bd8dad03ae4c4a04fc0970102149c0d481b10a36104404f8da11b2a33340c98dad075601f42b280e11b1600c49008813103a20548d991cf0f5246fc26c84bf09ba100420585430b9e174c0718d91254a0f946b98ce9008e034410c878524a607bc08b86a90d621ab43de813e81c736b46d08d8b0aca00c49008813239e01f404b81a90362064c25f84010816174c2e785430a7e101c26e881f075610e408c80e3079e01241fb8ce881c71594018920110260f1c07187848233368404b81a90362064c292844509322ba42a384a281c704642b2803124022064433889f199a149c28d85251b2e0ed49118d7b01c605b4344865c82db12a4428884d0f9622040b685290a05100626e85650062480440c889f1026207c1d58ccd0a4e146c29284d709b6365c1da92231af6075c31b93c50d521ab443c85cf0802220c4278661094e12a402783cc8cc3149c64084fb15c5137629385870b0a35cc9528d9089b336b46d080810ea21d7c2928d9b0da2126c35783bf877e3272070cdad01021d443af83e91b361b4435780e107860efe65184fb15dd038629283be813f10443e8809f01c20fa43a8875f0da20f0c3ac87510a4a327465184f91956109439b43bf87863272070c7d10822027c07093f907d20f0c2938525077e337476c43bf81021d643a885250d5e3aec26b84250e6e500c76b43099bde359476c40e181023ae418480e10d62387a184c7510ebe0fa436840e181c20fa475340e1a7f23a8c29383db1d0a127c1e18c94813f1f4420880810612504c33083a70ace00c404f80e11d463ae431a92011026039443c81d705c23802072c5270b0e16146e292a51d0903860408567074e504c293851b00fa344c66b8ec501c20efc0728813103a205440f91b3239e1ea48df840b0812034426d821f09b23a1c9528dc70b0e011c6c681ed0b6216bc345861302261ab426e44d98b0a012421b84d9079d344e0188ba9105720ac90040e1a826335204fc7d108220c24330808128260384751807d013e33561fb8d148baf1edc0a0409fa826034c04f44d98b621aa435693db2745027e0188567240220743d4809f02ea0b9c72440e58ace01140658d8304423882070c53f0fa210441848661006202042b3851b2402204c40e881f10821ea46e68cd51d723a5468984d908a2003c00680e101ca175c30a80d11ce6032c6c182211c3d39ce9a2844081a300c40b680d1013d175e6df8eb089b333540188567240220548df88132366207c29d85270a361ba426c85d71b7e3a149528dc5008e08646c681ed0b62360c2d7868b0c26044c35680cb01a249922ebc6e90062159c90088131082207c40e8543074e3b042248e73017e01ec2eb4ec19c5a3ac61ef8e849ce7149c2248e7300223a1402392a51b89175e04b85d69d2b0fdc18445d78c2a10d42f685d68f7b1ef44534e2d8a7e14ec7164e7388920f1c3c24dcd8fa210441848661006202042b392011026210416e8dcd1ca30b847074dcd88221f4418486610a7e00c404085672402204c42092b101021ac416e8c8385c237da330c0811cc239fc33086b11c2d30de29385870b0a37049528e5a8cc339fca098e630102159433082e11bf9198631a92cf05b90c263e8841101021d443af86d10cc2398473f8e670d5e37346e08c831b8206d4293875f0a4a32744ef8493244637f41848c3705e6385a641c58703a61abc2b283ab09ae398c66f8c830c6238226e6ce7f1cce1abc2b283ab0a4e14949528e5b0b0a373426b8e63076a488c66f8dfd190618c40eb8e0990f24b126e6c5270a4a373226ec4dd09b649926d3d2a507f919863af84110ea21b443e880811b4e19846f7c6b10d5e389a330c0310ace480440a91bf191219826ebc5271b924a947454da78102369c2c385851509369e0408ed90062159c9008815237e1d7c3a886d10cc2359635b8e3a99bb3b1426b8c990982323a644c5670a7a) (q (ReplayFast.packedGroup 6 0x27c2c3858509b2137409c8dd68d53173c91186619bfe4a946da45cf8a4e371c9528e868a83167c04f44dd8b3e027c2c3858509b219842c3858509b214d429e854109ba1aa42e78a850d620fc49588c368b9f0b8c2e746a980660fc461b45cf8b0e161426c854109ba173c6e181b50ebe0c142c086a9044649aa354c5870b0a13642a084dd0cc304d42a345cf8b0e149c95283e5026a33b22a3c5271a1a4a9467645418b3e14a607c809e89b3149c70e92a51b7112368d9879888eb022c126442f8f3e20a20c5c47f2441039632e888b0b59027e072842b013d039604f80071a6202040728d6b0ac6045c6ab83ad036a1d443af8d3f03160c1c69a81d30b0e085c17686d31ade1ac494c842f091a3524773888510f203442e58d3927e63552217cc2d05e60b8469d4271903e1e320c5c527254a353c69f80e51ad602043a881a90ebe47dc10e86290316088c17686d31ade1ac45bf418b8c5216142b181171aae0eb467180491cba221440f83cf093e062c6ad80d1090a34e46328a7727e60e5c1588d551a86172c134896710f1062e08b8d570a4a18d46b78447091e326a072ceed085e3522068c1d50ac64c3204fc7590ea209c4068938901a209c404f82ed01ca3bd477187170a51039607287110e2a173a072cee10e260b9c727409f81a209c400380810eb21d440d481b10316039404f8d5f1dc209cc13586290742393c6f5833d18f2315c1cb831d190503963b181b70ea206a42928cc10c5235ac139826b07421d046068c6e813f094c2938525013e18a46b580e504e609ac20c8e531be23ad420081d507560ed491193f919be382c73c8631063a159c3f0409f813e041c654418b8ea202043af82ed0da606a43a891f7031618a477a8e390d622fac1598c7a831711d40d4875123ee1d8c0db852517d233046658c79013e0c2414c8ca92826122460b818b27e61d0223acee11dc638a431486b11995027e04f8b0883171d440d484350802062c31483a117d22a3c1588c7888033ad426b8ec281a336841388dab01a236b438887590ea21cdc2008dab01021d440d4862917d22a3c15891f718f1034604082711b56158c6d084dd0eb21d440d481b10a4a100417182e91af60cec0ca8d850e7a35fc1d081d70e2e034456c8d97063a0eb431f8d7727e636542e582630f3510066d082711b56001c69880810ec61d640db8751035209cc1358d850e7a1d041d087170c5231e460b82a5151d09c6003842d1dda10946a440e190f616b2068d24908e219e46cd86b724c50026073863f00fd001e0038417000e4fcc04082710ac6002426e8d7703aa17340708d9b01a2100423684830902365c6d68d8b075a1ef2068c009000e4fcc6bb82711b4203446d687d10826362a070c00904e2001c04b80810eb21d440d481b10ebe12fc2a08dad0da21abc0708da103261cdc38884d9078632aa070cdad0d5e12fc9f98d770b9a075426e85630766100407084751b2e0eb431a8e0881c3149c2928d8b092e0e9c1de9223102603846bd4401a7e635dc2b1841b1b1600c42004541800e105406844db88ee4922068c00904e2001c9f98d770b9a020426e85630766149c29284db1b2e488c9248d7b08f6362c1d383bd0782204c18e80d089b700246d083ad04e2002400393f31aee173412f808109ba158c2098d8b00620ef48ea88130e2e03460688d84801309c400384150011100690085cd04be01ec01884da81c74ca49294009882602049f985470012377c0188deb0ac6480440c889f01c610041768df288031c4432c40e38c62337c6f382ed0c6a1002004c41301024fcc004863119be1aa433040098012151c20980810ac61d643a8875f05da1cdc36880e319121c3a071c5cd04be07542b18c371cda39fc38889ef0f35002612f81d5082602042b193f328261aa42a0884f1cc60eb407188930011213e040841328261aa42a085630e1e0bb4762863f1ca115062a080808e1f0e9c2e681d50e1d1aa62e681d50ac61aa41d387d115fa3af43dec6350e1f4b1c1de46a98b9a097c0ea85631cc630dc3878e6c8a8f104c040856327e61aa4a0982ed0a8e377c7318c371cda39fc0ea825f0b9a1c3e1d687110c6a1e6a2a3d3f307fe151c6f986b11bb5151e42787bd0b9a097c03d80310ac6146c29291d50a8e480438787070d0a204c40e881723921ea49088da3046a4f549f185f9070e13f427f80b90c4232149719314909f097c01894130fa23af431a85468d534fcc04086a90d5e37a47338ec90fa30e9c5ff921307791ef61768ee28d5302049f9866185da10022a3c5cd03aa158c1d392011026205c43c92110b4217e2200c5631cfe37cc018920104be173440b9211241509c60408dab080215941384401800e4fcc6d58097080200c42a344018102001c6d593f3012e100490085479cf2106c7708df10eb21d440d481b10a4a0bb477a873705ce0b8419e8e53032e382c18e85438e2a2b62200cdab08023b0c40c889f05da3bd471c863519dd10069fc92212826337c73c847f1dae18c42b380311a463bd2072c5270b0e161420040e38b9a21e431f86351bfa0b9473f409f89f6331a004ce791bbe17349054007813e038c0728429010200c408b87bd000e108c73140078846158c01880090006001c2938e61186e172c31482652416224c8e78879081618d42238e7f091e) (ReplayFast.packedGroup 6 0x4e8a068c0d10a82500433086a91ab63aec211859f0786001c76493ff08263a9a354c54128021aa435a84231d791ad635486610a82167c35a80f9000e108c6af46b580b2150424f84230b3e027c2a086610d52149c0d481b11abe064c387816f05d2393a354c0590cc215042cf86b5093e13dc29381a903621d4c387819301f2124400386a909ae104c6aa47538786127c29386a909f63242387c3c315cd1ad633085412802167c6ab800707da04dc68a46a98a4e149424f8c8e8cc3109c2a0463b893e4f1a2e7c64708d515062a0804fa4e6013a2a0c0d100b20f1435443dd87ee341a068c3e90b3e027c07c80d107ba013c731887b1a0e04d470b43cf9da62baa068c2e90b9e0f3c068856707ba013c3b181b503621d7c2cf809f0afa03e401980df026a480440e87b5109e34042a08ce28b9f034469f83cf0ace167c003802f01be480440e87b505d238442a0c16f01fd0f3e06883dd079e355a20ec84b116d0f3e2cf8007005e159c900881d0f6a00bc17482e31c92380c0b7879081a303442a0803307ba33542b39201102a46fc26e8e5d085a3b0a068c0d10ace167c04f857d0066037c9008813103a1f9c3da82e305d203fc1e79277241a382c7298d251be10f3e027859f013e00cc2b3920105d220548df84dd0a4e083411185b10d4e134c24187e1085a05cc72941678eea4e62068c0d1043a08340278765036e06d43af821f19f615f402b82e3241a1ef2068c56709ba167c04f803324021d4c40a404f8b3e027c0b38dd901a21ad46e0859f0b9e159c900881d0f6a0f3c0278dc90a4a03fc0b0863b24da1c3c6e5416781a21ad46e0859f0b9e159c9008819113e059c6e3804f1b9218d4330865c81a303446ea863b0852372a068c1671b8e016435a8dc10b3e173c2b392011026013c6e4863b1b96120c6ec863501a2371440e87b5075213742e5887903ae36d42158d351c260b6c6de40d180b20ea426e93f3083a36c40688dd48c77016435a8dc10b3e173c2b39201103a1ed44098841239e059c6e383cf199e146c44589ef1b8a135c22684510a7e18ec2058405010610b48d88dd491170f3c9e68d349093135c4248ba88d6b013c1f48dc882cf013c6e4816707d237020b3c527009e372402c83a90b3e159c2e78167249249a46ec863125621a9c2694167a402206444f881d0f6a204c3f385270a4a0ed49118db503ae11141e78ccf0a3611b42388dcb1bb218dc0b343cf8a4e149406f80dd1b8e47446da404f8a4a013c29383b5244636d4538805915c637042b3859f0b9e480440c889f097e2a1435a809f1b763764323846b003a13746e283c507fa136c1e780170ace13146728074879f372c9008817242220743d487b51026473c40f83cf001600344458d350f16008400b8527016610b41298dd523b2172c9ba840b09fa2bd2445c527035206c404b81710326029457a8cb104a6131c33892448d6b11fc6ec888b1395173e019809e809f2b8c6e0856700b213746e3849f009e210c8e2882110320f3c0b4c0012401013e02c8dc7093e29c45718dc10ace167c25f8a851b8a333c26e85270a36173c69a8007005e01f490080f901be204c40e8815092a113c226881f0f5246fc31c86e709c20f3c1e4804f009a10dc28885130852375457b8169033e220c35a86270b55173e02c8ae3093e37042b38a851b8a13741dc8813103e473c1e78e2d0016102c26b85ce94e32b8c6e08567150a371402c85270a4a29c469a842b1b960ee440c889f15d2371c24f84d7191d2ba6293852515d129c65718dc10ace01642cf8a851b8a333c26e85270a361494003802f2402204c40c881f1082227c5388dc715d30ed491192491b6a36ec6ec4a7181be127c6488c8f18fa0f3c22784e109be10e421b804f0c7229c464981cb0ef24992571cae3084e34d2571c59f000e0fb409b8cec950b10542cf84191a6a001c6e589efa7e636c42098dc10ace00cc9008419103a34d43d4817104ae4f524f4c6710da1222e6ec86af1b9121ee2be84450ec606d40d8875f109f00e402b822305c6078c18280f724ea19ec1014829860a0e8446847e19c521f4609a8d1c82d71d44293875f0da6134a0b3c8752562197c162816702d6012c27f941480b301642a3859f013e04d426c46a98b3e0ff2330c6a724d9173e2158dca87bb11c4924405987c6370c02b83dd00b2152c0da875103521d7c111803905c60ba40f184d907420c147228765036e08741cb829104da334474d43dd80b2155c293859f150a15942e792a507ca0f746eb8dc10d5e2a1433091fb013d198629385250c6a18dc35445cf9b86015c02c854b044600e40f184d90b3e027c07c8dc3150a15943a8875f0d621b4c3e882ef27b2173c1d686350cba22a445692110cc11f463b281b7036a1d7c16d82690f7b0c1414846618d62167c04f80f909ba06a40d88e450f7a378c33080d1032249dc74d47bd84a64fcc1368e851d36172c8e346619c8a06a43a883a10eb206c419e821d250101662cf80591b86015c3de866127b2173c26c809f044600e493592e904f60b8c54286b10c6a0b2c16687d10aca197472d88a9075e15fc02091c9004a157c12980770476171c11a8de28fa318d42b391fa8f7b01646e18057036a1d7c1608305044608223cdc7e703ae21e416385c71cad198629386608e1f19cc28c44dd8b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c5f38319224e38bc883900f217205b442f8be082db00cc5e680dd0c6e1ddc1c285610eae1d3c3068809240233344098be90fce1c0c0b682c48c57384c31681591ca21d3c8fb81a3037615d42be875d0da615fc1a081dd05ce0b6c1ac83711c5a0c144468e2b0bde15342b0860d224e441c80790b90c5619541d3803323de075c06e8d57049e204c82880770fce21e43c281e9058938ae1888319161d18ae71591271c5e441c80790b90c5641f2728c1dd1b993916045828c9c7b06940c486cf051938b69a98a329c2718b431481dd0aea15f43ae874f0da62f9c58f821d043e2f8426393730a0a04545e68e0b89962f526e0c4c71c1118b62ba857d02b21d3c3ae862d0da644947058be706323702705c5750afa1d743a786d3233615840ee874f0eba37348fb81a3224a0b9c16d904321d60c1491c878f961e0c44590462d8c5a382c0ee8b1f24e61e3a705cdc1043a087c7a84897a53a225c42f4e098ef64c3c42f4de9a4b601ba316c1590aea15f42bf8de903ba18b2700c0491b0537fe7a880d31f7137ce35891949be32ef46f7c2bd146518b63ae874f0da61c34316860d16423734503939523ee2c740dd853310da2c54457935907fe10d427b834106b20dc45889339164537a62ba857d0eba1d3c369870d0c5a077404b8dcd06b20dc41b791f716222c8c5498b1d03764bb26f3ca331bcb0aa45c84de397260aa451a4d3d804202ca427c84f05520a9c512484f97120af450f470d857616a45194705843e3c820acc1590e0a1c3412c826304ca1d3c1cf854d0eae1d742be85750e721b4c87e8fc3210e222c045824d051241641078de31bca077469e830d16820b244274de583ba2d626f1c39f05660ad42f98a6a8e1b05643868704887710ec2994d97824a07c4183470d8e9e0e7c3ab875d0afa15d439c86d30e1a2eec5f48be71b2e0e5c38991269b2f15d487e83151b811c366f1874f0afa15d46cb839f0e26449c1cb81dd0e19365e1cf8d971bc707744464d978afa15d42bf8de303ba365a6f1d1590e22454c2158fc3082a44fc89980311bc21ea46edc81d0779376615d89f49baf1a2c35f40a790de1a2c9ee40a3814e000c0514dd585620ab45ac4dcd9b2e289415c8a069b2f0aec15e8b129af74a342994d39a5b20a32446cb23057628d2315c0dd0c6e17340ea862b074e1c4438191ef102620743f392f110f21ed433082c710d61efc3478875064214c4441811302f6067c0668a2e8e1b365c5dd470582b222342be857503ba44941cb874f073e1d5c39c870504aa42b46b29069041e34e46bd4705a24a0e5c3ae874f0da6466c7728ee90c1a2eec5df8bbd0e1a1c1435593a0914318bc35f88b9114135de6bb8bba9b8f21c4451862e9b2f2c4c15d8a24911b15d48ab41598afa05646cb857f03ba167c3ae874f0da618a41cf888d043a37165ac831716fd223612c826304ca18a42a6856121e23eb4839808b1aca0934826827b042622326e1c2a5171d365e314874f073e2eec3148d971b83077458f4d978c5235de15b8a3082b315f40ac81dd1aee09543ab874f0e720e7c6e08d97043a1e3c6b2907e9b831d3c1cf8dbd85660ad41578a0e9aef167c3ae874f0da60e7c8ad90ff0d6208740ee8d3d96fe0acc5ad415983ba056269dc2bd146905662cf875d0e9e15f436987570e720e7c6de8d3b02b235dc3c7c213043a414a0acc57d0b3e1d743a786d31b7a1d5c39c85511aca0cf40ac81551a7a087410f8f5100721e3a69dcd3b1b8216a415c8bbc9b832c4c5918347162136f68ad90ff0d6208745904db5805a12360238411091a01ba6d8c637246136b608a92c09a7b2c8c6d68b11034205441d08d3c9b5b0d1c1a68b1325562a4a6d5c4d10da122362c385af110a22348d9881b239a48026d1c7e7058d365e5c0835116b1365631b80dd058d36460188d8d9cde48023cfc5870f3d36162c385ae9acb15342a58d649af72d741aa8a9a9aef4a3c5894d7381ba19826b7c4ff163934f65918a9306a62c4a45bc8b70d7534ee5f48baf1a760d1c9558bba8f3f00b464480471026207440a91b30f3e46fc69e4d6b855216ba6b2c289040e006c1264d578512092a6aac9f514460d3451a4d438f36204a69dcabd274e2fa269cd28f255634d65ac8a0f056a2c4a004c3ad001134c62b3932a9a4b13149f64d2383924d82611c25f18450b562ae82d499df15946774d138ac6397267bc4f9270d33b63b6938a99cb070c9d24ce3a78649c24f7c1c313dd1506260854099bb159c95c4cd78b0e39a266ac031240133462b591d8999f13ec9cd4ccd8a224b82637c25f18dd2b8e0908ae2998308646c64369869a4ed2088c369022132c6287936e992b070c98343bd874e0ef245dc1d51175217e3bd885e95ef00e457b4c898ace231a641c629163d31be03d85cd046930de2b69200985b1a8c9aa45918b1e16443b34c0d89fe4b2a57ec50b15f92ffe34582fc9753022c043874095fb11545734af78452487a574d17b2316135c8c14ae782a613c2571c1f7060d2a162c381ec94e3071c09f49ef89f614ba354c4c10d51272e05d86110885222e045824e90f71d3c3ab8736909f0cec0d583008fc313443dec6790dad1e460e181788ecb072c9d84753838605ea387c2b3057a28ba35ac0bb017e1e8405046a98eea4e0a330c637058915063ba81c924ae) (ReplayFast.packedGroup 6 0x4dd415d870d14561a2435f49279c5a131c0e4930f10de1dd418c8d6709962c6415d8926963323c49bd8a2094230724716930f10d620dc3ba851d0c3a187c0ac874f0c1a1d7458f8a11140e24a459189cb0abe0f144f48b190d124f0458892d986b20e7a4f4c4cb08ae12d236dc61d02b2182c3a7875d26b639541e189e90c3a056430585111cd217b43068e2d25b24dbc36d537594622f5403693788db72c6449485410cd21b6a96cce2d0c3a056430585111cd217b430f860d26ea4b64493c96b124e4dee2af845723d54dd630e861f125219a42af845709254d6e734861d02b2182c2f6860d1caa13442658e2d26b64dbe96c8a3117aa01b49bd535b8a221d5c3a789290cd24d6a734ce6917c138b67168be6a6c30dc433f873aa6b70dc439d4e559caa2f323a9c7530a594d5e047824ca6ab072408992c2a6a71f0492452eb8dc6051c38d92eb02f14d363fe87c886531b94194534586a20c5c4645323a6464ce299fc6e51101223618b888ca65f1dbc9605315828a3a12989d3eb0d754c3e263930d8eea14ca961d2c30a594c1e23684348e3f06f43b584ff098e4c8c38f52fda5c22de2978ce4525f14b8e9718aa4a5db2e041568a8ea4b730f460e8dcd159d359e08987b91172050410f8dd6924f28c45d18be7163e2496036937e891b2f8c1888ba0810707243bc92d125b2131c508925b01060ad4505811326fe47ec24693b8810707243bc84c70a6621ac41b851d140e24944938b0f26b202ec4e5838902264dfc8fd87971c6a01449dc806b01b6020c6b35291a52214c2974c11516794b963828be6a5934b245f052e3957a0ab450052e1950e0ab45f04a1194220ad458a52db942e0ad458e52d9855e0aec2d48a2f098e496a96bc1c9038a285a968ce2d055e15fa967d1f90a5d1d4e8fc875296e3130c5b8442f80924f2c217806ea5972dfc1568a8ca5932a1c14d8c0ea58f280414d8ac8a58b1d3c3ae86d29bcf379c958c29d056a291a6e0cdc125330a7415a8a36a51f4a3c15a82a917194a3e521829d145d209e4138e34a5030e24348934d275549d618b830b187549c68f38140a4c713fc1a98896a4b707246e3484f9476213a450c7731141495e08992c0a4a30b2473d524f82262ffa3c4c06f0f0e1e22924c1c306924b5a0acc57902b1491652882b1184148e63bd92db10bd488e63b8c7124171dd48fd52058d1212aa8fdc1c90fed47963bc8532a3ab044c09f47f7a72e131c3fb51cd9476213c5188dc39b862eea6f4cde91c3103ae0758126a3631a2c18886be9b8f1de46e38532a2f7131c5e74bb58a6621bc43587f5106e110c5da8bc4a173477c0a050698e2e1c4c89150538e0621fa1e8c58d07a11e763ce806e9f23131c3ba814123be1aea790c885236638d2092c125060d2ed69cb8b98944f2ed415e8a269c6b163471a470f8e1e2ee277acb97057a288272ece5d1cad3bb60e08ee786a623226ffc147267e4d6a6eec74f253533b627f8c95259233b26ecc7f517fd05f627f8c9523f205f26e6c6e509fe4b9a6dacdb5055e37626dac9f3056a2a4a586c297161a2c7c51882a1171d35de6de8dcd1aed3596952805d051934e66628cb9898632e20acc1dd02b1158615982b514c105b615982b514d105662b0816d02b215343a78dbd23ee069414b803924e601d41ac8d388f3f2d641868b408ac305b40ac8ddd03ba1582382cc1505362a322b0c5750ac23b9a2bfca1b056a2dfa2b0c74f052e09ec8fb81a30ac21d742bf857d0da63bb471e8d65116a1c143cf8a19150e2a345288db526fd1e7e1568dff16f22dfc5a0826526fe3e447db879f1f5d1c1615a870504ca18a47db4eed9dda3bd41568b7f06223bac5a04ef594320c645464eed856a0abc50d831114163bae16d83049dcf07746de4e3d9c7a3ee412b907e9dcb3eec13291289c7b099412c8f969bbb05b40ac8ddd03ba1d3c8fb81cf0a961d7471e82969d9f0ad41578a129c7b068c01e80b31c7a0b6c00d8305041137760ee8ece9477377415982b5053a28ea76ecdb51e9e084c78c4db5843e08448284705a24a3d4488487051b6a414a76bcb5906162d02769c359049d3b3e6de816c9d87071c9684ec180a22a1275ccc1705362a3a0c1c0890305375654682b118ed0a5e14b82b5053a0abc5044dbd9b7a3752751cea3194d3ad603182069d63011c6c14e45818e3912753cb6b055a29da6abc777038e355a751c4c7194131761588c7118ba31dc0e580bb0eea110c9ab8532866306b4198828c852f3a8c50c829714893a8e14d82ad165d37766ee8a67053229126eacdd50556286274dc50708aa124a246c02b09193a563cc806e82cf131c0b3461986b20dc45d78be909fe18642974e87898e2f82742c68b022649926bbcd77163d39ce3ba81c9098e14ca737c01327c939a651782bb1639397626384c517a5395e5f184c317ad395658b82bb14512c3658682a30576287a413c7d9104e1e32586ca0705522c32728c02d27ed384e26292e49c1307347044dc1970a0aa45104acb8f522b2a6abd397277e0e62198c33101224be2315c331049d05b60ac857d0aea18ac0b6896712d20d043a7875d06b20dc41b786d323ee2ebc5f48abd17ce2f840dd876b0c3218b627f93bc82db18ac709862d02b205b45dd488d838e37020b6c5750afa15fc1a0874f0eba077417382db163e)) (q (ReplayFast.packedGroup 6 0x36ac525c9f9149629544f4c5f31b991b0618f88b50eba1b041668dbc8d8322d43a7875d15cd0bf634587f50d820bf46e08a7e90f71dd413d860d0562072c911930f098e21bc6f18c5c814f131c3ba827b0c1a0ab472b80a713d22d02053c4c70eea0ab472b80bb168221ac8fd883710f5020e18f8dc30eea09ec30682af056a282c0e484c701064c3c31480a6924f2d8c1568a6e916b249c45a498d86222632493c31f02b239a49258ec1124e38f415a8311133138f618888f4924f0064011831f124e1d3c8fb81cf01660e7c30e815906b20dc41278bc31c793b064f582b5120d39a641f924b124f249c4d8892d85622412493c2b3056a23e245ac159063e370c3ba88b5125a492c760874386221d0a45ac775116a492c7348ec10632249a760c8eb1d4f0ad44a14e6991fe0ad44ea4db59b6a4b8a6e1d2d1259524b69258999055e24b245ac8b51ac20ec492548b5876a492a334d2ed055e0ad450e46199d9e3a9a18fc6690c320c7c5868a31116a370a72bc1cb0a653956152894c9be32edc5c582a514513766089868b2625081e8f393a282430c141818121040d1f1e6ec87c69b570724987928d1b5518663348a31063e18643348dc29bc71b044134dc185821c3a30cc66917ce19a45f084c70e9e0e7c8fb81cf03761dd433486189b57131c3ba93268c330d044b389690c322af26d1c4570971365e0d083a09a530f7c25e4bffa2f62f2a5eec6790da92f5e3ab874f26cd2f161e1849a978717643054bb58a2606625cfc3df23d52e769e086e5069a231438d47f78b1e17123a4c369069a051499e4669863e2c343348749063e379c3b9874f109e1d7494781c9098e14cc43587fb0fee37048fb839f0346073c1828b9d0582213c1b883591bc60da451347f78392131c3b9853310de22e458683110d164dfc03387f703ca4c9435f4b9d95562e6615489f495cf47dc0d18b188cd30c7c3344a27970e1e661548a228cd32e2c1548a28888713dc39d431f863e056433484430f3127a6360886e88872f844b5924b0e9e1d7422186650b8636aa221ca31038a25ac925875d17ce1dd4263930f10de110c5ea82cd17460c443604443978628c405d860d038a2f9c987886b106e110c1e2896b24961d744f4496185a20cea43dc82708851e6618f8bcc8eb7116c57346c191721b043299382859b07c4166470f8eae1d7422b866d0ca10ffe1da83b112c235844a9431f863e0ffc38744ab88b61942166c2cd06050c7e1ff84ab063d18ce3a7875d0c6512ae334861d0c3e05643a7875d0b8612ac319c6670da512ae43d82bd12ae157a21fc3b5076212d218fc6331cba2e749c083ff0ba607243bc851d0cd2083430e861f02b218348f293b910de21ac3fa843f177a2f5c5d2935b070a0af47048691268e18c45cc887f01ba0c7c6d18798887f18cc72e8b9d27020ffc334820d04f618340e491e510de22e43fa884d10d61de42e993b90a3a3bd421f838923f61a2c6eb8bff0a824e0c255887f0b4a3b0406e86350fae227c3f6863d0cbd18ce5ce83ff0cd2083413d860d093a10fa2e9cd290eb510fe6f88ef5062207243bc851d1be2289c77a868b26fe131c1c4811323ca47ec9dc886f10d6074c4138047005622e441b887f139610fc0378dd70d7618cc2e988ef0f3216942d08878973b19a40f881590eba4c0c181828b059a0b24925802325f10ffe1ff8669116b170c3a7839f05d24b123a4c74f0eba170c271c4d10db10ffe3a48669107e0ffc5e08ba117c64e0451787730d160e24291874f0c1a02ec0e2839f06de0dc41ac8abb17ca2eb4254c6e5028a49921ffc7490cd220fc306851d0ef222d45eb8bc51cae2e9408a81c907121a44299886f10d6213443f84a9088a28cc28e87570c1a02ec9ac879707fe138c0a184f517b92e6672e81c927024b049dc802b00de01140248047176922d63bc87490cd220fc3a78e5d039214cc43788b9073e47dc0d09379039214cc439851d0eae18345cc8b9d144215043449359088a0ffc27a8b9f09be220c1c38359172920fe9a181f111691d2633487490e9e1d7426785c30db11d263a4875d0cd21d3c0ac8e55179e115c26584b91073068c8fb47498d4e19a43ae8d971cd24dd45e08ba1091a28bc34581130712148c3b987570c1a02ec0e289cb107220fc41d87f50f961d245ff8143064a0b045d6835906754dd673486690eba365c2638773039214cc437886b117220dc9ba937986224c9e8fd937f264e375a9baca2113962e62734c1590cd239543ae83c51cd227a45e5536f86e20e7a734c49d04f619a41068827078a056472a875d13d21dcc3ae86691b2e47ec5cd4e558eba365c24e820d0c3a187c13d89651cd21de49ad8e550392209c987886b106e272c43d535b92e2157a734c9590abd25964b2855e9cab492c8fd895296330b341824a11861a375a334c6691aed1b06348811b0eae1d7442687f50d81249e34481150986072429992c110de087c9ee47438392131c9878d6710dd1c3609184ba8d8312a49a384450582194235ec6c10e861af236dc359162119a6386874f0eba395433484d10cca1b52334ce551cd2187c0ac85c50db619a2386c61d0c3e0564386887b057625ac925487b91e2157a386c929249519a630e861f02b21c344948a110cd2144443d470d839238b4987886f1172131c3ba8319124e) (q (ReplayFast.packedGroup 6 0x4dee53b82b3145115865db856118c92ef65de816d18ed4de62a585530c154dd61bf86090e7d4dbe0df8355013637fa2edc5db0c154d9e33f93598a221cfa9a9c0b103314d1e07c9294a68703440404de9809218a42b1821f1bd12a661a38a9896132a6c5ae834d168d2b761a38b0895a72b4c56e525b96fa13f45514de3831a496a6d1c1c51bc51a6e34d8da2a5eb1dfc9b74b198d3a2c62166c69d0599493e188924e8d47186c97a42ab8dea0aaa092c6a302493ad62cd8eb499631be465844a18a46128235ac0790d6901fe0eb807e821f044c0875247960a491a99fc7750a5d4c9e107821d20c54c9601c92e2a6472f2c2618bc6a61f45341099054a5fb2dec2628b6e95b7318c56d84fb18c14bb6900850125cb219440b427184e2204a963c56d00664b1a971c57903c54b6e58e84c71641228634585a911414b4e88c8213209d4b4688c821f1e952dc62638b70a0ef172c2e690768fef15d43fb52cf961e2c749bf8b20895b12b407b52c383924b0a965c03124614b261a18bbaa58f4b4c900528d805a48c293ac47318e53cd631a86371e69496e01d924988f231ca922c6350cbd488e0ae8e7a8ea7070c3a9479f8f3e2dfa8f4d04f223208647a551e78ac615ac8b14dc1806648c2629c64f1b8126ce0ed80248687314c55e834315a926364c689b2a3c3051c27d8790a35319fc24940a78eae1d740534b078d122c1a4c6c3171319306e0a38145183545ee09b9000a17319cc3694c53869e0d145d74b0587620ebc1fe4ad3960a0d1c1a98ad2960b314c1a28b04a15303bc3284c59901e217a56bcc59068e0d4c56b4c5996160d1462c4d7b8eea13046bd86a8a11327ec535505f8a121cda7ccd2ff100221cc64a4f91a6123252794c1471a453bd602881ee9d9f045485c93829d83041c0cc4bb5820e2ed2316c76b0c5939a6290868924c927ee4fd89fd069a295a306c60d25fd379e3da888e93f70d1c1a989fa9bc7071c0de89fc9bbb0d8419e4dd5839a14ca142c22d05093736457871888771dd434484c10875370607a84689b570db41cf4d3990fe1c0c35c4a6f859229bc19d43d180a20f42689cd13062e0c445264d1394d20c2c5294c0989863022603c4c7098a301a665c0ef0925331666280d31e5209f478e4cc59f2a09f47cf447d88fa19424d9c9b30616266a65cc4ff264532ce1b082c9047d3236111830698eb07247c84c3f8eee0e6256ecadd187e0d3463a4c7381de042a5b1cd3915cf131c2628cb2959f2b3c5b18cb915cd2d8e5b18acf898e13145674b6395ce130c5b14c69a23618a488c4c5d8b0a344a0d7d275035d31562b58e0098a32b8c9cf4c3da14a09f48304c3998f22b7c1a68c408e1b10fc3864c1d8b0e417a5b1cc09054e31aa567cacf180d05f60e1817c960f1a2c6184b018ad6360a573ccc518e60a9c6084acf99660a9c6344a918112021c0dc4a8b9fba095c8544a83859239ec537c1ab0609297600a824c94b300840854a559fea3fe43588fea91871ac48c7480b8a0e13b23e1c4ff2752202c40082650f864922405c355275218368d493388107020c30688c310164b92461ca3b063d202e40588c30c1a020c96448c3863e1834041874f11864a6c96348c391861834263877503920c7c14d874f151e13fc297839f10d60d643fd93a914b521ee0ae887a940713ec0a391da93d30ed49db89e091871d3c9b7860d0106230a493c4ff259e3392461c74f118606f418f874f181e305c5228775098e13fc04d852f073e0d64436935317f1230e94d8ac88c1b020c30648b584b23e82306cde7251e213c306880b8e9e4dba306c4c703920c7c15a829d1492213c18f82b5053a1d3c306929b13ed183618f85f30ee6213c15a829d0e9e0d5427f852f10da0e7c4578359267228e2254c01b01924be2041c60d0952020c18f875b98e20ac4543460d863e0ad415984a901062992254c0830952331418f82b50952020c54444a99bba1d3c9b7875b01061d3c30692fd1602321c6638a87107e06f4291876b017630e41cf83890d16044c1ac84a918a11d6e405875b107e1dcc18f82b501061d3c30691f7073e29b452781a1039e0d041b883590a461a2c4ff8a8b14b24f042f986e5118a1c7427b84fd14ea230c541487b8a0e230a405c31f056a020c0ac890324951d6e18f82af01064b6a193c1c3028a47948f083268d8300f436744438886098c12a907e888741cc12c90fe85fb42247cc42ab8a161d6a053c66b0ca1020e28e831f0e9e020c0538dd52596323454691f7073e20fc05d81cb039e0d0461d8b070712044c04d835906e2315466581450ede13fc0be8c9523b604dc9d740a78d821dd404188b5063e1d5c3a781c9098e029c1559245062221ec0898a6714ee19b417e880b10de4d1442f929d151e0d0422140a7898e1b043ba8083116a147418f874f0c1a0e7c0538a5107121a2c188811314ee0d641b882fd14b64cfc54740a78e9e0e7c1a091f7039e131c0e4877506b20dc449383111b56029a493cacf24b6307461e8e5704b247a2053c0a7124d020e18f874f056a020c0b691f7073e07240e7834114060d641b88a5d13d22a42041c6c1063e0ad415980831b7a2934525c3111b55020e0e486c1063e0ad43a791f7073e073c1a0808306220d641b88a4a81071d3c1cf834123ee073c0e486c1063e0ad4041835906e2) (ReplayFast.packedGroup 6 0xe40ec8074a40f481c827542d8446078a893c56d0ace449aa15c637058d02a60548a58a85350a481e82e722a150a617682e92039351613d8eb4846f0c746a28236a84f0464125808f0525204640e8810a84b46ac8fe92a4a56f00cc95b5271898a04549389204a847070c27d8530a61b072c986542187121a2c44142c58c6e0b12071c0e31911507611e91c2a8370b8c8fe53d585ce09e29e6c57d03c54c7e0148de8a4b3082492c805b0e814c5e0f88292a36f09742fe91b724754c560a2834d02f537fe27e8dfea3bb0c2c98f4ce599ca287415e8b5c99cb0ae415d8a6a8cc309f463741e98fce074c31b80dd10f21e140f486608d1f149c98b437386e63e8a346c7fb09fe1b940a292ff069a4f0499c91dd19ca1a343478c22896712cc1ec4fe58712044c3e54ee38cae17c438c4ee183560cea764c781073d3af610a82190d7d258637b89609d570dd49b44e8fa6f24a22736c3590739393e28b93cc9c5319cc36b4e078d321b626f5c0e727a9372e7f086b11fc936862dc85bf0abd03ae07581b89ad715ac2b3856d2335357e2b3856d232534761898c7699b7154c2a685c49833155c2a885c4958730b475a812494e71a64182484785960c023e8c75706750296017816f01491ebe2ac8ac28f4b0ee49568cee858b161c17982170b6222148d987e703de00341624659807e487a26fc8471cda1e940408567013e00cc90088172422206444f881d0f52204c26f8d1d0cb23aac5398d5f0f5e37ac04287d08f5f00e42948081035206c413586cf032a0ba43d74a73908e39b43d280810ace027c0199201102620743d48817242219647558039012e01f43e88deb14e6372c111843515e709b49714a73908e39b43d2809f0066506c1d381d30f0a29cc0288e8e8fa3211c73687a5013e00cca0d808109ba159c1d381d50baa1e1443c8a73283a3a3c7718051268519668e488471cda1e9404f80330102159c9f98419082e1f446f58d5f1dc231bc9f182a91a11137e4238e6d0f4a02042b3809f00664804409941b074e2bcc26f8eab27e610646f58d5f09c3075403d878489bf2bcc4238e6d0f4a02042b3809f0066480440a91bf102646cc26e84df268608640f68d6b1b05137e5798815237e206444f881d0f6a204c420881f108e39b43d2809f2836020426e85670a52336c2938ee3283a306443a8e07026e04bc9ec8ec91d7a1264228844f09be138426983df0d4e3a3c2d58659079a1db42504c1995e63b8ca0e8819113e204c3f3881f0f4a027ca0d808109ba211c73685670a52336c293851b0cba306432f81bd0d4e1ab476484d309320f7c9ec8e8f1c0e0f3421b84390c7a0b1498a82c68fa34fcc20c84171bd6357c12f8ee08f5f3b8c714941d19dd1e964238e6d28421ebc75593f3083237ac6af807b082e3b842b583bd04be17343d288171b42484417682e70bfa3b8c3898e4e8f5f211c73694210fa2357c03e87a51b420bb47718e290ada507466a8819113e197435983f51d911e961d3941b0f4a3b8c2b6941d23de204c40e88190fce1ed444f80ff0cba05bc72782db1c0e38a418886608f4b506c17182e91c0e393c0eb816f01fe1eb43d787850f4a2bcc0528d1d27eb094c57b47d19c524fd46d083f90fa14fd6a1088471cda0bb41738ee31c9e15b42168ee10b96098c9fa9200a843211c736802d2841211e42383eb0101211e423942307b63a3aa11c4271abe167c04f802f084a3b846f4c0d31bd150861fc8d1ca83f4cc44634af38a4e011c0248af2a837037c06e941aa83b18dc31a941b9c0e4f6475e54198c6a1142a0bc4ff03864d3a332c6750cca157a96ec1c325b9056e323847b0d01055e0ad8156a82b0b9419d541385d20b8c19d541182ba1bf419d53f99cee0fc4693480b876615dc9fc415782ae0092206c40d10154bce0ae92f2a81f1434276540386e20e8237ac6f50df2157a52cc01514b1500628f85210a3a32b29ffc03d0165000e291851f000520c69f081711062219c28153f98bba157a415c03110564f82431d3e510c614029f6c01d02154fae29185210a3a3202001c823103e20bc4098407000648029f0c5230a3e4f82280c51f0a3a1c4428053e58a46147c2e584049ae3148c2908d7087e70fcc77753e180fa101a9eec51f0a42037c2264863a39e218a9edc04907954f5631f82c4a7a71adc2da53758a2e4dd29b4c77f073d4d7e1369368a473172c2054d798b0e204c6bc91b326bd1f1e0e6923881b3036c06c80dd0f8d0e461c886990ecd2d0e0e2806d16854f361be873ea7871a5c36953bf8d3e12ea9aec3b508b24a8a199c33326b94ef69de828ea67b051499e92fe8c9b0a3c3a080c90411192e326864b0ecd4ef6063824ea753164c10453a78c8a190c3b353a5837e0d5404d817a9c4f0d4c8f04e239c4e388c0dc46958d2a1a4c2af53a18f024a6a9cdc689098a1afa8f1cde123c636da6f3cde701fd481608a84c524094e4e2db9392a7331de472b53938b7a1bb29c5c5fb2632028a0f3c1e705fd4dc61b19370a7130a9c5978a19054a2d62153d389057a0a9c504538996520aa45074057804a4a8c02b829296b72d6c50d82bd16fd4e1e1d983af0869173e24d85cf092946268bf919909ae46229c1c60b0869343e2bb8d0f0c154dee309887e8ac34dec2b082bd05622f329bdd37b14c14e0654682b117cd)))) (q (q (ReplayFast.packedGroup 6 0xecc1da8147028a258c97989548dcf05ec373835e8ecb045426192c082f70d7c27b82b501360ecc1da89ed06aa05ec4ee92f31352278c372944904b23e620bdc1bf028e05ec3e0886d0eca278a582d2f511f11b9e4b582bb125114c61d883b5022604544cb84c19ac2274a1afc903120a50cc47381c309ee1de4298886d115e0d7c483878128f223c426088f70dce0d041cf46e7876a0ecc979890126da1b9a260c77909ee0d2426086e79212144447e44c18be64ce21afc77909ee50cc47381c311f614c443986110a460ec41da835f11ee0e1c26088f10dce2ba6441868b0d121ba647a8d6111fd1b9e1d983b50dba1b94375890912021dfc1ba8d9709e913061af88f7070e1de427b943311ce070c47d853110da22bc3e0887310d61844291827b074a0abc475883f11ea1a34345890911061434375890086bf1de427b943311ce070c47d853110e61844291835b11e20d7c15788eb107e508447a435f876a0ecc9798901063613dc37186e90dce24243bf835f0982365c92844c191ea1de40e1853110de22e43fa83a51c7a131c9aa91fb2362493c07d85870b4a01fa00cc8f900321304a3f88fc898323ec48286110a46241c3b984c1183220fc47a8ae907121a2c43f886b1ce6240a260c907120a23ec26085a911d620fc48189070ee6148c47a83890c221a2c574887f10d639ca574c3b3076a1b7427689010dc64bd448444c1920e23f4482877311f6184429183af07620ed4481948309262c143298067098223fc6b0937f11e913061d983b509821a245748ecb260251d44805483899623fc0e4843b1c7a0c6441f88eaa8f7239c4d78900803323e4a198018a8df51bc4f2877913d551be3b9877513c513362668956a7070ebc1da8107092909be127828e803323e401180192706025c059835b28f60764137946f1d56520aa35d46b13cd521633f873ea907251c15d89eca8ff1344a39c3af076a19e4249546fa8d251fa137d46f04de51caa3fc1bf28fe4c54a40c92f057626a2a3fc7c110da3254a3ec93d0576278aa3dc02300324e0c0599471107e244448e8a4b124251e63c08daaa8ef24446b08918a70f0aec4855383a7064e1ca38c90b0576247a9c3d2f5270e17b49c19471128e51dc1ad892f12860d343728c0d127951de2a8855b0c1551d636e84eca8e34bd49c385510ab6182c1ad9470a8e70ecc1da934909da06b43ab8740a8e3094c15d88e1874a27b447089a92616278aa37c3b3076a4d24276946d83421d2c1d0546b89f627826fcc3b3076a37e29c1c3af076610d49c185510ab651aa9c1d38328da0d6c12983a513c6238448f89a91f2227b2a36c609270d4e0e41f83af07664e0ca36835b086a51b430489bd124626b44ce8523017606fc0a2838713ce3f943bc8d2310ee27649cc8e73097e255c4f8546d8aa2156c9c3946ba5ea182a9c1c5510ab60ebc1d9870103b24e0a975c9db134e0d349755469a8d213f427f89daa8d3247427c891aa8cf245c27f89c2a8b708e413c49b1899e255e34b843e9267041c24c48f991f2516c4d882b512ae0764499545b93620aec47c540f869a4ce295ac3b3076a1bc4a074e558356068c0ca49af82a64d2214cc9af11e20a6447949af8562395223ac917138611d40a989c10a3e05444d08387028623f40e5946528b626bc1bb89cf09f22724a2f92b5245d517630889b4a8b711d447e9467270e054c4e0815113425174a2d8609139d51760e6834728b9519e47e80b113920ad44af5465817626d223ac4751385518e73d86f305ca1cea23ac47528c60ddc4d75463a8c602c44af82b111f9467e26384c3233e273434b89bea8bf0ec41da8113022a51628cfc4bf098610fc4df447588ea27349d0945e88eb4d244e089cf09f20724263933f10da22bca3180b108ea26849a489c1139e257c1a5936d139111d69a489c1139e13e40e48475135e4e844e684c7267e21bc3fa9465233e4aaaa32c2c10592493c4c84475939e4d244e084f928c611d4058895f06a21f1a23ad4630ab60c5c1858313139a264449b869905920c0c19b81f1016211d2a31c197039e517e4d7945f11f951861648a72a8bf0af44e4545d875e0ecc21a85ed19ed516e158895ea8b326446b089bea8af1a6418281a3074505360a681010329515634483172746107435d5453839e0dbc0ca47f9839218b43fc924ea8a3285c15e8b568e57144424c47258e561c943b3544f8aee30e2a26c6770dad4ace1b392b2a897511c5bc544989fe070c9735447942e0aa45965445898e044c1889384a887498c4f94e2d8c0e180c2af4dc39b8638b263cca8f056e31e29c0c74d23ed31c615c8a6098af2a1c15b8c709873492c2af85df0e812b761bc81988ca31d2c3284ad598722b7456a835318ad2b761a28adca32306943a7874088d3191c234466f8eba1d3c36c46638cc619bc2af4df39be64642703c7811c0d37be5ad8def05760ae45344def951a0adc63b4bbd977a4e040b68deea88329dc5b582b718c94bf615d82bd16a92dc65b892fc96632cc41548a1aa87f1d2c19e543d858a4332a1dc2f303dd50e6135824ca86b0964a1a54378ace0ee2a1ac27d0b9a2a140058234a6630ef40189330910f098c443542782b22f0aa0ec5df284d2ff62ac941c853f233c5fe82a1053e299a5feca45056e2ff2a19c36f1f4550c62638a86a85f) (ReplayFast.packedGroup 6 0x70446a84c313ad23560e084c30f9a12fc4df86790dae170c49c89d5057623fa3e6c1c1097e255c26388d50f9a24824dfd19f03811fc641d89be89cb13144f241c19386144c48e850713b627344f387f113a613dc4dc81c109c9273628889c28fe312fc4ab89e50f9a1fc2464c71911671b9437189a491470e141c580191305202630889b88fe3131c3ea851312391f361d884bf087e1d741d983b5096e06cc0d5875509ea1fc41c4868312ae2734a37880913ca277c4f889eb1146147437187cd110520260de8389098e0c444ed89b913c6279c28f81470c221b8c742887f018a202445989828d470af415486a290b7144c28889229077130c4e147cd90e6508a351c01912fd07061a981c1070a051c28f81150d46067c3e4880d0f82232409c81788d4702ec48144e58dc6051c28f801913060e2c0628115037a1f243e6885b1076139424f86a2939b14443ea48d5897e255c4f28513233d22ce00c8eed187e0d3c1a2897325de26b23f8c4bf07620ed44ab8d611336131c4cb47e98dc61dc438d47d5a33e270a3cdc2fb11a91ab62b686371bd61fc4459865c85f71a641814231803e094c3178af70fd21b5c11882fb0d5a1e6c35889cd05ce41748508dc68f371ab417d82310fd218bc00f82532542088c1da91872142419a356c2fb04621f54317801f04a62bdc3f48d5f2542088c1d883b5230645d4831858d21350bee118862f003e094c57b87e90dae0bec17382db139a439435890e085f70bec118862f003e094c57b87e90dae45348a890c30d620b844e642fb8462007c12985510046156c1318255072e006447c824d26d2182c8534231803e08c485b82db21f2098c130911b085a3eca118c7d50c5e007c12992a1076a44543f4911d0446413c57b91190b0e1b5c6af806704620bec3cd90f905ce49fc4e688fd0d5a3b0c14d8833803225f23cdc62f003e094c95083b5222a039c3f4911d0c6a088c8278af72232161c1d8910b0faa357c1068023074a098c12a911b20f24d7c3cd8019110a0acc70c47e98faa007c129862f2542088c57b8023074a0ed417182ed05d21fa488c911521f2402c85b904f0ace161c12a8cdd01be18fc6a190788fd3007c12982e9254208343178af7076241748368dc705e642846f591750fd220cc60c4dc78c5e007c12992a10446008c82a826304aa0e5c8328dc7209142863ea85670b0e426a836c01f05d20b8c01190c304c609541cb90e31b8e41b284dc2f30461417600f8023076a450c1318255072e46148508dc780324d7a118c1d3003e094c950820d0046156c1d283b10c7e37ac3f487ed1066152460c81eb046209ec126909a8fab007c129862f2542088c1068af7075e0ec41da915d22c2458c882905d0b0a01446e382e3219a0bcc6f587d503dd371e317801f04a64a8411183af20ba441457b916322ce1b5c2b286b1139a0b84a1e49cda4fe273200fc62f003e50bc478801f285e371a3f5c0e7063a0b1c3f5923a9dc34b5432e44538a42147c2294e578ede280a204c0e70776204c8e788410f0a10241e393c69c9723c46e3c96b057a0aa400c894c9a731dbc4934a11a35e32224c5c2c906060c043aa8ee092f31614071492b8ace32249948e1891c315ac463462f91c218bc4958019120a0a8c479492b8c5e238415c890491c318bc15b82bb054200644c248a38c2226ea35cc5f7240118be1d883af07fa24ac2e1859f076a51bc31789e3120a27ac72b81cb10de22e435c8a11133235844c589d48d730ec41d783fd120a170ca3789e31cae21bc45c89eb0b3e006447c8985053625ac1b691b113323aac7d1839f123e1d343a58a6f11c117e62fc9213118d18be49583b1075e0ff42e1946f0b3e47ec4bc862f12060aa44c1462f8a3a18bc1549399056a072c4c3897b10de21ac4a686111172371c35c86830d1210fc4bf46b98d723aac4c48d390e260db4725462f8a3a23ec48388f30c220e2c14e88f1260239cc437886b10e222e4451862f1a723aac48453018d061a2421f88fea3f70ec41da8019057a241c48181cd23ca21bc45c8a1111ea35844c588fe925723ac4a182a912563bd615e80189d971d543a586d49c7b135c6994c198b1a3bd24f6c2e905da06624d3cd6113ad262e18b843a92cb26746b089d88f7f13dc27f84f928f50d7e1c4838b12e905eea34946b1245006647c801902f61efc1af9433123e4e1c48e8a4b12421e046d582b512191efe47c817b0f7e2336a1989108f7f23e441f817b00320d7ca3884cda86623e20bdc8f900320d7c27b8b0502f613341ad83b1076a1efc4de89ad133a279c05d8387028a35844ec89ed0ef2348a3dfc7bf06da23344cb883f28f923361a686e5037e512464a8f990bda21b411687c104f2025c98a47bf86b6262c41f9480899b05ec1ad835f037e13dc1d983b50712044c1b68965099a267c4d385230176325443587970286051c4d284f50e9636aa266c113071206fc27b8145069a1efc4dc876f099a476c0668926899b131c26189bb136a13344db47bf869a05140898389037e148c05d8fe50f2e067c46687bf10024c5497f8097045a09e42f693390eda1dbc4f14965837e26f44d689e70a4602ec0a28fe510ee48bc4f64959a7020c12373c51d0a4626e20bdc35f037e15742a8855b0aae05ec4ac89730a4602ec373883f12a6259464a88771fca)) (q (ReplayFast.packedGroup 6 0x22e442687b910d600240b280f901f603f493f84cb073227c43ba81c911ca14740e083a513b248140bd8989003226f41c28317078e1e5c9c2939b017602fc10f8e9482f70e2c1284165838207243ba84f70a5e21b43e0886f0f720e6409f813d0f220c6418880670682251c4ce862f090a0bbc0ec82c912e60d244d640c1873227c43ba81c911ca002428e81c1074a0ebc1d883b5093203e408389231ce621bc43687b9109a1f040b2817b02ee073409f813d062e0c641888029003226744c48d610716276450193a3017a02e406084490f110e661d883b5022a044c4b241cd82ca0ec41d983b513c227a49a484ed135a06ac3aa86dd070e4a5425e801913b226f42c4898882f7248c0b28e7310de213443587750a3a0ec41d983b509f605ec4f4934909da26b40d587550dba0e1c25e89d9137a1a249028d23087a21fa0b2c143028e4d244f040098ca600244f881651ce621bc45c81cd04630c5c2664165801227c4329892304621dd40e4851d03820ec41da8165003226241c5822f117a0734188899d1ac2276408a8e7310d60e6450180b912110e661c589e12692050c128c90901721e5a117c8731ce507363ba81c107620ed40e641658eea07240e083b1076a0c5c0b281cd8d761aa4345896482cb070445e88bf10e6203c4f7839913d20d144d640098ca607043b7822f0462002400c8165039a1c6418b86bb117a21cc6ea41cd83820c5c931416587660ed4490835309fe0f0436e86e309da277a004c009045e08c43b7865303820ecc1da863d09da05ec0b288f903924a74437886d10ee22e4457880f039a24844ef83530fd107360e081cd0e320c5c35d41cd862e3b9a0b2c65304a207341a083b5076613b407c83af092a1dbc28e81c1039214bc43587bf069a05943ea883b930e1fbe4f582a9120d1f560e081c90a5e21bc45c874d0faa1aa435d868b0fde1fc626589928fdf0ec41da8d6114de268a3f5c3b1076a25d46b0897e8fab1d34188812b0faa25dc53789748fab1d340e0838b23b603144cf8a6f131d1efe490890f1236247c38c838b0dc64dea0e6c1cd0f7e36ac48647bf839a194c12883410046156c1a68dab074209344aa81a106791c7e06288fa8c7b18f49a4817b0ca61b741e083410e961dbc28e81c1039214bc435871f06a60e7c47c471f8dba2484487838b0e3221fc309891e8e330ec41da86890d1651da31ec6dd0eaa1dbc28e83b1076a050c0d584bd0c7a13fc490890f123224540e4838b0b13045434485888c7b0ec43aa83b5035612f40d0874b0dba194c0e083c109ca23e494e835310de248448c88b9062e1aa2272c3410741073632980230ab6094c31e81cd003223e417482e3049a09442728709866e51b419c463d8ede14740e083b107660ed427f946912424bcc9a484ed0392244c0a181ab0eaa1b741c384bd122a246408a86890b12243c00c9345062e313a2c4c61b1a9509461d783b3076a0f0436e86e50dc61b7c27689a513be246c1ac871f01f644c489e9145108a11420e6c1c107660ed40e68351253a4d3c43688770dba22bc40784ed04a108be00486530a2603e44d7822f09f21c244ef858906a222322c4c9af09f200644c087bf05522772117c0f90ede07041178e4b0a5626bc3b7886d10ee22bc40781c904a223e4a298151119217cc459871b069626a2128c351268a1fa44ef422f81f218f2004c2310012041c128822f0b121c264d784f912c618f60588adc845f26bc3b786530046156c129858909f2277c0e4863d062e006447c898106de514c0a889a5045e09347f6463d83820ec41da8d251bb2162e4e88d6113291626174901e84a326bc3b786530382008c2ad825104a60d2c1a8801911f20934a298151134a1b8c27c81c91fe614bc12e8dcd10d909461718341033226bc011855b07660ed4128897112c613e481b90331ffa403431f87eb062e3fcc00c943884a30d049a942318382120c11840098ca60ed4175848b00120d0416f825102f640dc7fe80e707821b8c3f7863c878307040e4934e84a31dbc0e083b107660ed49a484ed03561d5436e84bd060a505c48c891112420454344831103924c4a004c76f07620ecc1da80092032405c6c0901b203e13fca34934909da07240a181ab0eaa1b7425e891909422452004c76f0ca614740e083af07620ecc1da87d502f640dc8139033205a094418d83c112360724371852f10d621b445780090e310f061d8902d076640cc1d79027076a40dc3b786530a3a07040e183550a5e21bc435886d117222bc00487190e8a1b8c4ef89630d760c640ec893a8013367438485cb0ad60b8c7fe81d7001216242c5887e84a30ebc0bd90270ede194c0e080230ab61fc448989a50392051c1a989ef003221b412887c1115e3fcc0bb83c111911fc60bd80230ab60d1c00c82511fe60c741718ffc8fab0ecc1da92f3269213b40d0874b0fe20d1c3ea47f192260d4c3eac3a111f113961aa834b12250bae11881c1875e0ed425f81c105d6467c21fc49305da1252175c4bf076a07041d787d509260bac33f89e685d707041da83af097e13941d884b7087e255c4f287d50926125417280f90ca60ecc3aa84ed03561c043b5938302f6247417581bd06764baa272c7f113a6070425f84e528e620ea3f8c4c3038212fc3f884c728e6275a3e6c63f0fd507060e084c70f9a) (q (ReplayFast.packedGroup 6 0x241c004817913be15742a8855b0aae0e1406d80bf02864d6c4f2877b137602ec0a48987022204f44904149808a1fba06dc0451376011448380bb13ca0e141ca8045001205e44ef81c107620ed43bd8e09131a358406d89d71e5224820a1c395008a002406d927a827b051c27d8148817f0114004834f01b62482022c0450012132c28883b500120ebc8d44045808a275435188fe808b0594004817903820ebc1da81150cfe011448d81bd017e1edc4358143093203e409e813e828705e40e084f7267e276a05fc00902f20594022891b10964e8c0bc89db0e02070405f813d862e2c1205fc775037a04549dc8d7b087603eca0c8565108222a49224045801204540b28521038204f40a180bf160a0c5c0a087b7123a228c4818147008a1e5a0a1c13d0012050c3db87bb117a212c9d18447240a07043448701039a1ddc18b86bb0d7e087c2b2865f115646fc70c82bd1205050e09e8009022a050c0e6c0191206260c15489e2828719fc0e083af076a0c5c53880f90e5504f60b2800903921dd433f81150a4207040e680f91ce615049dc886f10d6050c18b87b9109a21640a384fb233a4a4400c88f9027a48141a0877f2466019c0d0862f090a1ceca3186dd09ce08c450184a1019623ea118c387071625da0e6c67f075e0ed4395414390de1fd443588e7039a050c3cb80bb1229050e0a1814b122639ec92882c1249e24420e6c3850716006448741798a1237e20b2c00901b714541d783b50cfe24ca05fc1bd038a239a004c009017e24742898009017e247408389e31012279c4f2876b114607041d783b5270626bc24c84cb13b6194c4e980c10dc61a2444088b904621aea060c5210a3e274205fc00913ce00244f28903008a02fc40489e2817f1dac0de853111460ec41d983b5017e276c283934909da050c0d587550dba12f473489d2817f1dac0de853111460ec41da851f0dc6051c0cf8e851106265c34484c0808b02ec4dc40098182011400480bf01b6006447c81c109fe1dbc0e1852f10d61fec28e83a502ca277c46f8981071605e407c80fd039a22cc4d2834d06d24bfc0a283c10c6e08cc0878797017224020e6c359039a26543fc82c105dd07361ac82c905dd05e60e084ff0ede070c297886d0f8221bc3dc83b1076a05dc4d28179027e5034089858a82f30d64011855b063224ec0ec839d073e09340d0943e82ef0d349494165838213fc3b781c30a5e21b43e083af07660ed42838499269213b407c814303421d2c272817881b7070427f876f038614bc43687c1075e0ecc1da9263062e277c979850713564d1c24c40bf838213fc3b781c30a5e21b4457886b10b20e943718147244a02fc07d80fd01b623e41c2835324c6249c38e831704ca238c0a486b5019a478a06dc147038213fc3b781c30a5e21b43e08395003205941a0835906da05dc9d280da82ef23c427f876f0382070c297886d115e1b8c38e8147124e21ac3fd825f25fe23da0b2c1470dc6070427f876f038614bc43688af02ca0d5449382650e3905961ca8019017e03e493f84ff0ede051c0bb80db039a0594128c0b9017625ea0e6c1c109fe1dbc0e1852f10d61fec17782c1059207641b4948082cb070c0e084ff0ede14bc43b851d1fca0d7c0b24177872a006447981c109fe1dbc0e1852f10ee14741c5871f23b63f9408a817682f70ec41da898f1ac226da0bbc3b1076a1ba20a4c1c1038614bc43b851d07620ed48ed8fe5022a269c4cd40bf838213fc3b781c30a5e21b43e08e27003220ec0e084ff0ede070c297886d0f8247841aa8e270032051c371886f0f7202fc0a4817702260c4409f417786be070400f8975017205968ed81150fe105263b784ff028e07040e1852f10da1f0471380190dc602fc0bb886f0f720ec41da82f11ac2052408a80d3027905264ea82a90fd5036e0e081c30a5e21dc28e894d071602e48ed8fe5022a0ffa05fc90503821dbc29788730a3a0ec41da88f30716184c574404580120ebc1da804502922482022c0450f7221bc7394045818200241d783b1076a01146b08165029207243b781c1074a0ebc1da88dd0e32246408a9385027e03e4015849909ee14bc437886b109a22e441b92052746036c35d86bf0b0a012406f865723da1eb440f884110f21e144529419080602fc30a844082cb0c5c00c88f92866239c48782a9123d01160228311119a2632022c1c90ede07041d783b502ca126427b852f10de22e402294450a2624420b2c1c101f2041c09f8113122101160e4876f0a3a07041d283af076a1fd402280db02ca044c345924f23624e5c09f86bb03ae03742b282190b0e011c07c802b23da12643d684f723661f9c43c852f150a05ec4358617278105961d783b51222052608385130931036e31c86550d7501163fa884d0382019c31781c92746011409f81130fe101160e080670c5e07243b7851d075e0ed407c802b093213dc297886b10ee011406d80ff0f5a1f9c0a4816502961fc40bdc68b249e50ac35d4149874a0ecc1da92f30a16244c46e89110292501c9cb404590b213dc01581c107660ed4966816525e6142c489871912224f0435f924f1fca4e5c141858301ba011410c81ed01fe1ecc3ec41658382019c31784cb13a10306060885b07660ed40b28147028a278497989ac82cb07040e489f10eea030427b852f10de) (ReplayFast.packedGroup 6 0x41ca294663822a4eea31ec751035247da317c49b19be124a316c6350c6e398c9ec8dfc859b07c416681db03ba0474140c4490aa107060e08a6f060a1d2c14046178c02181427346158cee199c20140c38986030a2f4c5110b2d08de31b85690e26173432f88a923921f9c11b40bfa796088405f444f81be113a2f3c56d0e2247fc91645b59a6e46e469945b38ade182a2cbcdd11de1162e2de85b70805162627e936e83370f0c37886710efa0ebc0cd8493199a180422d8402849b1dfc9b04093812617a412643cd8f9e0f32228c0df08a1160e2c985710d921b0c9d385e70805157e2da85350b6500260048c388abb0024a27455b8012198a2abc0091c591546004934a8a6300245fe452f80123682295c0090cc9145600486f482af00240ab40578012015a0a7c009029d1426004939289cf002434a44e580124bda266c00915f5130600489b28967002462844a5801219ea23ac009273d1126004924a888f00248e14441801248aa21ec0090dd9107600491ac82470024091402580120092201c0090abd0ffe9588704878f1c442fd407f81ba18dc03f434f83860d3a1e0c1c31a710ed63ba8742876700c41dd43b1842a35e21d7c6f120bd0a9e46782a6874b1dec6ea43998b2e12ca08ec11d108d0e1600492a28097147c025437587123a121b5c30f1acd0d7e0e19290869f1dbc65c410f83ae043a196c76f0f850c56290928085f70d5467642d58d3a0b52175c1bd0c590a661858d56850b15ac2fa4283898e4b0a140c1a3074109460e7931c84670a343a781a523ed08c697283b8844f05141c381bf0a461b943b6940f1196231441e819f10fe12944e541e78a26041c5e241cd86060c043a6883883831d543a683591b2e0cea0bdc7751bad05e62c9822724d5059631b8e970cb9052e9cd841d2409046e36286cb0ecd031679a8f3f0c7e3dba011c29f2711007ea208019a5fa31c45094009801223e401182bd003223c400488f900460af415c81d911d500260e08019003e0024268947912bd0066011829d056a0acc00c88f2804700244828023003223e44c2878105360e7c1b6896a8047241401182b102c9008e48280c50382052c4a18179004627544f1869102360adc9c280190f6e26143f981e6818b03144cc4179928601b448240c582f2250c06282b7120905e6062892d02cb07644b540c5801223e43c0801902ca4a7c41c80c482cb002447c817902ca515a0bcc5c30011059647c80090f021a6417186d2829726c4004414982160bba088c77d2171008e011811111f20c4c00481c104a6007c26881d9126d0446a3c80088047008c1fb82ea8047002408885c30456008c8d18045053223e2022c781073e0b6ca2b402382220114011855b049e0064981830b11ea0ac44a94111822223ac7538928822308341898019161904363ab873a808b0114185810d13320af447a410d829623ec02283130292052c47583b507664bcc480800905920bec0f881e528c206ac086869915060e1418d81c1121223cc48184f90c36044494e88e710d60d8c3f18285066d052e004869902920114189814b28c20b24541810d03560bec0f88947127a1dc41da83b325e624ec1c281c114060ac4485892906c6235a0a5c04506260e5418d814b054a0ac40ec894c82930114189830b001205240b280bb131e24d40f882c905f50596022830b11ea0114189814900120b2417d81f111d50526128871f11e504460e089091cae0592062c699060d03061ae92aa808b23e41ac8ec900130114004891702f20114088800906d6145c23a4045818200244d083b507664bcc0628045070a05ec3ba800903822704a2f8a0328ca23f2062c3b507664bcc022817b0eea00240e0801902922704a2f897d140603144da417b8012270a0bcc0c1001226820b2c3b3076a240497988f682974a7c49782c90f35044600489b50012270c0e08045139e0ed41d980c113424bcc4e084f90286147c3b5886b0dc604440a4887f0c2227220a4c385071620ca0a1c7750a5504f6345830d0d75036e3aa873a8183030409e8009122d030600489c3028626bc06d813d008a00240e08475138213e4060899102920dbc47c414389ee011406d876b0dca0e1c00481c10a1e030408889c3132214740a14149868e0c3444b4143936a052440688830c3625f400c83470285030602280db0ed61b941c3800903820ec41da8d61018204444e189c1029626d40a48801101a220c30d897d00320d1c42f8315065a24dc1169302829321cc29540db81b600244e74143861a217a09ec00901b6273c0b0800928ce002409e81c3138504f63738009136a0444022876b027a25f400c81430c2200244e441438ed61b941c388a7173a1f1440788030cae05dc776828106d104f637283870382186c44188730a5e270a06dd2b501b50446022800907620ed409e40db8012272400489c10012270ca3780db022104f6344868b28b1044600488fc81b7052c375851f070e011400481c1273221ac06d86890221036e06d80448223517443f40db8a3e1a8c0e0939910ee21ac0e583b1076a036c088887f0d0612f408687cb017605ea088c61102f5036e0e0939910d61a2c43f86110c263bd44bd40bfa396361a022c9eb1076006415e890680130114483800912e20ad44f540098012144405f88f906ea1824a4240bf808a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65c269417989ba167c293821902f20fc426986a701c50fc60db81b5035206c41f88e228763034402784df036e06d40d481b109061bac64483b1026e388a375ccfb0dcf04e468c46bf92c2100a237c1d92399119668392311a590f76293852519e6474468a43bb809e108c26f41978d4e4caa0bcc137013d05ae02784df0906065a060c6b71a61013e02781790a51013e06084f702d62f14027817902d611949ec809f0dea04d4040856719ba1afc37383e50dd5013e0bc816b08ca030423793d9013e1bd409a80811cfe341c6fe85650d620b14027416b8dea0eec0bc934305e6027c09a816b05c633ca0b5c3f702d50eee060816b090e05e49a186f50102085c04f8135077633741ee43bb82f24d0c40991b318320fdc1ef8d0c82d71bd40bc8081013e04e406084f70a4e14940b58e670b9e337401980d7103a1ed41dd80fe8deb05e404f80c109ee149c292816b0dea126c2e780d70e091bd60bc809f010205ac70b8cdd1032227c40e87b51026159c1d384dd0e32119471d86f527b237dc0eb8875118218dc0b98d3f11b621e432f8e111c72171c38081dd04e6182a38cc179013e03042388e2101be1c161748179010205ac70b8cdd103a1ed401993f11c211bd60bc809f010205ac70b8cdd1032227c2328e3b27b237dc46086371a7e236c93b8e388ddb0bcc1718dfc8dd720548df88132366137410b85b10d62383c75082f318311b9e0bc808119f634b467986dd8d620b1235fc179013e14a406084f726864eb402786bf19f5013e0bc804f01011b368e78841109115ce8f788130fce15ca35fd3d90d9a1afc40991ef0c751b3609a8cf28d7f1f9c31d85738c6e15cc6b9463b826a34b22b9c56d23de206418893e88317062c019802d19d1062e6c5802b1a0d05e61fa8573031605e409c813b07f233a22b9c52701820f0c27b85250316173c06b8bc51cce366c12d83bb82e60ba4726418b877603041e1818b19be18c42b98e671db215b41dc8819113e197c38a82e71c9915ce1fc863b0776337c318818b02f215cc09d8d2c8c7705e41fc80c1078604ec68345738d6615b4770443f908218ea1ddc0c1078613dc21f4179836e06d40d481b11c461b743738df702f236e41dd86bf1c410eee06083c31c2e1b340c58e3b0ada0ee440991b319be15543af87510daa1b740bc8db900a206c40db81b50352388c2b9852707f2171467d820d16c638d41548d8282f31b9c6fb81b50ebe0c1436e86cd01820f0c70b81b1036e06a471185730ea205e467d802d0776204c420863b1c42062c36a86e9844a4a1a373c6cd01820f0c27b85270a4a474417284928dbb0f8470e46cd9afe0fe40d881b7036a06a4365c6771c451afe24f86bf1ba64f1a317c7510ebe2f722fac1b7036a06a40d885f48ae715c406084f70a9e15cc31746c989ba37b2362c4f91541096e019825a8d7f127c3c641338bbe04ca35ad239001e5062351c10300491a5673093f31bbd119606084f72759100632f853f238d0efe2b38ad08697098c8e3416b878603061a580c102d6149c33984d28183149c2008597036a06dc0d481b11c4610041df816b01821d440d4852508c919ee2dd8402877f030429283be8beb34642fa8d9a8cef04dc09c8cfa8beb04d47114465862e500c56d4401869619cc0b543f1876232221a5c7510eb213dc0b5834b0e6d05ae060816b15e10d2e06084f70eb21d44292816b15e21cec304834b15da2ad4159837115b50d2e060816b15e21824292834b09f62f2464d852527f90d2e3ac875109ee03040b58af10e7618246508bcb06e20acc631416b818214940b58ead15d505ae29284ff09fa3262060c0c105d205aa0cbc6cd24d905ae0b5809f07ea065a0b5c197069600cc015816b0802341a1a5c3f1032e0584232834b02d70fbc0b544658ea2149c3af852523de20743da80ff23da134c06b84650da638841fd81351a290d2e0b085270a4a0d2c3d880ff23da035c2328e6286970fc40cb80c106de0df427b81b103520d2c0c98899083210b41fa8e611cf202042e585630e2229ec63382bd0be910061fb819687e3065c33b87b110320fc420083bb1cfd0fc6019802b1cfe0fc469646778cee058407f8033080239fa33bc5270a4a035c06f84651d89100627b81b103520d2c2138192861318c431a863724d2380a0cbc0c106c60dbc1be84f7036206a41a58193015e065c0db81b50ea2149c3af85250daa165c71182db060a344c20080810612328c64e84f91955100612981b7243e089497882b105362fea1a5c2e70181065e0608525032e0de45e441978182065c1a5837917a10d2e1be80c0832f030427c83791795030627b81a9036214940cb80b10cf603041a58bd109f22f221a5c1b109ee06a40cb8195016219ec060834b080213e453d875125560ac463344018ea2149464f8351253631821a5d2210a4a392420c842d1c8e394c26b8c9f179217cc64d40c1836213dc0d48197016214942008bcb0182106433b8e46818319ec2008ca50eb20d441a5869509ae030462393f326e11a563a885250d29100633d84f7035206c40ca9221032e02c472486a3083210b4200871719491a8e3a8852517b232fc1a88695a53631b2060c1b109ee06a40cb80b117961d44723834b06a2311c0608c628cf713dc0d481b1032e1d643a8842d0e7919de26b8c988ccb) (ReplayFast.packedGroup 6 0x1343e44391a04604d47b0435184a60d448ab8af71ec204ec87f435184a60d4402090ff02763d84111905b07220bb4170915b21920b162b282c4872304e481143518d6e43fa184c5670b0a4f2415785aa843300e49e6420790ea48d461b41b98cda15720dbc4c70eea46c48ef9444836b1a6436941b18dca0d34a0b41a98d2e133c36c419787c60fdc25d4007800e160a08dc0070235062e003872481d7001c0754179800e1b1a0b6c007152105ae003864a828f001c9d34141800e0e42097c0070b21014e0038052825b001c9334117800e338a068c0070881030e00386c2813f001c3b34081800e06e202cc4e70da9013e00387210e521804933840280973e4c1118efe800f01640b580d1036e06d40d481b102f20f8c1fc8e8b010213740258ebb000e33744098815236646fc02793431c46085c92983111831013e04f8ed8800f013c26f80070856356a04fc16b0ace337440e88190f6a227c04f404b81a201640bc83f9010233640b58067009e137c2938525088a136c08b93d91db2366c702803319ba18dc409881d103237043f387b5113e1ac40258d7310ea4dfc08981bd195a081c0a0409f82d600cc07c83b7009e137c292844523da491424b84a680b303441fc808100b2030c24f816b009e137c04f8cdd1032205444f91bf025a136c9a18cd71c4104b604f8529010212fc3a8875f0da204b409c8e3a825b05ac1db84bf1b7604b424b8e30825b4f6409c8df680b3013c26f8059025a10ac6a7412d87c6034202cc16d01a20f8c040805902d6159c0189201102a46fc66b8e1c8187030c096816d025e027c09c8e1e818712fc3a885270ebe030c5ee8c7c825b013c26f8527087210dc0c585970bd2144c09681970432325443588770ff6070c0da85270a361d7c29284c7195e051c7f28c35060a0b041648369189908662638af8832f131c65d412d836a149c28d875f0a4a32d46568cb715ea1b8c3b58147037a0dd46188305037a149c2928cad028e013c28d82c10592312c1c3874906d204b49a6419186a61f1a0c5c191097e03443a885270ebe18bc64881c90316149c648804f09be1d640d481b10a4a194c3398519192e4e849d8876f0dc6317c43688af0e360d041a88347178e311405894152565064625f80d10ea2149c3af8525191e19e40c540c38a4e030c640416b877605ac733817987ee03420b5c16b097e03443a8875f02f2062e1fc86d082f303441fc81788187149c061417982d639fc316808109ba1594357865d115646fc36485b102d639fc04086af0a4e0aec540416b809e137c1dd816b085635220b5c16b000e05b61fc80d082d70eec0b581791ccd05ae1dd818b02d6001c017816c831701f403d869482db013c26f84db0776398c06f80d107ca396c0b5934300a2385c040821703a60eb43c987d90dda30620b5c3fb01a1052e31a928c825f013c20a84de81cb153c2e240d18ec606dc0da87510a4e06a40d8875f01a203940b58e21029604bc36a8e2302da027c11291f705262b3a0b6c1b1036e03940da81a902d6388409786ca82d705ac072804f09be06dc0da81a90362045c23683b082971d7c3a880d101ca388409786d50a4e06c40db81b50352388c5b8816b19f6052c70e83c3036206dc0da81a91c46388471d8e17092e00b461b82e1102610fc6fb414b878a084426c412f81a2039471d863502d633ec02784df0a3612042428e171afe062c2b69231186e037c409881d103246cc42087b5113e04bc228844f01fe197c0a3876b02da0f1426c814b240a08640238411198221446c180b91fc905b602784df01a2039471d816b0c6a120470b856d19f612140c58c371032227c32f8d7f01be20743da80ff1026210422886e324621dac0a3844f025e207c6698e1d07ea02046df84150942387a072c0e502da04d41fa809e81cb039406887510ebe1b540cb81910be9065e06880e502da1d7c3a886d50a4e086c5b84191836a1d440d4875f05c20b9c414416d81a234b40c880810a521ac40b680d11a5a05ac02784df090211b40c58d150c6a11920c8c3f502db1d7c3a880d10daa34b468c86b301ca149c5b881b5035247dc468820f060a151c16082db07ba340424f839718d503960728225036e1d8c149863d08dd03960688081013e0394358863a81cb027c09a808109ba03443af87510da618f40ec820d036a34b42b28191060a33cc2e9863702da03920c8c08101a234b42b284dd041a0b041ee863519de4704455416b8a4e06440b584d30b2e17d20b5c19102d606d43a8852703521d7c29482e105ce0c141d0926d0b2e23447028e4d044a37241798397183d0646068875f0ea21b4c1fa86d482d703443a885270ebe149467d8e3b02d6134c35386d307de385c01681911afe3704318863508c638820c8c2e1061248c20b5c0d1036e06d43a88527035206c43af86d50b2e388a068c19101a20204176816b0be906460cb80d1010215f402784df0a4e06a40d885250b2e0bb417486730a32064405885c32411065e02784df0906123c0cb8cfb0dce33a20cbc04f09be120c24781b7036a06a40d881970763388c33b8d7e832f013c26f848f090604ec2fa41798272385a068c59f013e034402784df02f2108c70b41798b3e027c09a859f013e034402784df0846341a068c0d109ba149c0198567076205e467d86eb042e)) (q (ReplayFast.packedGroup 6 0x43e217ec1491f4628ec0ed8149009608ac1298e450a520a4c02b814d834a10ac0a642c58d620b120ddc4af0d4905661498551034a4df20a4c4d90b860524025825301060e740d2829307fe4da40ac81a3073e1d34183874b0ed206840dd81db06aa0bf40a4825309b24da41ce81bb03420e7c3b4874b0096170c04181a50526068c3a6830707fe076c1aa85bb081e092400d855a881f170c04182930b762bdc29284dd00cb0f84032435582b2094c04b80b30d9e0cf41aa84430a920a6c15a8c1715922fe4607814509fe131c3a94355812e05642f68433081e11942e2835489b3052426c804b25ea0e7c115839d0e9a1d2c3a7878100e206840d181a5060e0a4c0ac83ff07c616742ad82fd85fa157419e85ed0a920a6c15a8c1715922fe460784c7069d156e129822d04aa164426e85250a920a6c15a8c1715922fe47cc8c0e8a930cb414e8311146d1496123852489bb13049ce824889b300f412980b30096098c04486cf02924bd41cf822b073a1da43a6874b0f020ffc0dd81a3067a056404b842b032e103c232829b056a305c5648bf9181e301c1df446582b20cb414e85c50be629221dfc14507810cb65008a5b150e2a3c1968a4486ab0a6c60b8ac90b12302a1a8ca0114b62a1c1a78a8e82b316c40ac829b182e0d54564415994020d5454741498096094c0ac85bb0b864734131825301060a4c064828f011e13040a4811d035e1642184c33d0df61492131c03d2429056651d826304a6012c11581590b220b3431d42fb8a921d540884089811202ca131c1db0096094c51d8261840e0a4c2a881ad051e0954a0e82cf1cf5081e30f84dc82b339149b1404b809615d41128dbd1d924a1a025c15900963e8c6de41598096094c7d183092399012e02582970096056410382531b6a4da41ce839f0cd249cc0d081a50e961d3c3c083550e82370c12a859104c20d54132809b1ec2455c10d86b114320bec50b42619f863f142328629043a1adc358941316f206c45a642558af22172103c04b1b79052610384c080970564129830914760e741cf81a103461d343a5878107fe012c17e859102920954232826522ae1ac48ad425584c609846e5414985c6504c1828dae80970c2451d839f0f020ffc3a5874d0ed20e740d281a103764da40ed81dd044608340ac81e504a617b442e860b26f2157419e85590bba02542598db30416010c00e82d904aa05241e1842909e6012c12b8f25210e0efc841404b841a3f0c0258fbf0b8a24ac7de41499a1e052212ac25504c23be47d086b11f4a0bb409a8f7e86130774111820d02b2079412984d926d20e741cf81a3034a1d343a787810e8221742c883090ab60f6c1f483c306a212ec13285971f8118b613f838305dd0c2613182611e0e3f841848fcf07b60fa41e184bb0b2e3f6a26cc4d902b21644111820d03ca094c325862d0ab7164433b82650ab519de1068fc31f8a012c7de85630c52238401684a1102a16148df8fbf27a60f7c7e0464b84a6098c1308f071fc20c247e7862d87861582184c567005a322440a91bf0c960c2409d862c8c971adc8d7862d9fb60f7c7e945918b22098c1308fb889b307c40fa81dd044608340ac81e5004e094c26e862d018e00242ac84d90b062ef40d7864a88cb11947e1464b8c963eb47a090fd2202034c2b286af21f210941ef90f11c0243ca325c2611f6e3eec77e85650d5e3ecc21283df1f5e3ec431ec02d142118b612981f503e607c40ac84c1040e18ec2ae458389b6182a2aec58304aa09847cb420782320554121415984a600f4103920902b23e8c6bb415982b202cc5d48b0c840f18b412982071f464732103c1dd0c5a10b4111820d007a094c05986cf00360234221842714760e7c9b4839d0e9a1d2c3a78781034617ac1ff84cd0416160431e8207072209642ae420788860bb41038259210e1ac484542079ec2081c8ab463d84aa098c2d890971e5a42b401684a08c5b094c01e85291752109c0f9802501ae02cc7d1816103e210b4080862d0c7643c412d90008c5b094c131862d0c7706bc319c7e10ac118be09d8135207518b6884825b2021183678885f582723d6a0d7c1af056a344a2f4c135203917667a0917b21f1171615a829d13ee29246ff8a408b630ad414e89f706aa29222c8cfad04ca43fa2c1cfad04ae41ca2aecf25026a3fb21a8c351229d156e7b0915721fe081c09a90228a9319cc2a3c77d0e7114a60ac8527810618cc2244243848614960ee86be8a3738d49ef87d8832b06b40d2819489c31d543a586d289bf094c149874f0106170c1cf8dbc89bb1d743a78159010617645e1855b0da513661c985770aba13643054127824e020214cc29914a101be023806e89b7139c06844d98e52051a253c4c7181d12862b38d8c8903159c6c844658d623f1a228c727025d110628a84ec887f172c8fa443990ae1322206c52b00b10fc638b85fa87df17348db43e58a2a13ca1eec0df02e200bc36687ad01fd0eee2b485cb0756135c31a887d0a9220bc8e286b48763055401241a78052069a1d6ce9d18a50706164835903810e8622a840c840f43fc176915b0d620b848648637040e4a3489a4207a1fe0fa409d914e80bf017c02d8080809b15b40188637075203748f78207102620640de923102c61f9c44f8d73058e197c08986e50ed61c7430688af09c2) (q (ReplayFast.packedGroup 6 0xa1c13282591f3e3dfc09b8ef880bb06b40d9838501ee035c12980c7016601749ae8d6507fa11b4078825704ca425c858906f1fee15cc83f40f18a921b1c12d863a80bb094c06380b300ba18341fe405d835a06cc1c280f701ae094c06380b300ba134c24e846101e2095c1329097215a42748588f2d20fe35ac05fc6b1017d03c628c854901e2128412c825b1f4902d60d78741035a06cc07b828f03ca0e4c02582530532133c3f080b507021a8408884db250610f40b584e90bd502d616b833f0dfa118a026c04b016a0dbc02642b3a21e44247a8863d2249031626886d6809b094c02580b506b249540ed86cf05d2077429382db05ce04c4062822b052606941d191f70e9a0fdc1f681b3056609940258341086a0f8c0cb84f70b8a40ec8ca90e31daa3b448b2804d22ed0ace0d982b3032e1712159cfc91f663e547ee8fa71fb235ac36e40c584a6012c0ed86cf05ce04c411180c5024f1a541438265024d0a1e3178f1502723dd2127d3951be5049e34a80f3a4863bdc09c8f0281e33e3409a8f06818b0fa40f981f50446094c02580b506b249540ed86cf05d2077416d82e70262083406286a707461e049e181a103461b4c2738693048a130407b93070eaa118c27984f707b203c40798265056604d47bd8f3d1efa3da42b284de81e7149436340f181aa3b940718dc10c6e37d407940e39e86440c88491071f5e00ac6f440c583ba07d4071824508060244010828703e6088c129804b016a0d640ed86cf05d2149c1b882db05ce20fc098820d072603c4093849909ee141c062412782d6115c1cd812681e3094c92a86cf09a610d428c851508be4e3a071c28703e607d41118253009602d41ac925503b61b3c17481dd0a4e0dc416d82e7107e04c4106839306661304127855901e210d49c784f70a32031626583d9280203cc0dd80c50d861b1c09a82651ef90316292826501c604d401780c524623da2071d04301c640a2292c525026a3bec2b98f008a4b3e2c0718f84837706ec36382650d6a3df48bc852523351b1e7e88f091fc614947ea46c39e2e40c48158525208906ee35881bb0d86099435a857321d51b0e7e685731f5106ee7c58265208503ce025834101aa3b942a482651c6642ec884804d221d03c607880f3010203dc1cd81bb013d1afe25f83fc8d6b45cc358916e8d431df414c41af8dae06bc34ac67704ca103a33bd2431df90986772864b04ca0982325cfb30d5e3eda2a4cfaf1f6e3bf47d885259ad618f2159cf15208640bc4bc902881ab3e041329010816b012c16682e904a6077429381db05b60b9c098854904460cc42a88293016a06cc07b864b0a4a019c1298bbd035e158422c846d01aa0acc13284c72235192e12983f7178a15822a4c2530c6608ac0f282cd0533094c14c8bbc84c34e5488d4207a5ea0952098c253085a081c41f826100960b9c2bc820d05b6076ca19837106b2149c174822b04aa1d040f981a50746109409844a18d421b0c35f864a885f12842a49241026e095c77e4131836606b41c280f701ae094c9bc813126ba3594923846d085e18ec12d81351e12095c797425b826a19dc12d8f0104ae3c9a12dc25b0ae605c477d46779e0a095c795463b8c76192c07186b51ff1192e7fa82571f1518ee7c282571fdd038e2b286b10f4a14f431b80e31e1910be250863b0d2a10bc893864a885f3ebc12b9074826306cc0d6838501ee035c12993790bda012c1a0860d07fa12fc2698429093a118433b86c7026a04c421786c3062230bc6148cf7184d10be2178f790ae63ce2217cf6722d2457c2178fca8d8f012c1a086a10d8629541888257185e30a45668c1b07811b0e6518cab09fe2bba35fca550d621ad612b8f8e8d433e2412b8ff28cef1274250863b0d2a19dc7dd825721011a5683e82571f6d19de2b2864b1e863ebc881842f8052034c217464b8066480412d81711f6246bc77e463ba0f6095c7da460d80ba187c3068139151604d47b285731e6d18363068ff104ae3e1a30fc5490c1b3a8c15a8a79098e29d22a4d07904ae3eca250cf8104ae3faa103c253040e098601c822304c1081e0ed804b05b608ac0fa8253040e10b417385790c1a1d040d681a503660e1407b861f0942152230fc33f06ca176a306c25300960ba411581f5040e0b9c12a87350c0312849d685608bd31a8434e84028b8b2d8c15a8a7c89bb145426cc15709e5035602583410566131c0e48e731c124dcc43881150f56035453142998532137490582b38eb60acc26c45b1812203aa2c8c42b093116266538aed1942059c64d455da83a0a3a2adc5df080515261c08429032514961fb86d689bf18dc3d244dd949a0ad461044d9856a2992158c3f717890a66025834105620acc14c44af81ee0e12256ca5124162a1a250c3930e5a1804302816b080501760d681b3070a12b402e447d843e1282221c60d072304ec2f4434995be0d24620435586aa0e448ac86b322990e4635886b722a10bf695480fe829b0e4487f414985c211f2025c04b04a60524586404b809605340acc39d073e0694988414d9b7a05260a48fa30096094c0ed814d05fa170c041815923990bf60a681db03ba05247d1804b04a628ec293815982b204042a8414d84a60bf42e1808303b605247d1804b239a137c0a68550881f40447a8813722350d5688090fd0d5e) (ReplayFast.packedGroup 6 0x2c4c1858b0e825b009c096426382ae13ba130cb6d153909660d580950839095e37e8206845f30945ae411f823e117a103c4f309ea11b492e41678a96154c52e81e2828f1fb4a1541338a961554340412f87aa0092063c4c7100d020e2a593fa809b4efc105404b825e020c129804b009a031c2288dbd052e1e048fb81a50e820dc4a13412f8106094c025804d018e36f42b7812e810701341fc8082825f0dc442e4083809a012c129822505ce04bc2dd85c301060a3c8e68167026610bc25f8261009504ce129804b009a47341ff80c705ce15bc1a0809708660ba401e842106de0d641b8825703060f9412c84bf0ed62f1416f8588825f031c02582e7009a094c2b7832310ba04cc103872d0e6a1c9c51d812f0b86020c300413186320c44505412782262fb49cb40f381e619da048c0910c55031e0988147018e094c025804d024e05ae3c0921f23ee0d640228015034a4a5c97c414784a6020c0988127018e01340258575243e0d6400a8cdb250e09ba098c253018e35da093c253161a031e02685c3018d03c611788bc818f094c02580f1009a2bdc11280c702620b9c1fa812682630dbc13140c7809a094c57b804b05ce03c40638147024d031e129804d00960b9c04182250526031c1478333019206cc1988393007a098c15982db06c60df408e80f7111604c43c1816b0aa61a949ae856081e301349fa80f082cf0ffc12991cd00960c440b3812506de171412b40f184ca094c8e680f12742012c1738127097e095a132c253239a03c402685bf2742094c8e6878100960ba49ff86c104ae023425f86d51d961d742f584e681e303c412991cd00960b9c09384bf04c30dbc12bc253239a012c1ac837104ae099412c8253239a012c1a0836f06b2095c14e85f3065a0a6c1ae8145159103c61ff80f1028f0fd402640f1809a089412991cd009603c401e826081e3094c8e6804b05ce0b6c07881cd0622059a02ec14700b911868fe8db288a33a3c3968d77071a114222fc459096d114674784512511103e6038c1087372d2c3728b7c870315d4904435d981e305c1e08ac8867f1dd43b58cc68567089472284c0855f1d743a786d4850f1bdc37d852e816b1bdc19f40718eaa17ac2f4404d809a02d402583f707010136026825300e22c32130c6cf01160d741244071816a013451d83ff00e2012c143822305d20b6c0e6816706220fdc1304287809a02d451d804b04460ba416d82e7039a02d402683ff00ce059c1fb842b26fe2f141578ca080e3012c0388371050d01c605a804b07ee0e0402683ff04a6012c21480b507c610b41fb829700e2509c9bc8a3b0bda0dbc1ac82570b8a30b40b3820b0622507417382e9178a187a157c2b514e90a7614e8a5b05362fe214ec2b5053a28e20b3d29902cd096675c82b5053a292205ac28700960dbc05a41bb8996126a05ac28700960dc405a41b59fb21ac47ee416794a20a6c5f840b5809a0a5c1068167050e012c1ac82db05ce08ac17481b5008a47f40fb81f907fe171412b85ed04ca0f6405a83e901e6098205ac1bb016906d60268297050e08ac0f2804b06b2059c1298db31b5e0acc0da825907d20e04157425980960a1c026829706b208340b383fd097e095c13282590ac63e6c7ce863d1df10ace0268297050e08ac6d9804b06b217b421286bf04af012c1a08257065a0a6c6078c1715920d3c5fc425780960d0415a829d13ee292451c834f148506d60da88b51fc106d612b82652159059e143804b06de0a1c159804b009a0a5c17481b5084e10ac12993ff011a0084041803d045607dc0fc8097071a0d041b8835905b60b9c0ee91fd09ba491c269849908d605ac3b482df065a0a6c0b341b58f0206d20b3cc0f1592302c0b38c148567094c025804d050e0a5c174836f27fe08ac00d81e504160acc157c2af07fd0b7e15a829d148611940e189f685671e0495342af855e12b414d8c0f24162fc2157c2b5053a290c9058a36855b086c1078f1c850f013451d413181061e0c04f40f1a4820964207404d84a604c4078804d050e020a026c131009a49cc147404d81e204c4143813104a6020c3a081a503660134078804b23ee1d347754299a6f2509c326405b80b60822026c13101e20134143c3a3034a0a343a085950c3a1854962404d84a6012c026813101e2020c147874103ca46ac02d83710412370c9bc82ad05ce0ba41b7828704a601046e18299016a096412b8dca855b04c412980830e820134147805b0412152c9044287855a0abc2564131809603c414381310f02515c16f81b482630a1c078822d009a012c1298dc306e20dbc33482531b6a04c415682af25c20bac43587fb03824bfc52d428781e2013414382b300960e0617486d68567134430c4287845a094c6e1828705320ab415792e1076a294214cc04b04a6370c1b88131826219a4025834104a636d4175886b0ff60d6497f9377056a2832143c36f0095096e1858a0a835f0c2c5a24131942e0ad45bc40f1809a36f2071d30527450356347869f080502d606a85491dca038c132856d056501760b58498809b094c02680b500ba0774a198527059a0a3c0f2829904a618ca05ac2230a520a3a02ec04d02620834025825305ce0b6c0ee81db0a4e0ba4166828f0e8207d40d280c7070a02cc05a83710746094c06380b301e20fa402e40f18d2a)))) (q (q (ReplayFast.packedGroup 6 0x48a3b0d03f0ebf05bc7ef475b9eda3ce47ae8f2b0f9a3daa130c26116d11d663a680d4852b0cc419b8449052911962d484648eab004c9f640d58eaa1d7406a475394f630141548ca88ea328741a68a0c8e8f1d543ae876101a90eb61d6827e8e872bb456282a3153913d600b80212452078a12bc51509e905760ae9411059e095a39ec6b30d6e3f8a39cca6b09fe27f2395c5cd0b964212103c2070a311ca606991e28e4b3d040698fac8e4710f439c471f8436083c78d471da80a17ea38cc0171a7905b60b6933a86930d243c746e7a3e63eca210c4210dcd046e391811a8e0b41a489487152241096e12d8a0e850b0a1491646fb942e27cc50e829b14191be65078a172886287237bca330deb28bc5258a208ddb00c4740425983660962362caa706222a5a142d21305091a8627e8cbc8d2f13fc362442186261082117cad3098e2b5c3504215807e4b8a00ec01d02bd06be1178313035d05ae15a8a1a822f012c0b58697022e1b5c33c8b16822f1a5c08b816b042a51340f180130dae01041fe92bf0b36506c92346978d2e012c58f8b1d022e05ac503939910d620dc02083fd078a272c58a469782d6045c02592d10d2e0aec18c8a328d2f0c645f3411782d6012c34b82210dae19e49918b170082506c1fe811723563b7234bc16b0096088436b87810cf21a5c36c422180964b6c29382bb04411bae10e8f728d974c241d046978d2e4c8a0b5d21f002a15d43658b0d1aee05ac76446cb99b603949438b0d1aee111c769815884431b2c51742178bd20c1a10ad1e9042a088478e4215842e08547b942218442085483146e794360c5c50746dd8b26496236ac6d523560ff20afc01b02be017a36ad1fd1b4d1b462f483028d9f159c2b591248d9b00b40198f0e852b06b414a46a390321abc21c410982121a8a365c4c71465192e3258fba8d93130c50a46c7884a3d42361cf4d0e223d4219cc7812555090619c833b04820ec2350c6a118860d3463d46c199660ec419b454f8ab2153a35fc1731f151a561bd86948d6b2aec0a28bac8d432b5c57046958c124d9a347c15709e9079e33c81e680e31d7403843499c560c3c5d2434386860d24964466f8e2a465a334c62922c918ee13481588c5b1df4369462b8c120c7c0c546198efa1cea300c2c9244514a63008a771942249461544a79fae05bc81c43ff89ca07343a682db073d06be0d7822e84cb3e645a341fd847a07f20dbc69908e9045e3348264806f0fdc01b40758e2e05d49c540559b8a0c6468e4037806e0fe402a866f0f020e8ca3c8e07247e045c0d2805785262c3202ac037036e00e41fc806707fe14c493980750c5e015402b836d073e05643b4874d0b12065c183863b288e18649bf862a80af0c7c02b8b0c836f00dc1f18067036e0db41cf803924e61d343a783ff0a621c342a884e5094d06de0258e5d0a4e30b496781b71b8500de316803707f20c7c337875d0a52019c6f7942f24e60154317830711a231a431d45298c5a0fe4337875d00720f8c1ff8def0e1a14a2316c0390c5919de30a82ae8cd30c4c1878b968cc70aec532464da8a2183615d860c8c7b19cc39f463b96824dfc5bc41b7809606da319c68b022631d208fce5d023e2ffa22dcb0d06da008a0dbc2bb0b5228bc0db8a2081cb1554072444188b611022a5cb3906162d4a01bc037264a51e42a5462d87fe14c402b80228c334b0492b92e88c1b0ae4532454b84da00e42a5454f8a9e182a2a6c60d152500de1fc83e30a9a4c941b6839d034606841cf874f0e961d341b992f50a620ffc2f680670c3200dc01c857924e609542a884e5067a162431684bd09a6165c31785bb288e4dfc59d462fa64e4b4a30cc3e30a9a4c941b6839d034606841cf874f0e961d341b992f50a620ffc2f68067007249cc12a855109ca167419e858907ee10940cb8557085219b42498445094e18642dd944726fe150459e44a78b12129c5b845898b1215ca315c61f0261183658e8b2305362c42217d30f0c1a1c54217461f85522c921a8ca0106a20d3452d4619a61e10bc30687150b8b171415182bb149118368c9821320cd180615182bb1479171654782a1182d0ac621482b08b772a945c08b7905362d322c4c58905460aec5234589982a0a8454644a7894e0a8c15d8a4326fe28da253d4310542129a2b9cb3116fd154e224829283fb07f4201454d80722bcc2a5d273257a008a2a4c5e909c914a6573852914f914c600b926e8a5f3ad42cd8d648a530aec5b845279d0e2f9a292c8bb0f2a34ca027c605009d13a62618662827b1ddc09e44638eee118a26fc54d0a61136e02593d6857f012c15f43318dee0cc225bc26b0d810cfe3b9833e8743070c90d43998df20e8212ac26d04a901860308398825b079409642278176089a250c56d0f491266016941e88cb1dcc3a340d987120362231c4c528a9117e3b98ee288a30d3499e443388e20e0a18fc04b063d10be83082132315108618c8a6887ff005491b42038c92080a1aec41d06090d4e7b8821f23150d3e7ae821f22a50cce82782111e950cc61688338865b378498c87d286473d3410f911e85bf43f410f8f4085670acc5848353068a2d42159caa915322a6a14ec1230971035606a809e85370d341a742038c8e03da041c2050106080a14bc7570e7904160808105004909be67f91ba84cb) (ReplayFast.packedGroup 6 0xec43c1809f004607fc13682e303be08fc13186fe87633b0433c83238bda0e741cf874b09da06842bb825304da0b8c0ef941304b211941a883230e4a0b7c41489f286a316243e4835106321a5c40443518eb6086c37d81350f1d0c8e232839f0e9613b4235832309ba1a841a8849086470c8c7da80d30df508fe19b823f076108be2718b71045e0b7a271d0f90dce1f52248c7b1154d11f67b880d31fad025604a847d09a212442e18ec9055e09b41e1842909361f1c01f875100451246062847d83b23b2400f446b9e623c8c7a487cd1e8d119e214841709dd103627384d109c616dc206442fa296450c7e0913b07ba4072204c5c30dad053e0a780f6833713440cd43d5842650d20f3c4d103cd08de12e823687a71a7c1e9428b8bc60a2a1d4c3a908110f363b7868c86130ea41e6414989220522121c2430611066e286819a875b131476741658ada0592113c02d08f908061ea80d5006e045c04ac42d04da109430386030c120f5406a85ed082e119c1ce839f08ca3e8c0d0874d0e960cf4100803f05c2096404a87cf0b2e1d4c3a185890a522d7c5b5826116922d9c37d8227165502561ea820101aa00dc20b84671f460e740d0839f0e960cf421484f3034a02540d184650c1217b424987c70ece0424222846b08ae039420787c90b1210bc1aa85bb0df61eeca23834d198a15045fa420188ce0e740d0839f0e960cf406a83d5006e105c0d280950e9a068c7d18465085218242f68bc505de08041d684b90e8603cc2cb92850b12034c29487ac88cf03541ea80370c0e10a4233803f05c2008c3f586d501d9119e0ef864e88af489c2a243ad88ce2b0c1d6412382461d9a1eac42508ae07641ea804b26d209542328a29179a0aa45c543d58af210a40ec80d508ae2f143e3849325ea0e7c1ce854f04aa182c2ed874d0342068c0d285dd09e611ac25d83d5021210b404a445783b2158421480d503b21f1c22b84928d7f369c115445783b615e48e686bf070a089493981f503e6002422b92468d431a845818b0b09f22bfa35fc31f239a0a4c14785510aba06b49b582548bd32efc69d8be888cb0e7c8c8839c86a30ffc3c8415f873e0e743a581a11bb9035606a883908520fdc1fa8417085a057c1a8820d042a36d41a7c34f250a087c3e186bf1f850d4625f8351161a4bd402585ed04aa1534220c1c105310d4602585790bda4bd41cf81db073a09542ed93790e9a06840d28309012a13cc41e84b302ba20dc37b835108822e341548be08883012c55c829b234e0c445ca435197c60a6c5d8415f885a105c25f85ed0c120764136839f073a1da43a6874b0e9e06840d181a51bba02543a0815f0f9216243e2820107fe0d4418c84650ec21d8a1ffc2a105761e4c148c3b517e108060ef83ff08ea2c64100855682bf076430484bf0bda1bec2dd82a90f92512c54a829b164d05760258b93146a0aa45f440d587be057406a8d76824706ac0d9812281ab077c13686030c12057493b85791072074421484170c9e0b8412c8023072603b406a839302061fc41c2855508820cc40af829084b317a412c464f85de008c07a93ad003d03d607a864f0fe116c60868bc289bb20a40ba81731f0107e6149855d035a497a0aec15d03b215820fbcba3057a2e5a0aec1db0af2076420b83f507ee10a4265883903a208ac0f2802702ba040c0fb810d239a07cc16683850e8216c401241f78af2153c12a87f12399057626582ef275a03d48e8864f02ba0b640fb81f909b920e6a1988391076158241ed3790a9e002241dd43303b2007c41cc42d176920de5558b9915791a8635084ff09f6330a419c04b15560aa455e4829a00243ec0b88fac81d303a425e425984b20c12406cab1157a0af44fa480996f60c4459f47f394522edc15e8bcc8d3b28bc5f082bd17710a2e14593568243155434e81208fe30e143aec4490e8113969b281fb0eba13923f7c2a914ad1d1e3a687468fd74a1c07284468fd317a426647e387c630b225ad123222e1abc88f43d387a612d23ead08913f6297c1a28a0481ab49d408580e901a91b0619886c10402100a30dcce518f22e0205ac447051a06b405a4017802e0b62113c61b044d03563c184d301aa12f20abc15704ad1efe11d87be8f9f2964639829c881f103c53e82a916c51f262e28b3317020aa450e42d7888e0b5c3df440f881e301c60440f181e21d8a3e3cccb09351f163d289f7054628023e1c17102ea40823cdc1cb261a35ec43788b90f2a1a2c3cd445d888e11743dfc38505191a863508cc88f4b0aec3d247bb9546150454f4761838614ca1a7c34f250a087c3b047b1952e482c55147ad941a287414d8a168f572e0c5bd84ff154d17fe8d581330d02134c1c185ff0c8612f230fc61f16811e9656482a115491e6e61982a917dd1e563ba86ba8f270aec1508c0e8ec7290c54386130ec51e464ff83b513f11e3e78980d31f111e1600584988eab1abc32d408181021d52297c52f0f091e260ec801e85672b541598ce5057627ea3c2c4470aaa35923bdc60d18ad1dc60ec80228ecf49f422b8556895f0a340d681b3095d03b61478447051a1d743ab838501da42a23a8c3850e811af603e849881e303c435e459d8c26220a086c74f0219061e3a7859c81b71d3406d41818ea227ca040c187030202023b1ca4f142e22845444123812a)) (q (ReplayFast.packedGroup 6 0x144482581d307560634177818f21d206241b7837d06c600f40c183410882083404890ef217a383457b805321da012c18f91cd0ac618a42c392f11c8a0b34147896917d22eec5d78ba30366053c11682410e0e0ca417c830d088a171c401864101c106361d5809121de0b9c0c690cb21d21cfc38b9433009617a21d5c3ab088342f404890ef007a487c8768251843a09421d5c4b720e200f404480b3012243bc1d5886921960cdc12e81a9063e2ea48e692f5045e057421584ff21d10eae07c82ef012243bc25b803d0166023486c83ab20e20754025831f03522ea48e6835906e20574220862921da0894215904b21d209f427e85248883012c5188baf26162f82048c091085a3eaa048c04b0882009c04890bd09b2432c1cb852f01a63cfc1118081094e4732297ca250e124bd4a198d5489b3009c220809120e242f443484d90a2304d479f44d98bda088c825808104fa473450f835906e20dbc4198b8702ba0dfc5c64441804e08541778d7706e2002206dca0f06e64bd438481808123012c136857910ba0244434837d0e6a06a40b890e8812310a4865826d0af2217485e804b0122177c04b8e0d21d216c406d8175035246941bb87e90ba6160c2dc8110812309b42ef857915e6085400a82ef0232024473d860a844f18a42b1804b044e14ec681434f8a764fba14cc5ed0e2e1cfc5d942518096320a004cb0d1aee09442208e8f009650cc0d48429085a4de42a78037042a15e412a834f00120a6416d81a503662562220c3a3034a15e441e425987ea045a128c04b164635dc2208b110dca281c2f68b1d09b2072c0d481cf04a24b9c1a0839c84a310a4216825906de094226cc04b16460dfc58e444189b2110458644d98a9e4de42ad857706b2129e764820086ff1b941a6944886cb00cc0188f8e866b4f9c21a42d783b200da102c77d0b7216fc391412f8e1a0814097429586fe02c49ba82ed0a5d090644582408517076446842418122064a0fcd2e5240106ae03e886083173cf479987131e7d05560af804b146503560cc84a703510206040831f0ab902d61fa822a810315e404082db06ca095405a4081810200fc2bc80d5052a0bbc42e866b089207e206ac08103b600e401f8579022e055417182d1088e217419a861901a905561c9815505a2112422385df10ba062c28886170eb2134a0aac29505de1cbc42e40818af20e4c16b81550e9e1d5c2248bc3051619ac16883650e7639ec12085110356020417741558af20b5c2a8815509b239ec12a42198432045a0d4c31f1b6a150455f81a90d324ccc41b41a9957a27d455681a9057a2ac20d4cdb50a822afc2e18abb157a1664560876f039214743c081a9156e130c34891e510d64b64557938d1565150655d8db50a82292c55645419b6a2af44fa82bd156220fc41945338996045a274c1150b761dbc26381c90a6621bc4269205117215046d6843b09d21aa403585651c32037c6f345bb898e01b418c932e85fb18dc06e82fc8b334bd440645958812155e01b81168a8f102408b45098a12151a075c1d101d50a5e3a78296855b155c5518b7d16de115415645578aae13fc27d8b7308aa2dda2abca9f1552115434b45318e2e17f2297c517033112be2578c1d22e913b62768be084cb2a6c1328b5c8a5334a4269450da1be42948c78237231913be28b873e89db38245dd44e38e9a1942253c4e32722129a271d01d1f8205c48a544d980420b3c08c44d783ae0eee2c283ba895f16142c690628933135c2da44918ad61262235cf590d5a3d52162d0fb218a415c8aa82c522a5119e3398605087b10f430c44598e8e12f222bcd6b08ae45c42b4916e88af158c2b29172885f19a48b14331a3a60cc21ffc56919e10f5e35b88c2876315943aa43318662100a1a8c62120a507160e381c514c90c8e6b78b22855b13f427f8b74853b2d3459382a91419096658d8b1d09f22c8a117cabb17ca0d345d64213a26645c48689095046e45ba102c02108b20a720c3c31f262e47320afc04b1bca2f9a0a7c025029e02ca090c29301920482091c04b1be10486120855c812b2e4c5558b8705362e32013c2750c120254a3c81d9004e007a078d4790045025621281d9012a009c09992890aee0e0c17681df05c609b409180f1004612bca128457285e0ff2078c12304da02542bb80270d020cc432181d902664a241c182ed04ee0b8c301865304a617b41b9839d08ca00dc0d081a30242081421484670972105c2cb80f1064610bc109858928960d443cd81808247048c13680950aee009c0ec838305da077c13b82e30c06008c257841704b217fa091c0950aee009c340864307060e7426981a31a51009e0ec8429082e10b41e18027012a19b433c857704da0bb40ef84950246057c3f584490ea214bc29883fc82bf105c216802703be09b41e18429012a0bb424a81230c0615dc17182590cda155c01b81df012a0b8c1368ec1004e19e432985ed045e167c913802301e30e7c1ce815f0e960684279840f0f9203c437d8187289503c62c482ad07fe03c2117c3fd07ae166c11f83b111a208ba1d8c39f0e961364207862f28961f2437d81878d2e11f2013c42d03b202541ef83f50cda15dc0138557030e0e7c0118255088d061e3a68186804f0254241867907ee0fd42458471097e19b40f280270c06155c20b85950b32) (q (ReplayFast.packedGroup 6 0x24e1fc904504463fa42c39013041a021c02580eb208e158c3148d85110a223c44491b30fca48443e99035012609ec0f5830b057d03ae111825501024bd48e640ad884a411a043c08707da40aa044c4132069021e02583f9208a159c04390470c5202241b2826b1ff2342444991c923660f549398fe881130fe48228087208e18a42b3804b2402340c40b85cd0b9648447fc90350bf609a48128717082a4102043c3f9208a159c025826d04ea09dc7fc90251f1e01ec430817508524102042c3f507f23c5c038d03d0276404a030c015011a055a02dc1990351014e0d9830500b500ee01d8071010a1c64030810b09a2021c038808526760234737803b00c249d438c810b090a098c244807705c20b9c04484b7066e0bb4100935907ea0f7c02980ad2266455c89c90871ebe44fc86391470e56075401683a8815b02b46b583b91026473c08080ed01d64302080d08b2292450471e9154815b44dc895912f226a42fc89684d72261014e02980ad021a075c080814b211a4244849908f0776425a0a5c31d046e150c8b54101a13245b48b9831d0e2e2b62056cd6b0772040440980eb2392210405690a321560b7484f40ad863a02b48c0917d04ba0a62056c04b2475014e1098d6b0772014c4098819239e227c05690af22fe462469940ad8c6e06bc389866e80a702b4029410d80a642d486786b10d4103ae1dc8819113e18dc075865e82030ee440b921100a603b486e906b21ae097438991d881db0ee440c889f0c6a4914075c4a1048102b686d8f3b21ce43ac31a82d4810f0fdc030c071010a4cec046803b011212dc17082e705da02b4080806115ee088c3de8e4508560cdc1009359239a0e741cf81a30e9a1d2c0cb84f30296012c207822f17be1432030c071010a0bb40808409015a03b403882ed0856124c04282e705c204040ee933b010e00ec04484b71cde0a04086846503a205b403083fd044a1172030c061096203ac9528302821b01c404282e705da0b8408080ed096e025c07c842b085a04340c283e10316090402591cd03520e741cf81cd03461d34246817f097605f4207850c83171cfc0ae418585c203b4038808502020434115417f835213fc246414b86aa1a84162410d844a0ff423086be8203493408b40ed878602b6038808514b24cea026cdb300990216038808528664732042c071030a0a040bf810105c20b9c01d808501560092042c05f09521f442a8407183b20784170808504d609dc01d8419015a01c2053d1d30d82262a042c2e105da09ac13b8273010a50cca3c92f50e1211941cf874f012e1f24053842b0481029e2c480a706321b141a6829c814f162401b80a70d6603b40c786dd0e3d03b6362829d077e512a053c5891ec6086c362829d289604340d8408585c200dc176826b04ee09cc01d80f9016203b40538771235608fc159861b010a052c8ad8f630276086ca148ed70c520fd48ac414b807603e40a5818b0c6e096c7ae813b229649d421382de84b74a2c3888f610436096c0359231084e44d20c5d0c90e2243120a5d28b01f213dc2188de305be062c85f814b21810b7e9458da305be096c76b854b057a1db4291861101762cdc5a38a9b07120bd417b86e524ca0c8422842df84360c3c2354085a16641cc12090ff0b9a075c7a090f30862107c6f190f121ea43dc016808507510a5e30f8a0a844f00b4113423f847e03240e940d1a6360a5c068407180e20d7216ac02d0bcd0a061c9838d08de008a120c705220243ec38890fe840b03740fec173256d06be2b6865e821b0c6425f8b71098e2b0c40440ed814e35dc0f0802305c20b9c01f82ed01f2137c07686d1045a08e40fe88d1035e0abc2a88101020604320fec01f004635dc0f082ed007e03b411c920d014e00dc17082e7020e040c159855105023d04392904d0e1e084437c86c9142d06be0118d7703c20bb401f80ed0472029c11682e109be1b4417380f911a206bc268810c835f008c176803f020215441fa92c4821b06bc01b8da305661c7c12d82611dae0af454d8451168d029e0118d77052a0784176803f05ce0b84053801f03c20b84173803f020615443a884a504da08f40ff873f0e46100c23c84e2814f11240869249014d074e99088d2831f0b7c0c6c21d04363d7a0c4c6350cb9060e339850905f5053e10282fa81b711cc93040918a76136a029c0db0122434c0a78f3f00a63eac85e80d304360f0c50940918306014c7d5814f1e7e024487790bd01a6086c5804183829e3cfc06d80430092011c86a904b2356166c8fe83d882bf07840ef823b05aa07f20a7c03701b7014c7d581d901b62bdc79f80d3044a42f40a7813510d1053e02590bd21960e5c5128ec9039a1bda06dc04b03b2014c7d5809121de42f487686291462034c79f822301b6432c1cb8bbb1d9205640e68be102be03865258ba281b7014c7d5809121de43b40ec8629009628c40698f3f10d242f409c83f721c9014e01e809121de42f402981d903c209ac139907121960bbc1cb80f901b6412c076820f04fa2ca41b992f50e121f2414e8a9525ae1c5c3a440db812243bc029826b20e2173413990cb217a0e5c0ec825324e63cfc10d80e101b60aa421390d30ad617e2070d07104a6106486c88bb0fbe206c21388e121a5014e85e8441031a3ffc02982230a21014e0c68fff217a) (ReplayFast.packedGroup 6 0xe4c1ae83a9186e3ba440983f9103e0f3a05fc39306ba14841ed83eb07da3a647748d270aca02fc71b438d86ba148c290851d071a0f6c1f583e907da0f641e686af0992214c42a881f239e21946b88db70a020f521e6c5230a423a4c6908049079620944118867105e36dc28083cc87b33a241ec8ecc87ab3a0c20d8e8c879b108c2098ea8871b0f341fa838c879b0d742b483d504a6148c29083e71ce200c41df922d10563a4c40988171d5e207c90883c90a7623641e643e7876a0d74290851d07ce34141f183f71cb239946b886af07e50f9e1f3931f1cb10f9e1ef840087ab0e4c1ea83e707d20fd41ef83f71cee3964738931f1a090f9e1ea839306ba0f9c76a8e7707b60fac74c8ee91ae21594357881f110a361c106804087cf0f54291852107ce0ffc20483eb07da3a4c69080490796208c4178db708263aba204ce7107f23414200ce65027638521ffc3db07c239c21f3c3e707b60e321f3c35d07aa0f9c35785230a4214741ff8e590992214c8e78db708263a0a1ffc3e70d5e148428e8d7107e710e441243e79cca0f6c1f68e8907b34c7c68b43d587aa0ed61df835d00620e4c1ec83b51d310f662b6882b006248b44098819103e219c6b88e83082a140474643d5877e00c41c983d507ea0fdc7498ee91a4248b42fb838087ab0edc1c643cf8702349a1c6c5230a3e1474642838d27d50efe1ae856d105600c41c983e107be30dc1df88191dd23abc4338501079b105476d43bf86ba15b44158031072630dc1d488191daa3a944338501082a3b1a1d4c5210a3a0ea21ddc51f0a3a34444188d1a876b30dc1d5c5f71ae10ea63518c3686bb0d7477983938a461474025802717810e3674d8c7e86bb0d741c683e31a550e361ae83931d6e104c73e822707190e4e2e5804b072639f42138d6d27ca01f441a91cf0f52224c0d384db07e634aa1c9c04b06ba4f941b291cf0c52204c77788e107ce34aa1c8c04b0e510d969f291b902f90d761ae8e9e86c7158c10e920286bb0d746958363103e204c1f68e7d06ca0ef46b6436586ba34ac01d807106ca204c40f83639ae20d8a1b2c03324590d76291852100920f2c40f881311c20d941ae8d6c86cb148c29080490796207c4098823105e00a46db8eb7245a0d921c6c3e11ddd0e06291852127b50d962098e7c86c70fe4777435d884e39f2088c61702210cde2b5878516010cb6601804b171628f415d81d916550ca61858b9a85eb0d84a2d428183ea0bd2068c28101a1046e140811a803b0a0400e4321850218aa02ec28100b9017e140805e82f30a040bc40c38502030a04fc281013d05460a89412800f0a041448006863b146420f868e86070f3c6678c9f09fe326217dc2c10ca60be607c82ee85ef13fc0e18c9523f24c5217ad3bd0aa5013e140804e85bf088c04042dd838e477216ac61d0ced029e135827303be078416480a6841f086c1078f0a858b06f48ea4283898a209a00ac01505050afe927813d0582194c17742b1862e30fa141c0210f7d09d63438c22832313fc0c8407f898e0e8443788b90c2621cc43584ff0a3a1dcc18887f90d16044c90591b1278246d413a82830b0e1694370807e8533037495b421d841a00dc10e41d58e26075210ec299043a3c7c1078edc843b087476e429984363b72148c267238d05b60b6901505220fac810429182da405414884271f050a4614c8f110522408c2b1804b02da40540148413047e406214cc16d07da40520b6c2b1204250dc15890210522408c31482991e220f8c80b858507ee40742b58815237e05b42d5821d0d5e475a158c29907f23c4214cc29120460a64113902085330fd480e813b200107ae02381ea8523109480a90010096009c2168f8300620a44788821b01a6024c81083f507210a4657b83e307ee4c948109017203a08342c280c084fb3c840b64275871616720e9c239066e06b40e9406587f20192125c2250701092612587af049109be345879484c7135425142359aea19820e6cadf056e28020cfc5c70469058e116827880f300cc1d3863701ba07341de92b70e161c0c4098819037a058c3f3889f1ae636549e2811325fe1a2c3ff88010ffa1fd40cf889105fe01e42e481e882ff05fc32d425d8096075a12dc4232265094613385cb00fa471c98c80a48483484426d423f8c52034c196422f845e05cc0b88fc2845f1d7c8a942139eb63ddc3898f7483d70844580418b831607ac1518a43076a28da0f5ca51076a2a1a0c5c79305420aec0c541d78e2615a420041d5839a14fc1ff41cd8ad2197c95683bc838b0c741f7418b85222cba0c2c4670c7905fe29e85ac821b19cc086417d8ad61f4a0b6c5671c31055e0e481c4829f14741e6411f897e047a0a5c20d0f49049e188812680eb099c03a410d86f6053a080c5c10cf502b626e88291f6a05bc80640898456045a043c1a917a213fc5e540858cea16f40624071810e02140384087810e3c5a042c3f71e2e02248158085208e0fd41139044810b021482280871e2e404c10d804b011240ac2168f8f01a6024e2b3810081130fac0498089084e3e3a044d045015a18a42b180d30052012c196808882031e146c140ed8ad609ba049c3ed1e2d021e01c83f9208a021c04992e3208e09448094093810e0c7c02582231fd2024c7fc828f04fa2e3c02583f9208a18a482382b11715))))) (q (q (q (ReplayFast.packedGroup 6 0x41ba40ab80024eba054c0012781023e0009336811b00043cb408b80021f2a02fc0011121011e000887e8017145c1be931b00be022c571800b052a145c1be931b1506011c99993cf001a19f472a84cd0dde17ac04680af0965022e006867300960ddc14a85d301522ffc047805f0a2e0df4023870105da065405580bf252e038c11180d7239a1d0444585c701ce0f7c0778f43220e4424045910281df1b3436793f721fe40440fe912081cf43e480591052236445c8f381fc81c713040f991cc817f4bc48e640a9801a1bcc0a8408f884e017a045c4db25f6317202fc51713da0032023c37d17ad010e0478118806b017c104400d801a0df47278111040100361be84ef06fa15bc10085b70a2e10f2005c0ab0209001626381c9000a002c437933f09ee003451a8377035213ec5148a2d0de20932006d33f09ee0e8427c8a29035228b40a9866480171a2c18881130eea131c3dc87f511724e1417f91b11d7a019c0f2859f0456281a002c68b0622044c3ba84c703922894002800b0f721fd445c82dd027e493c17f813d23623af4023802b0c6e159432f879d1161002e51284c710de0e92002c311098e498c51481a9020e001451684f9112e4a741a0886f0fea22e415f40058622131c93181a91452054c285800b09e22bf400284451456038c94e400b8dfa288c1a3888c800b131c93181a90a16054c2788afd088a28ac23193a30e2a316442840038096069a000c00307c202fc0008193084e39641c98e9905d20ea47218d8f00860012001c0bf05d2000c00683911c7e385400580e71cd605cc01a8231106a012c1c98397100a0d5c9fc40358722002c09a8e14800700d4001808b1c4a0ea409a8d98811700d400083a907be363c09a8e1a80871c5c1d54035832600d41d484191b4a3abc0198393079a3ba201ac1930006010c20c8ea5006a05a2021c00107ee0f7c6854035809618a41b2400d8006064c2138e648017002c0c94003801a000c09b813919f100361f18001000604e470d400b87520032002c42b1d19000e00083a91b1e0f8c1d48ce7027635f2000c001000a000c1e7400580020e3400283c5032602fc2918521006a002c0fc8ebf1b4a191c23f926101de30b400183b507960f246e780430b020094105808b0ea202a418f41f99ae2000e1dd80028017000c000838d001607e47664169885a3b52005c003000207e409c8e2e800700041c88e7107a235c2000c391000208c4416882102d100060c984190726000440f88130016208c41785230a3e000c29b840480175024759400183261064291851f0a420e041e583c90016000429a92011026473c20383f91a210e361c8838d077e34141c083d1904620bc118c193085a10641188e76877f0e341c88193085a106473b8e5f27ca20b44108d7107f639c21c6c38d0777208c40f882f10260eec1c983d127ca0efa1e8c0bf05da36a21dfc0bf077e0bb46c943bf8832064a1ddc5230a3e4ae429b856b080a0e4c0c984191d650e46213819281cf10ac0c9400581ce210c41080050326109c0b4cd7107a239c2073c00527ba039c0c980bf02d20b942138dfa82d3064c006c4271b110016291851f0a4205a4226844b000a00320b4c5230a42210c8e2882110320f241e5853502d10e361fb83f5079d003600685390d720f2a0c9c51f0a3a148c64285230a3a064c2838c7e83274fac1d48193076e148c28e83bf18fe132c24a434b973e35820c9c34b07520e441c685230a3e1474642815314da143c0c98c87039e0af462d438d9b12148c28e8ae5017e05bc0b885230a3a39ac71f8733191610a473b8c8714da0e3415e8bc106da316a1c8c3a908460e4405f82e903310e461a58523084a104c21183bb00520f541ec81711dbe0e4475443d98a46147457243d58776104c6c993e1105a20841c083db1b1d0eee1dd83ed19cd0eee211841307da0eea1e8c38107f234121e7cd71070234821a5c34b1a5e0ea617680be81cf18fc073845286bb159c900434b86ba0ea41a543ab8a3e1474019856b25d90ea61d48d4d075607e46a343ab8a460fb46708425082636fc6b48d53104620bc9f243a987be0d766ac83a91a8e0d746b181f91a9a04dc1f18ce086bb35641fc835c87530fb41aec13719c10d2e1fa8d6283f30eac66e40bf83f202fc1c9834b1ad20d7421184131aba218c6a9434b884e07e2118d3e51cbd07e61a583a9046200b41e8803b06960ea4118802d07a20d741ec813707aa07e420c83df079d07e61c9835d1d1a07e474c43d987260d746cf81f91b510ea61a580bf07260ea41ae4231869602fc1c9835d04620ea66a38e771cd6218c20c8e5e84630f9c1a58231075200ec6cf43a987260d2c76f8033079a0f62118c39306ba08c401981f91a4e0fcc1ae803303f20e4c1d483fe846308c41f343ff87ee3b52118c393046200ec6d443f387f23ba2118c35d0ada08c21f3c35d0ada0d2c05f83931ad23574118c2310a010f6620c8ea883f315b40fc43d5870217dc8f743d186ba15b405f83931ad235740fcc1f90a010f3e1c98ed51b323a9401983cda8164f921a5c0bf07260d7421584151ad2351c6a985cb27ca473c409889323de34bc173834b1a810efe291851d27d6115463f43b58a4614841e8438d8be6026c54340bf87260e3405f8e7700620efc74c83cd1daa0fd41da8ee8879b) (ReplayFast.packedGroup 6 0x2a9415e89f2822328345a382bd169903ae14b83110b11039e275843481a31df430b809e819f0dec0c140cd819e21e205fc04b03ee2882051c04b0d39016e07c84f702e2016a04ec6d7040101d630b8321022216e40c2406983f6057a024c1ad070a080c034402d80ea00b47a58505009200e4a164075809200b47a585050072078c03a80eb00ea481c216802d1e9601d4212910500922bdc10e9119209e3ecc04e827d2439027602480750102012c4279433035210a4073911680eb00b47a5804915ee413c88c8587223601d46349105013a08742408fb2813b012c01d84190082444c0198e90809300b47a583f9004e446c63480491f66109c1398419085609ac01d910521f241dc88b80410e2e00cc1424049804e446c0168f4b00921f6a03ac02d07da3d2a024c03104a648b440b921100ea05f40249113082a445a049c2ed008101d62f6802d1e960fe463440498062094c9168e81102e173490890790bf609a438b90f8805b0124016842d223500b603a9105005a012c02480932232019c2b59201102e484404e8117241e09cc83c90f90b9a14c42159116813b01d4882802d0ad6480440b9211009601240499119041a08948278eb107c210648859113087e146a03ac09307d64462024c04b0092446c01380932232012488d8fb30052019c37380bf0a0a10a420b91172226039c03e81a9013a002c3d0885d0b66472483c9207033d0126049911900ce012437383eb220a024c88c80bf03d6413a024c093223201241f0910a8093019c2f6811920f209a402480750846019c3738fb3019a01f490b4049823241e4134804900ce1b9c2f68fb30126446428283eb220a03342b58b01118e01f419982b9103a444c37485930f52105476480d10146445c30681610e71046603386e71f66024c88c807b07d603367d984912209024e049911b019a0f6c1139104819b024c88d859f00ce442c1fe931f23e1024e0338425220a024c12982771f661b9c066409380ce045c025820d084a44142168fb30dce024a073c17102ea010417390f8819f1a1436f86550ed6011c45b40bf844a03ba048c77d075d00ae017802b1dfd01c607386dc80df0a1c0bc406985a60bba020c04100d2108c8014069808201a4214901080d30104034842b1f0101a6037900f0082012c20a90070b9601a2037c03100820fe4787806f07ea045c129922d103a1ea406984151bc2401a037c3f91e1e08947f380d303d501a601886291d0101060348f81008201bc1f58413200e4044025900f07da158c7878029047d01be212804180d23e048018071017e3c3c06980cf201e01041128082808301a47c0804b00e202fc7879003082e401c03e81a70f461e1c06980311fce01040374071a0064044048820d0ad601a47c080310096480440e88170f52484403883f90aea0fd478780410dd2034c00493e3053e007c7f58007178901c6806804b201e18a41e385fb00e21c5c17490008123400c808856b00d23e040189201102a205c8df92110232403c31480910b5d04661fc83e11e1e00348024083804e0012034d00d084e400c21690110232012c0028419200e172c0418f0f0d9a01a472887172001020e57b8223010504662b58253083202c480385cb096e09cc7f590010e2e0fbc0e285b527ee126418d8ffb09aa1b34804827f23a20fdc3f140cf8096033610f8092817f02fc2129002817f009c002802715ee403c1118fe70b0e009c106856707c640142168f81006202fc0758fea817f01448de93d10fb1020e80783e3200a16141f690032022020c7c0804b0c520d8c444921102fa10648034083a01e16141de8815237e0d8a034c2e900e20b6c7fd86370bce10ac8064005809635dc0028009163a01a46bb800500121e04041831f009602fc58783a328ae3b240a08b0d034a073c1608341065e1d040d48b11045a0c9a05fc1131aee0014004804b25ea3b2436d83871aee0014004804b16460724041877900d24e840d483a1028a0c8c1a68a0710d64b74066808c80d300dc25f8116800b012c0028a07163a072c0418dc30ee62c346bb831f04424e6443587fb00d24bd40e0943316462c442a681a9070e1b941a6819d0c4605140478683008d01a6041804b000a281c58e8221273221bc45c87f510ee21ac0e58dc30ee62c3413d8b0f07121a2c1a4817b236a4dfc9cb924f022618942d08069019e07b49dd8047017e022c3eb8325028d00160418b0d04f6370c6bb804b057628bc26382bb009604640028a208233012c477877325ea0704a198a35144635540d48145074206c414d83c110d6195432b8623015209d47cc408380962c7c022c04b146235dc0048dc3063201b40224057811a175a022c0371b86012c5f087750eca2f542998bcc8083083c78782111fcd0026004820d006e1e0494d83a328f201140d081a5073e4bd418f811706b20ba426884cf00ae010418f929701061b4c27087410d2612dc27a9255040e10d2004c20d006e002401382588013083401b8781004e045c18f8009073e185c08d862c820b0de413c40ef95ee045a073c1fb036d01d63738fb32236445c03a90f880f328cc5108005145d00360698c548017002c14a83771aed002e006800b0e5e1cc4176842d0331002e006867f00150006000807881c700041a840d98002499206bc0011fc902fe00080d8815f)) (q (ReplayFast.packedGroup 6 0x29424f844f247a18e402f4059812601640138f5080b30fac04d85ed00b1024e0568f51000a0fd40168093044a3c6402585c307d60f847a18f451cba15ac95c849d04e1016602c8434813710b47a88f430ad610ac7a682e905da0b8c7a08041040a3cc202ccefd08263d0c2b585710bda105402c8cd51026210404d859324f2191c3248f491e62354426a83348137104c7a1856b1dfa10547a68cd51032219c409881f00b217b478c809b07ea0f8419a802d1e8a13543c684c30a05026e77e81710125016620c8efd006215ac2f68f2300b208d478c40598ae2164c04d8403013a191402c409d863e0ba413c409b8bca178402cc0c302a5015e02b805928f22f2a02cc059056a002202bc057011351e4002405780b200249d087811b560224154832d1d9220fc1a0837106b20ad45d5805717a102263c08dab0279016602594791451015e3728145192a012ca2482f71f3221ac436895b12ba2e6c2f785f118de1fec3e088af029e1f749d9860f058621f2004c173008602746328a7700da015c0448ca90012329c02c8aed1942026c329815e80af02246548009194e05cc021805915da29dc4e28c2b013a31940e08c49069a05143728057192647f4160832b100221cc0b54057828a0e1c18c806d0ed606fc3448115098a384c5a19271075a015c3db85a30b4e195405b80bb0ff602a418485d125fd00260b98009008505ce0ec80da82d70bac6504059a866016204dcca714ee27144e38ca11d46026c1758c4910de07041ac87b918561fe418882c505820be206ac68b06221e5204ec2b714ed022604492f518c902261ca8059803e012c0ec8bcc8013002400f404d809a0e74173805880c72ec45f5837f17c50166026839d05d201642148bc4809b009c2ab804d00c6009c2ab822905ce01ce176809c80c7009c2ab804d00e6073c0d181a125ea01641e18429178a12542bb864726f2202c1f282e91d920e7c3a6806300421c64025812f01a9018e1e181970b9d016601392f500b2343c1748ec880b3009c2ab804d0b2a012c5ff82010bda0b7c0b9404da5ea009c21280590af210a4216885d02d605ec5e28495015a0ff404486bf00c60ba4a0d84b108ca01320bdc05905ce0bb4100416b804e50cc025808717fe11f451440598af23b2402c860305d2151a02cc16b015a01620b5c78102d501663c0805882eb074c0ec82b2827b012c0d440ad885a0ba41fa82ed004e10a4056804b01a902b61fc8199009606a4056813b2509029e1bc80048087010c5b5409b837e0e848fc809a80872de409e813f098e2de40ba8b8102f60e8443687c110de22e43dc80a7027a04fc3b78a190396250449f809b169a07041ac8b410d161fe4188804305f61aea053cb7902f605d45c08005004e3254011800500962d640bd813d02ea2e045bc8941127e21dc984880f169a3bb417a80a70f3d05ee0bd8004827b04f45ac817da8f2036a09ec0db027a05ee55281218a2602c4090413d872a036c129817517022de44a0893f0322008c09e8f91169904f61ca80db027a3b5a0bac695000905ce025800b239a4bd4a19835902ba06a404a928f06fe1e620b4d1a117f20a9452d40d98dca03620a8c74d02d1050e95c881d0f5205bc052800f256d038631480db8096002a068c6d7027d024622185d880cf165c016404386220b12005cbe1008606a4a198bbb0016019c1858ba280cf02445f3804303520014a19831f00cd024602181a928662eec18b800a808728c45e68005008601bc2934043979a024427f84fb17d22f6c0688bbb0086002a068c09109fe4bd45f4409181220d040688bbb1d9202440688bbb17ce0d044b48967073a0e7c9b481a10e9a1d2c5f486cb175e29bc19d8ba305821fe2068c397001502460e1800512d2259c0488be7028621b443b87c1101e05445dd92f517d2026c5d781c101c102465e6800500df170c3f040678d324ccc8e640438a0e0c7c378804317ce034404840438de20e54002830d1746473433f81870c024d0498180430e6d002e0338395001606a427d8bdb09fe2fa45e684f70336149c276802d02ea05cc26593b710f6036c020400b979a002c5f484f917b60aac658800b17d205840028101146201bc5f384d1005a48fc2618afd17a901be74384e91c1600b2033c067179a149c25f86790b29019e1ca8897000a0d040ba80671746262c0f891cc80cf225c94e886f0f7200b43fa8175000a0c7c16e8a4b00ce2f9c037822b03ca4eac2678bd482eb0e541a18baf00160d1c5f4416b89ce1b6204dc4ff0d96026c98a40cf83c2033c94340eba8f203aa0b4cc8d006d04be72e812f17fd017e457805e82c74e54127802c82bf0c44319405b812e016a009c01309c903b601880ec812319c404841538aea1ba20a8c1c7056101161068044828f159c73a4141855a0982071c62701c503b612f80ec80c3006c0304085810a103209fcb7b028204fc553814717061eac0a88b4f16b62dfc50d86e5028a0d3496f8c0d012e17b47cc836d02c505462b9835b16b5051e5bf814702d62c820a3ceab1bdd05062bf8b20827f2dfc50d935106e637ba09ec2c906c2074a090c3791d81046e88686af222101d69bc885d0661013e02782550235013e8e6831f007e01d4172866b0e42013c0904075800a01d4100411b863e012c01f91cd0ea2040c3f941199536) (q (ReplayFast.packedGroup 6 0x442128f608023005400186290096158c0078f55002e3bfc21184131eba3d5c7a0818f0fa6226c44c88950f4e227c8df802b1ec60bb4008402b8ac61ac4388817e802305b4942802b19d5003e00b80150006159c7a0800f006600443588f630916120c238816d250a3d6406f92b68023012c00b8eff006200540018567031e013c0088f61077a3a041a788148023009c008404f8022012c00b8eff0062005400185670c523d8413684171e4a3d5c03d85d519aa204c40e91c9159500ce0088f41002e3bfc018801500063d6c35b835d102a46fc019855f002a000c3148072806700540c7400f8066012c00a80030ace005c77f805b05c205b40279285256e003c430404f802a000c20a8f57009e337202dcf330066012c7a080171dfe00c402d8f6305da05b406e8065103a1ed407f9285009e10547ab404f802e3bfc03e8075009d019600a80030ace005c66a8efe80b7005c77f80150006159c35892bb278900ce7a0803302da0bb400a80031ec61ac40b680171dfe00c41708db11e6500ce0b0804b002a000c2b380171dfe03e40cc841503563d5a008c04b1e820054001803302da01940088f630d622f3c02d833902462edc00282cd0651016e51480171dfe016c7ae8015000606a404c8429082a33747b08f5700eb172c4098817239e4844205826319a10046019816d00ca012c1718f3301ba01d425f80171dfe016c5e58a29039614b44ad8f41006200540018567074e33f40959201256e207404c80ab016e004203ac0330121019600b8eff009600cc0b6805b1eba3d0403284830be9019600b8eff009600cc0b6805b1eba3d0401880150006159c7b186b108523d841de8819113e19740c4853d1eb211b47ad8117041a0302027c4291ec100ce0198f61002a038400140339e82005400182ed1ec61ac4025857905c217b402792f528663b2403a80630351005e00b80331e4a173400a8003007605b42138f5519ba090440b40339e8200ec0b680150006109c25b842b085a3d540b08f5d1ec2159c14c8f3305c63d8c3588711258d005e2168f60802b0fd400b80ef03be02047a08575012e0a9c00a859302a60fac7aa82d50066156411e87f10e821b740d9806480671a9c20186150c623d8c6e092cb006605b200ac0ef012e077c2ba801509be152405980cd0b1e19da066c5510122040c00f40b3851603ba04bc575073a3b240d181a5250e1fdc66d821705261c7c075401787ea3d6c040822503b2076c025809702b23b2400b8e5d05c647f40104097863e3c6c7a0884f0aa2047404880bf05c20bcc79940819e82012c0408f6300160764021871f07d60fd40a98f550d4e024418782e102ca3cca040c2ed07ea0242039c0271ec100ce01d8efe8053012c0058081109d00362f780cc800743f4006816d027200a489980730ad600340b68033000608bc14c90c7026a3d7c0a782e322b1000e014913300663f0c0398ddb0f5200cc7e18415227e01f400183f71ebd00ce215915300e600a4899800d02da00cc91688172422204c8e78419227e025c2b580b322b2040408590871c7a34cc8a384d508e2314c23490c70e320a64129838e80e700348ab8429085a05b41178fc3082e00a48998811001a05b40149133227e00cc3d4804b19d500a61f68f5f001a04d40b6400d80e6003406891571ebe00ec7e18029041a012c069813d22a6057c89f8413066e44ca0afc03b1f86172c6f087a9113a0bb446c9158827b00ec7e1825b1ebe034c025856b082a1af489f40d180e63d7c01d8fc3084a44cc20b913f00fa000c3d4881d027900360af915700e63d7c01d82ed1f86059c06883e907be44cc006913882cf01cc0c6415f804e0852039c03702be455c1fb807282bf088c82c803b1f8608341f6913307c60ef489c82e1102601442c690c7236650ea0a7d0fd029e057c0b6414f87da44cc0598031029e0fdc0b382e1218d059e3298355255e4f120afc3f7027304e48a6414f8ada15a4899842522ad04f61dc856d05da4562068c35501a1042e25b810182c20b8c14c90c681673f0c01d816d0ada47bc40b9211020101de00780770f1602ca080c04b085610642169153227e39048ab40f38c1e308a074c3bd118e3bf2072c4d524b61a5c27d8aa88187086c37540ad821631cc07484d2814b18a4021409d80f64cb46374065859629ca030c16917e61fbc0b48c40802f3b240a9839f073a05643a681a3002e19640a9830700960086005928f02aa1bd41548a4b1709005e1ce81a5034606841cf874b1d92054c0ac82ef002e0b3c19e82d10042336c12381db00ca0092010c5750202059c201401785de3b240a9839f0e9a0e740d1830702b209247648153073e1d341ce81a3060e0bbc00b81db04fe1d2c0ac8fa326d22bdc2ba802105b215542a7809d084e4ffc737806107ea12e424b8597065a0c741818c3c813b012c1fa84b91cba0272010cec902a60e7c3a6839d03460c1c177801703b605647d1936915ee008438c820100960fd4097809d82ba0554079821301a61bd200bc57501ca005c0f1409b84660a3a049c1370081017e22c84d280b3024c1298cf50ca60fac7a1809b1dfa00c41fa802d00b213dc21484151ea23d1c2b5807d0b960f841de886127ee3a047a28813103a0584380876d239e21043d48db7247210dc26a86e30a32123c23b80411e92) (ReplayFast.packedGroup 6 0xb348e6400f9f46003a01ec2bd008500d69ea8009806a1a54004403583b200241e1803504e601141358017006a002401e803b03c203d42c8404580760bba01ac0370162002433c82e30afa09ac13982770076005c02287eb0069016620e8300808b005c23281748013076413582730011006608c81cd05760ae44fe40098012005c232801880631454278841b04ad00be0328e28801f3b241cf874d015900060008f430d8e00047a1805d00e201040008f43008a3d1c0078f4907ba00c2007c0011e86003c7a980591e9e11ec039400f808a3d1c0388041005e17b40008f430ad2094400784231e9a1b0c0b882fd010101c60008f4300e201d41708f3080eb00047a182ed1ea618dc03a83eb1e9d01d60008f4308460fa401682ed1ea617b436185cb00763bf41d888ad24220b9c148800e80bb109c77e40458002104c7a1403188463d32000c00100463d42000c04500620002022c03b000100c6173800f0ad603a440b9211000200c403f888705da3d4a018c56b01d2205c9088efd00ba3d4c1338819113e075a000c3b7000201dc77e803100ea003c134804b00fe001402286ed044a14ec0a38f4e80ef0edc03b4075800201047a1856b1dfa0ef40b78267102e2184908807d00fe3d1c1f88074800300047a9805d80b201ea000c0411e8633d402e800f00ee3bf4018822d0002020616d8f3080bb01047a1805d1dfa01de7a186cd0082020478c807b00b23d4c8f7804b1026207440c88170f6a227c908807703ae003a03bc0591ea600f42b583a704e6036c16d8f3100ee18dc0f485ef035d02060208f4301023d4c8f78819102e227c908825d001e09cc12580e11e9d02067a186cd08560ba47a6800f009601fc38b871c80f73d3c10e822b014900c67a18efd1e4615ac0188c6f0fbe206c074403180f63d4c02c8f4f1dfa3c8c7a180310c5203b2018cf231dfa097c7a185cd00620aa4740407b9e4601ec040804080f73bf4791807b0b9a097c7a191ef0dda4cc440991c9055231ba040c2e105ce3cc411b800e80ff18a47a78225000e054a03ac4151e9901ce314800880e3104c7a3406f806e003a019c4ff245e21b445787c110d61fec43b876f070e503c1b48145262a1b947cc80990e3618dc0878033011a02dc04e406580ca0dec1b8806789a21582032c0230305006e2bd815a8027006c0094063800e37ba02fc281080500062b4800080bb099c0ea405b830e0012029c04b144d0136325873d036900a625a83d723321acc8c5402380460f0c011804d0cfe009c0118083009a014c100831f0e5a1cd439382e7013e01740dd92f50052473409682cd0d490136041802700a601345de91cd0146292c16680be809b016c0258027286606a402684bf0016020c02985ed251e0574010829b0382288c154809480b7008c013937900a6016c1ac8e6d040206940dc405b8046020c029804b004e20fc03c9433035206f402684cb097e002c18f85ed00c6157419f81e500b6017c5e98bc1175a1ad45838115017618441c380d880bf012c14d920b1729016e0258be524162e9a029c08300de008a024d20b017d008e013804b001600142b08a291796015c1548bcf065a20fc5258b9a802f014c00b82a10091005e029845b000e001402d8065027e23a4011839506e60e7402f944b0086336c4f981a300fe005c14b4065853e014c151805b0b3e116c003800506e601945438589140250c427f8319018e00b43448009099629fa02dc0070b12019c380805b00a6116c002807111d2283c021839f06e60e74a25874d0e9627cc0d182eb00fe21ac14b87fb14de0c1414e818105824ed2038c0670ed6014c22d800505460a7c1b98a871402072401b943105d6063c437834d06d6296c0e08a5080cf016c22d800500be0a7c032d3690b89017e50e8eab141d016e1ca802280a7014c02d87931485016e003858900a6062c029802300b64bd42e2405b88b600dc02d8053057601b40078023000a07041b98bf9069a052a02dc023000a0dcc0298023000a016c75585c480b727dc0e480070b12131c0298319148a16a43ba802305d613fc437886b100e0dac3fd87450d1228dc51f81c123fa28e41608145069a0caa029cb2d1412001422d8007027e008c739886b0ff6013c30f92f503820e7c1b9839d0f920a743a68a9503461b940a2834d266a0caa027ce7310de22e43fa84c70eea0c44089924f04de0bec9dd40498552010a003c00501e2001c33c804e806b000c0c780a5029900762879352800f001c04480c5003d001e0029479000e079c00f40078092164c002803500d249ac0f0823d09ce001c201826d019e0a24134826b047251e4159804f010a13440e8874b01220524170801c809f0014a3c801e8093001401a823d0b16001401a82690476077ca3c866700b60a4c0d980c90092042400f4035800a078401a82e905b6013c02d828e809f16dc027869300a61d0402dc3f5055d013e224875d0dba1a640294035800a0784013803503be09e4027805b08922ea4038405b800a077c01a94790ab2199c17782d30ea21d3c042801e809f0a3422381b3009100d6173803b004e09e200ed3a90b2600d400e804f1d96162c34984aa809f05e424280e680670e2c05c808a805703945bb869716e9005e0f08153042d005626980668023121c2bd815b1a3e017a007c00f1eaa)))) (q (q (ReplayFast.packedGroup 6 0x1c03a8063002e087415c821f042201b43bb8035128a2944034810500ba0dec00380750c360064931877a802f09ec00b402180be0082042c2f5004101a6034802081071194010408182b2008203fc243004101f6166802080f70e14010407384f64732038c551004101be41f802080cf0914010406183fe0082029c1f50041013611e8020808708ec010402f805e010201bc075003200dc15c834514b500ae05c80bd0141008e68f838308b1005610e8007802e0054015800700460182003c02b002a51e409f802b000e00541b6837300a500ae0038015009606a41b78007002a012c7d181a880270d6c0104007809a001c0158341143a012c591804316fa008c00a82a9004251e402e813f03be08ec0278b45073e004c3a6847480570134003806716a205141c3804b1646058400a802b06da01ba015c02b04c101be026800700ce2d440a28387008628745be877925ae48bc96f835f10d601fc037402b8786010c50e8b7d0ef24b5c0158b650176348c5b9814109963a6c1cc91eb07a62d1429580d7027e21dc7394067809a001c0258b2300e20052003d2d7002a010c0038a1700ce01ec506807186b6005a033c04b140d001e00292d7004600540268043000e005c154813f06b6019c27f807b00d6018459a4067802e001c09f804316c2184405d835b07360d6c5a5814500861db496b8023015e2cfc030c36d00ba01a40ac405980721f8200ac01500ea01340218007006e193404084210df100560268007002a186a029caa3009e2a5a026d2f5008601d400282bd0d2a284a017c02d026e0192010c061010600bc1ac804d00a60084764808480a70134030806700b2014c60040679d9201c4026c07d00990186033807280a7008c00b810d010d00be029802f182600bc3bf804b011500be03880170b8600bc029804b28f22e4a029c04b00a601841b98b8c80c3073c1d1802080a7014c56381a928f20082029c053004201f45c6405380a601843c08089011736ac5c640898f0236ac1a6894b129200cc50f4061981e05f4010405380a6021c5fb405397f20184a3c8052810f01c4042c07300ce020e03e805880cf0af4033407382e6005a038c07d25ea00840258b9280430084033c07d0096287a02cc04b1711008600b846f2866008403e883280ab0d340194021802e11bc02581cb0e02005c03e8155001600844a582eb098e0704435886d170e02543e088af00e501360258b8c807b056400b40398b86001a01ac13b01250076021800f86320132000c029097e003c00080b50009000601182e105ce00a401f80f903b200d40038017047600e402c807500c6234401e80370002084450b804f1415003e01182e105ce0bb401f84bf01f2079400e81d903c200d400b823b047a01a48d5803d28660e7c007927509c604240ff8402807b055c03a8063024e00dc50582b914a100de15b803c803b079425f80f9000a00740ab91cd059a02fc09380671779007600281dd063e012c17082e705da00fca19839f1d920e7493a874d0e96138c0d081a3060a0cec010805f03e6119412281090a51005600a801d014e015403180370002008c0028075002e01c4041834702220ae415b82110959020e03a8725111a1934543401d8162001200ac00500aa048400a834b003a47f202ac07500aa0af4210401d98a60de4170801c8103131c0314075800e020c5308081057601d2041c0750102018c33185a902ae131c18c82bb0876298c265802c810331dc5338075063201b4032407580ea2d5a03fc0cb0252023203acd3500ea04845aa40759a6a01d4011805d00fe08b41328d350d2a2d5203fcd350472005a03ac3610086283c0e5807f12622d1c1bd837916ba2a6c1bf8c9510d621b43e088af055201ce27f85f100e63e6403a82f6806705143b684ff006501fe003813e80932ef402480a2807704c401d407d83b2005a03dcc9510da22bc3e0886b0ff613fc372834d06d205dc91e82c101f2194c1b682ee806700cc07d835e80ef00a411540758d0e1a14611406b80d6482a019d22f10da1f040e5803301fa05da039c7fb0ef24c543728369281e02a41a68f9908be48f431b80f280d71a2c1c4922f10da22bc43788b90fea1ee44358779098e0c44927944526aa03548d8863701ba01ac2d284110fb21f5c3d9889f0fda03fc32f82c701c6503a038c36704720172032c02900010176004827880a3001c90c801680530b5c014404d861e30ea01dc30f14a500e631d809a805300a41fb821915ee0ba401c803b0fc23b242b0403b80ba2ef201cc6a700520fdc10c82e900ba011401684c7014500a61fb802305ae2bdc36b806502c600dc106822301c20f8c01491cd008a09ec016811b05064142014caf704461b5c1f68039005201c40b180e10dae0144026842b0076126a038c31f0096047c72e8551024a0082028c04b00160834257842f22ea418c1d9805100e100a657b86d702c6012c00580e1044608341f68bff095e10bc8ba906300a200a402683bd00e3204c8d981ed03de09ec17880208053012c215802925ea50cc043406585ae00141fb82d715ee1b5c111804b001628cc0328be325ea2faca1981a9192a0aa44358b910ff6026c0ac822d06b24bfc5d8406587ee0b5c57b86d71779000e7db8143000501760258223073a05641cf81a302a20082022c04b0ba6) (ReplayFast.packedGroup 5 0x6c02440078016000c025803125ea001c004c035004600a2003c003009600c4a19804d00220e740d0802f00de020c040822d044a014c03f800f0012013c7cc8006801f012c007834d004d0046001834106b200bc03783f50006012ca19804d0062003c004801b000f012c00340098006012c0189433009a132c00d800b009600540f2876d0022004c02480090dca0c5430880168037012c00584ff00d600e400e801b00a900c6001805900ad00be154800a8047292c154806f0061007e01784c70091003e025800b003e008c0138033001d002e025800a809f004402780388007000c0024001800201e2028c001025d002e000800a800b0004002402180020082026c00103510126000848c808b00046aa404380022ffa020c0011cb900fe00088ee807b0004476403b800228d201cc001172900de0008a2e806b00045f2403180022e9a014c00117d5009e0008bb0804b00045194023800225ba00fc00112d900760008950803700044a740198002288a00bc0011781004e0008ba0802300045d6400f80022f8a004c00117a5001e0008bca800700040018009000e01cc18f800f005e158401f810300f601c402d9296801f0004022400987ea000a003c03900070004003807703ca000c03e8048800f01640008560800701cc000c0010072000c1b6815303b200f2001c1d9000200e40a981df03c2000c0288017003e040c03d400383b2001c03a800106260fd4017400180520064a3c81d9000e087400b800700320db4001808300020e741cf806903461d348d584bb001e0aec53e80c30059000e00c83730052076400c836d073a068c00a802700ba51e4755800303c2004400984d3003646ac004802305dd006e00c802706da017400a801700d1002600c9479004e0db402e80150026134c004839f0e9a0e740d191ab097a09fc00b8084802715141fe92bf1a8a01a2008c019000e07841b6839f0e9a0e740d181a1002a51e4755800300260b8c0998383060a00c48d5851906060044011859706a5004e00c800706da0e7c3a6839d03460054013805d28f20bbc00b801300d246ac13f84bd09a600d2001c1d9002e1f8400c836d1d560204041839d008601340d081a3005207640f081df00d246ac00182e30cda100c030802501ee006c21983fc800700641b6808303b2001c040806900121f8401382530006007415d803a8007019402083c3043e115c0019106806b003c15d8a7d018600ba007c00f16c600b200cc01903b2001c1898074803300640ec801680331e2400c80270069005603b8014806b000400481d905da0b9c0838085000e018c01b83548033009c004806503b2)) (q (ReplayFast.packedGroup 2 0x12c005800300624bd400480030096001c0ed81dd006200441ce839f0342068c3a6874f005e01bc0418081045a014c03f800f0082010c028869b00ce0082007c003009650cc0268031001e00b40248f99009d0046001804b000e00c4a19804d06b20b9c007802f00de007c001804b28660134018800f005a) (q (ReplayFast.packedGroup 1 0xf401f943325ea0704026803b0032011417584ff0dca051414d81b110d621b402392dd0be21f0434186870d5605dc047800d01fa1e840154007800a) (ReplayFast.packedGroup 0 0x280030016012c0038031000201bc309838b006e009426381c90ef2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34163 : (runProg 6 (evenMask 217) (s34163,get4 s34163 0) p34163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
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
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h24 h42 h82 h88 h90 h92 h100 h102 h104
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R Z7107 u92 92),(R u1 Z3 1)⟩,⟨Z963,(R (R Z4765 u72 72) u120 120),Z963,Z963⟩,⟨Z1885,Z5463,Z1885,Z1885⟩,⟨(R u102 Z2787 102),Z6420,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z207 1),Z3773,(R Z7433 u92 92),(R u1 Z207 1)⟩,⟨(R u24 Z1133 24),(R Z4892 u72 72),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2173,(R (R Z5824 u103 103) u112 112),Z2173,Z2173⟩,⟨Z3012,Z6570,Z3012,Z3012⟩⟩,⟨⟨(R u90 Z491 90),(R Z4032 u72 72),(R Z7642 u92 92),(R u90 Z491 90)⟩,⟨(R Z1388 u92 92),(R (R Z5187 u112 112) u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5988,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3177,Z6721,Z3177,Z3177⟩⟩,⟨⟨Z704,Z4352,Z7817,Z704⟩,⟨Z1550,(R Z5311 u120 120),Z1550,Z1550⟩,⟨Z2594,Z6125,Z2594,Z2594⟩,⟨(R u127 Z3297 127),(R Z6889 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,Z7125,(R u65 Z28 65)⟩,⟨Z990,(R Z4786 u72 72),Z990,Z990⟩,⟨(R u102 Z1960 102),(R Z5605 u120 120),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2860,(R Z6472 u92 92),Z2860,Z2860⟩⟩,⟨⟨(R Z270 u38 38),Z3828,Z7474,(R Z270 u38 38)⟩,⟨(R u24 Z1188 24),Z5068,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2203,(R (R (R Z5847 u42 42) u112 112) u120 120),Z2203,Z2203⟩,⟨(R u127 Z3062 127),Z6600,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4184,(R Z7683 u92 92),(R u79 Z555 79)⟩,⟨Z1464,Z5206,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6019,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3208,Z6777,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z742 79),(R Z4488 u42 42),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1656 u88 88),(R Z5348 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2652,Z6156,Z2652,Z2652⟩,⟨Z3372,Z6943,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3697,Z7169,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1063,(R Z4808 u72 72),Z1063,Z1063⟩,⟨(R Z2001 u40 40),(R Z5660 u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2935,Z6498,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z317 15),Z3866,Z7582,(R u15 Z317 15)⟩,⟨Z1235,Z5087,Z1235,Z1235⟩,⟨Z2248,(R Z5867 u120 120),Z2248,Z2248⟩,⟨Z3097,Z6664,Z3097,Z3097⟩⟩,⟨⟨(R u12 Z590 12),(R Z4243 u120 120),Z7711,(R u12 Z590 12)⟩,⟨Z1500,(R Z5244 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2519 49),Z6059,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3229,(R Z6818 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z761 15),(R Z4656 u42 42),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5393 u103 103) u112 112),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u100 Z2689 100),Z6256,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3452,Z6987,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,Z7388,(R u65 Z129 65)⟩,⟨(R u24 Z1090 24),(R (R Z4852 u42 42) u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2122,(R Z5733 u42 42),Z2122,Z2122⟩,⟨(R (R Z2991 u26 26) u42 42),Z6540,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z421 1),(R Z3962 u120 120),Z7624,(R u1 Z421 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5146,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2313,Z5955,Z2313,Z2313⟩,⟨(R u63 Z3126 63),Z6696,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z671,Z4292,Z7754,Z671⟩,⟨(R u90 Z1531 90),(R (R Z5288 u103 103) u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2541,Z6090,Z2541,Z2541⟩,⟨(R u127 Z3259 127),Z6837,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z4708,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5412 u112 112) u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2738 113),Z6314,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,Z7034,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3614,(R Z7112 u92 92),(R u1 Z7 1)⟩,⟨(R Z967 u81 81),(R Z4769 u72 72),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1894 u38 38),Z5497,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),Z6440,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3795,Z7442,(R u65 Z225 65)⟩,⟨Z1168,(R (R Z4899 u72 72) u112 112),Z1168,Z1168⟩,⟨Z2177,(R (R Z5833 u103 103) u112 112),Z2177,Z2177⟩,⟨(R u63 Z3024 63),Z6583,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4048 u72 72),(R Z7650 u92 92),(R u90 Z505 90)⟩,⟨Z1393,(R Z5191 u120 120),Z1393,Z1393⟩,⟨Z2380,Z5994,Z2380,Z2380⟩,⟨Z3186,Z6730,Z3186,Z3186⟩⟩,⟨⟨Z711,Z4368,Z7841,Z711⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5316,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2606 49),Z6131,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3319,Z6897,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7135,(R u1 Z36 1)⟩,⟨(R u82 Z1012 82),(R (R Z4792 u42 42) u72 72),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5634 u42 42) u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u24 Z2872 24),(R Z6480 u92 92),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z281,Z3842,Z7482,Z281⟩,⟨(R u24 Z1192 24),Z5072,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2212,(R (R Z5851 u42 42) u120 120),Z2212,Z2212⟩,⟨Z3073,Z6615,Z3073,Z3073⟩⟩,⟨⟨(R u12 Z567 12),Z4192,(R Z7687 u92 92),(R u12 Z567 12)⟩,⟨Z1469,Z5211,Z1469,Z1469⟩,⟨Z2470,Z6026,Z2470,Z2470⟩,⟨Z3214,Z6788,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z746 79),(R Z4504 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5352,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,Z6163,Z2665,Z2665⟩,⟨Z3380,Z6968,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,Z7302,(R u1 Z92 1)⟩,⟨(R Z1070 u81 81),(R Z4812 u72 72),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2096,(R (R Z5690 u42 42) u120 120),Z2096,Z2096⟩,⟨(R u113 Z2947 113),Z6512,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3875,Z7586,(R u79 Z343 79)⟩,⟨(R u90 Z1262 90),(R Z5099 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5871 u112 112),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3108,Z6676,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z632 15),Z4253,Z7722,(R u15 Z632 15)⟩,⟨Z1508,(R Z5251 u42 42),Z1508,Z1508⟩,⟨(R u49 Z2524 49),Z6064,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3247 63),(R Z6823 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z4664 u42 42) u120 120),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1786 u36 36),(R Z5398 u42 42),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2701 49),Z6276,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3462,Z6996,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3756,Z7395,(R u12 Z146 12)⟩,⟨(R u82 Z1107 82),(R Z4857 u72 72),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2134,(R Z5739 u112 112),Z2134,Z2134⟩,⟨Z2997,Z6554,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),(R Z3983 u72 72),Z7629,(R u65 Z434 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z5173 u42 42),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2326,Z5960,Z2326,Z2326⟩,⟨(R u63 Z3138 63),Z6703,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z682,(R Z4303 u120 120),Z7763,Z682⟩,⟨Z1535,(R (R Z5294 u42 42) u112 112),Z1535,Z1535⟩,⟨(R u49 Z2546 49),Z6095,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3264,Z6846,Z3264,Z3264⟩⟩,⟨⟨Z937,(R Z4721 u120 120),Z937,Z937⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z5416 u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u113 Z2745 113),Z6332,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3555,Z7067,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7116 u92 92),(R u1 Z18 1)⟩,⟨(R u24 Z976 24),(R (R Z4776 u72 72) u103 103),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1923 u103 103),(R Z5504 u112 112),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u63 Z2814 63),(R Z6452 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3808,Z7447,(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R Z4903 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2182,(R (R Z5839 u42 42) u112 112),Z2182,Z2182⟩,⟨(R u63 Z3037 63),Z6590,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4140,(R Z7659 u92 92),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1404 12),Z5196,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u102 Z2391 102),Z5999,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨Z3194,Z6737,Z3194,Z3194⟩⟩,⟨⟨Z718,(R Z4444 u42 42),Z7846,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5325,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2622 113),Z6136,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,(R Z6920 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,Z7144,(R u1 Z42 1)⟩,⟨Z1027,(R (R Z4796 u72 72) u120 120),Z1027,Z1027⟩,⟨(R u102 Z1968 102),(R Z5639 u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2912,(R Z6484 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z293 102),Z3848,Z7488,(R u102 Z293 102)⟩,⟨(R u24 Z1196 24),Z5077,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2230,Z5856,Z2230,Z2230⟩,⟨Z3086,Z6620,Z3086,Z3086⟩⟩,⟨⟨(R u12 Z577 12),Z4211,Z7693,(R u12 Z577 12)⟩,⟨Z1481,Z5220,Z1481,Z1481⟩,⟨(R Z2478 u40 40),Z6032,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3221,(R Z6806 u92 92),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z750 79),(R Z4544 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5361,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2671 u36 36),Z6236,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3417,(R Z6973 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R Z7340 u92 92),(R u1 Z104 1)⟩,⟨(R Z1075 u81 81),(R (R Z4835 u72 72) u120 120),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2108 u42 42),(R (R Z5702 u112 112) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2961,Z6524,Z2961,Z2961⟩⟩,⟨⟨Z364,Z3881,Z7594,Z364⟩,⟨(R u90 Z1268 90),Z5125,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u100 Z2282 100),Z5891,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3118,Z6681,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z647 79),Z4263,Z7726,(R u79 Z647 79)⟩,⟨Z1515,Z5257,Z1515,Z1515⟩,⟨(R u113 Z2528 113),Z6070,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),(R Z6827 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u112 112),Z4676,(R (R (R Z810 u72 72) u76 76) u112 112),(R (R (R Z810 u72 72) u76 76) u112 112)⟩,⟨Z1791,(R Z5402 u42 42),Z1791,Z1791⟩,⟨(R u49 Z2713 49),Z6284,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3467,Z7000,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3761,Z7422,(R u100 Z177 100)⟩,⟨Z1111,(R (R Z4883 u42 42) u72 72),Z1111,Z1111⟩,⟨Z2165,(R (R Z5747 u112 112) u120 120),Z2165,Z2165⟩,⟨Z3003,Z6559,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z447 65),(R Z3988 u72 72),(R Z7633 u92 92),(R u65 Z447 65)⟩,⟨Z1341,(R Z5177 u42 42),Z1341,Z1341⟩,⟨Z2344,Z5978,Z2344,Z2344⟩,⟨(R u127 Z3153 127),Z6708,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,Z4308,Z7767,Z689⟩,⟨(R u90 Z1539 90),Z5301,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2569 113),Z6106,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),Z6874,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z948,Z4732,Z948,Z948⟩,⟨(R u100 Z1859 100),(R Z5440 u120 120),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2764,Z6344,Z2764,Z2764⟩,⟨Z3561,Z7077,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7120,(R u65 Z23 65)⟩,⟨Z980,(R (R Z4781 u72 72) u120 120),Z980,Z980⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5587,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u63 Z2824 63),(R Z6458 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z249,Z3814,Z7452,Z249⟩,⟨(R u24 Z1184 24),Z5061,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2187,(R (R Z5843 u42 42) u112 112),Z2187,Z2187⟩,⟨(R u127 Z3051 127),Z6595,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4168,(R Z7679 u92 92),(R u15 Z525 15)⟩,⟨(R u12 Z1414 12),Z5202,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R Z2397 u112 112),Z6012,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3198,(R Z6767 u92 92),Z3198,Z3198⟩⟩,⟨⟨Z722,(R Z4460 u120 120),Z7850,Z722⟩,⟨Z1629,(R Z5344 u103 103),Z1629,Z1629⟩,⟨(R u113 Z2635 113),Z6151,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,Z6935,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3683,Z7163,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1051,(R Z4801 u72 72),Z1051,Z1051⟩,⟨Z1990,(R (R Z5647 u112 112) u120 120),Z1990,Z1990⟩,⟨(R u49 Z2926 49),(R Z6488 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R Z7575 u92 92),(R u15 Z308 15)⟩,⟨(R u24 Z1200 24),Z5083,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2238,(R Z5860 u120 120),Z2238,Z2238⟩,⟨Z3092,Z6628,Z3092,Z3092⟩⟩,⟨⟨(R u12 Z581 12),Z4232,Z7702,(R u12 Z581 12)⟩,⟨Z1495,(R Z5239 u103 103),Z1495,Z1495⟩,⟨(R u49 Z2511 49),Z6044,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3225,Z6814,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4636 u103 103) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5369 u112 112),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2682,(R Z6248 u92 92),Z2682,Z2682⟩,⟨Z3434,(R Z6980 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7350,(R u65 Z118 65)⟩,⟨(R u24 Z1080 24),(R (R Z4845 u72 72) u112 112),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2113,Z5707,Z2113,Z2113⟩,⟨(R Z2986 u42 42),Z6535,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,Z7611,(R u1 Z408 1)⟩,⟨(R Z1287 u81 81),Z5137,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2302,Z5934,Z2302,Z2302⟩,⟨(R Z3122 u92 92),Z6688,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4284 u103 103),Z7731,(R u79 Z658 79)⟩,⟨(R u90 Z1527 90),(R Z5265 u120 120),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2534 113),Z6083,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3255 127),Z6833,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z4692,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R Z1817 u103 103),(R Z5408 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2727 113),Z6292,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3505,Z7028,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3765,(R Z7429 u92 92),(R u1 Z195 1)⟩,⟨(R Z1126 u88 88),(R (R Z4887 u42 42) u72 72),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2169,(R Z5751 u120 120),Z2169,Z2169⟩,⟨(R u90 Z3007 90),Z6564,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z459,(R Z4008 u72 72),(R Z7638 u92 92),Z459⟩,⟨Z1350,Z5181,Z1350,Z1350⟩,⟨Z2351,(R Z5983 u92 92),Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z6716,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,Z4328,Z7796,Z694⟩,⟨(R u90 Z1543 90),(R (R Z5307 u112 112) u120 120),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6118,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3272 63),Z6880,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z952,(R Z4755 u72 72),Z952,Z952⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5451 u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2776 u38 38),Z6410,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3579,Z7081,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R Z7108 u92 92),(R u1 Z4 1)⟩,⟨(R Z964 u81 81),(R Z4766 u72 72),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1891,(R (R Z5491 u42 42) u120 120),Z1891,Z1891⟩,⟨(R u102 Z2789 102),Z6428,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3774,Z7434,(R u1 Z212 1)⟩,⟨Z1148,(R (R Z4894 u72 72) u112 112),Z1148,Z1148⟩,⟨Z2174,(R Z5826 u103 103),Z2174,Z2174⟩,⟨Z3018,Z6571,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4036 u72 72) u112 112),(R Z7643 u92 92),(R u90 Z495 90)⟩,⟨(R Z1389 u92 92),(R Z5188 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5990,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3182,Z6726,Z3182,Z3182⟩⟩,⟨⟨Z705,(R Z4356 u112 112),Z7834,Z705⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R u49 Z2595 49),Z6126,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6890,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,Z7126,(R u65 Z30 65)⟩,⟨(R u82 Z999 82),(R Z4787 u72 72),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5606,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u24 Z2863 24),(R Z6474 u92 92),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z271 u38 38),Z3829,Z7478,(R Z271 u38 38)⟩,⟨(R u24 Z1189 24),(R Z5069 u112 112),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2204,(R (R Z5848 u42 42) u112 112),Z2204,Z2204⟩,⟨(R u127 Z3063 127),Z6608,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4188,(R Z7684 u92 92),(R u79 Z556 79)⟩,⟨Z1465,Z5207,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6020,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,(R Z6781 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z743 79),Z4492,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5349 u120 120),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2656,Z6158,Z2656,Z2656⟩,⟨Z3373,Z6944,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z88,Z3699,Z7170,Z88⟩,⟨Z1064,(R (R Z4809 u72 72) u112 112),Z1064,Z1064⟩,⟨(R Z2002 u40 40),Z5661,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),Z6499,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3868,Z7583,(R u15 Z318 15)⟩,⟨Z1248,Z5091,Z1248,Z1248⟩,⟨(R u12 Z2249 12),Z5868,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3099,Z6668,Z3099,Z3099⟩⟩,⟨⟨Z618,(R Z4244 u120 120),Z7718,Z618⟩,⟨Z1502,Z5245,Z1502,Z1502⟩,⟨(R u49 Z2520 49),Z6060,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3233 63),(R Z6819 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4660 u42 42) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 (R u100 Z1749 100) 102),(R (R Z5394 u103 103) u120 120),(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,⟨(R u100 Z2693 100),Z6260,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3456,Z6989,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,Z7389,(R u65 Z130 65)⟩,⟨(R u24 Z1091 24),(R Z4853 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2130,(R (R Z5734 u42 42) u112 112),Z2130,Z2130⟩,⟨Z2992,Z6548,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z423 1),Z3966,Z7625,(R u1 Z423 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5166 u103 103),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2315,Z5956,Z2315,Z2315⟩,⟨(R u63 Z3127 63),Z6700,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z676,Z4296,Z7760,Z676⟩,⟨(R u90 Z1532 90),(R (R Z5289 u103 103) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2542 49),Z6091,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),Z6838,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R Z4712 u112 112) u120 120),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5413 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2739 113),Z6316,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,Z7035,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R Z7113 u92 92),(R u1 Z8 1)⟩,⟨(R Z969 u81 81),(R Z4771 u72 72),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1896 u38 38),(R Z5500 u120 120),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2801 u120 120),Z6444,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3797,Z7443,(R u65 Z226 65)⟩,⟨Z1171,(R (R Z4900 u72 72) u112 112),Z1171,Z1171⟩,⟨Z2178,(R (R Z5834 u103 103) u112 112),Z2178,Z2178⟩,⟨(R u63 Z3025 63),Z6584,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u76 76),Z4124,(R Z7655 u92 92),(R Z507 u76 76)⟩,⟨(R u12 Z1400 12),Z5192,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2381,Z5995,Z2381,Z2381⟩,⟨Z3188,Z6732,Z3188,Z3188⟩⟩,⟨⟨Z714,Z4424,Z7843,Z714⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5320 u42 42),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2608 49),Z6132,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3320,Z6898,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z7136,(R u1 Z37 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4793 u72 72),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5635 u42 42) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u24 Z2874 24),(R Z6481 u92 92),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u102 Z282 102),Z3843,Z7485,(R u102 Z282 102)⟩,⟨(R u24 Z1193 24),Z5073,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2214,(R Z5852 u42 42),Z2214,Z2214⟩,⟨Z3075,Z6616,Z3075,Z3075⟩⟩,⟨⟨(R u12 Z568 12),Z4196,Z7688,(R u12 Z568 12)⟩,⟨Z1470,(R Z5215 u42 42),Z1470,Z1470⟩,⟨(R Z2475 u40 40),Z6027,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3217,Z6789,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z747 79),Z4508,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5356 u42 42),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2668 u36 36),Z6164,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3395,Z6970,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,Z7331,(R u1 Z100 1)⟩,⟨(R Z1071 u81 81),(R Z4826 u72 72),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2104 u42 42),(R Z5694 u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2952 113),Z6513,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z354,Z3878,Z7587,Z354⟩,⟨(R u90 Z1264 90),Z5116,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u100 Z2270 100),(R Z5872 u120 120),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3109,Z6677,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z634 15),Z4255,Z7723,(R u15 Z634 15)⟩,⟨Z1509,(R Z5254 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2525 113),Z6066,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),(R Z6824 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4665 u42 42),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1787 u36 36),(R (R Z5399 u42 42) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2706 49),Z6280,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3463,Z6997,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3758,Z7417,(R u12 Z152 12)⟩,⟨(R u82 Z1108 82),(R Z4858 u72 72),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2135,Z5741,Z2135,Z2135⟩,⟨(R u90 Z2998 90),Z6555,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3984 u72 72),Z7630,(R u65 Z437 65)⟩,⟨(R u90 Z1333 90),(R (R Z5174 u42 42) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2341,Z5966,Z2341,Z2341⟩,⟨(R u63 Z3140 63),Z6704,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z684,(R Z4304 u120 120),Z7764,Z684⟩,⟨Z1536,(R (R Z5295 u42 42) u120 120),Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6096,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3265 63),Z6859,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z939,(R Z4724 u120 120),Z939,Z939⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5417,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2750,Z6336,Z2750,Z2750⟩,⟨Z3557,(R Z7070 u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7117 u92 92),(R u65 Z19 65)⟩,⟨(R u24 Z977 24),(R (R Z4777 u42 42) u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5505 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2815 63),(R Z6454 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,Z7449,(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),Z5057,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2183,(R (R Z5840 u42 42) u120 120),Z2183,Z2183⟩,⟨(R u127 Z3045 127),Z6591,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4144,(R Z7662 u92 92),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1411 12),Z5197,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u102 Z2392 102),Z6000,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3195,Z6744,Z3195,Z3195⟩⟩,⟨⟨Z719,Z4448,Z7847,Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5326,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),Z6139,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,Z6921,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,Z7148,(R u1 Z44 1)⟩,⟨Z1037,(R Z4797 u72 72),Z1037,Z1037⟩,⟨(R u102 Z1970 102),(R Z5640 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2917 49),(R Z6485 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3849,(R Z7567 u92 92),(R Z294 u72 72)⟩,⟨(R u24 Z1197 24),(R Z5080 u103 103),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2235,(R (R Z5857 u112 112) u120 120),Z2235,Z2235⟩,⟨Z3087,Z6623,Z3087,Z3087⟩⟩,⟨⟨(R u12 Z578 12),Z4212,Z7694,(R u12 Z578 12)⟩,⟨Z1482,Z5221,Z1482,Z1482⟩,⟨(R Z2479 u40 40),Z6038,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3222,Z6807,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z751 79),Z4548,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5362,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2672 u36 36),Z6242,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3418,(R Z6977 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3725,(R Z7341 u92 92),(R u65 Z115 65)⟩,⟨Z1076,(R Z4836 u72 72),Z1076,Z1076⟩,⟨Z2109,(R Z5704 u112 112),Z2109,Z2109⟩,⟨Z2965,Z6528,Z2965,Z2965⟩⟩,⟨⟨(R u24 Z365 24),Z3882,Z7596,(R u24 Z365 24)⟩,⟨(R u90 Z1271 90),(R Z5134 u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5906 u92 92),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R Z3119 u92 92),Z6682,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z648 79),Z4264,Z7727,(R u79 Z648 79)⟩,⟨Z1516,(R Z5260 u103 103),Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6071,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R Z6828 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4680 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1799 100),(R Z5404 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2717 49),Z6286,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3498,Z7007,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3762,(R Z7423 u92 92),(R u100 Z183 100)⟩,⟨(R u82 Z1119 82),(R (R Z4884 u42 42) u72 72),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2166,(R Z5748 u112 112),Z2166,Z2166⟩,⟨(R u90 Z3004 90),Z6560,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3992 u72 72),(R Z7634 u92 92),(R u65 Z450 65)⟩,⟨Z1343,Z5178,Z1343,Z1343⟩,⟨Z2345,Z5980,Z2345,Z2345⟩,⟨(R u127 Z3154 127),Z6711,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,Z4312,Z7768,Z690⟩,⟨Z1540,Z5302,Z1540,Z1540⟩,⟨(R u113 Z2570 113),Z6108,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),Z6875,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z949,(R Z4751 u72 72),Z949,Z949⟩,⟨(R u100 Z1860 100),Z5443,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2768,Z6348,Z2768,Z2768⟩,⟨Z3572,Z7078,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7122,(R u65 Z24 65)⟩,⟨(R u24 Z987 24),(R Z4782 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1955 102),Z5593,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),(R Z6459 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z261,Z3816,Z7456,Z261⟩,⟨(R u24 Z1185 24),Z5062,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2188,(R (R Z5844 u42 42) u120 120),Z2188,Z2188⟩,⟨(R u127 Z3056 127),Z6596,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4172,(R Z7680 u92 92),(R u15 Z531 15)⟩,⟨Z1447,Z5203,Z1447,Z1447⟩,⟨Z2401,Z6015,Z2401,Z2401⟩,⟨Z3200,Z6768,Z3200,Z3200⟩⟩,⟨⟨Z723,Z4464,Z7852,Z723⟩,⟨Z1648,(R Z5345 u42 42),Z1648,Z1648⟩,⟨(R u113 Z2636 113),Z6152,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,Z6936,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,Z7165,(R u65 Z66 65)⟩,⟨Z1052,(R Z4802 u72 72),Z1052,Z1052⟩,⟨Z1993,(R Z5650 u120 120),Z1993,Z1993⟩,⟨(R u49 Z2929 49),(R Z6492 u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R Z7576 u92 92),(R u15 Z309 15)⟩,⟨(R u24 Z1201 24),(R Z5084 u112 112),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2240,Z5862,Z2240,Z2240⟩,⟨Z3094,Z6656,Z3094,Z3094⟩⟩,⟨⟨(R u12 Z585 12),Z4236,Z7707,(R u12 Z585 12)⟩,⟨Z1496,(R Z5240 u42 42),Z1496,Z1496⟩,⟨(R u49 Z2514 49),Z6052,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3226,Z6815,Z3226,Z3226⟩⟩,⟨⟨Z758,(R Z4644 u103 103),Z758,Z758⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5370 u120 120),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u100 Z2683 100),Z6250,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3437,(R Z6981 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7351,(R u65 Z126 65)⟩,⟨Z1084,(R (R Z4846 u72 72) u120 120),Z1084,Z1084⟩,⟨Z2115,(R (R Z5728 u103 103) u112 112),Z2115,Z2115⟩,⟨(R Z2987 u26 26),Z6536,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,Z7620,(R u1 Z411 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5141 u42 42),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2303,Z5938,Z2303,Z2303⟩,⟨(R Z3123 u92 92),Z6691,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4285 u42 42),Z7732,(R u79 Z659 79)⟩,⟨Z1528,Z5266,Z1528,Z1528⟩,⟨(R u113 Z2535 113),Z6084,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3256 127),Z6834,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R Z4696 u112 112),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5409 u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2731 113),(R Z6304 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,Z7029,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3767,(R Z7430 u92 92),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z4888 u42 42) u72 72),Z1129,Z1129⟩,⟨Z2170,Z5752,Z2170,Z2170⟩,⟨Z3008,Z6566,Z3008,Z3008⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4020 u72 72) u103 103),(R Z7639 u92 92),(R u12 Z460 12)⟩,⟨Z1355,Z5182,Z1355,Z1355⟩,⟨Z2352,(R Z5984 u92 92),Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6718,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,(R Z4340 u103 103),Z7809,Z695⟩,⟨(R u90 Z1544 90),(R Z5308 u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2575 113),Z6120,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),Z6881,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z960,(R Z4756 u72 72),Z960,Z960⟩,⟨(R u100 Z1864 100),(R Z5457 u42 42),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2777 u38 38),Z6411,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3589,(R Z7095 u92 92),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3604,(R Z7109 u92 92),(R u1 Z5 1)⟩,⟨(R Z965 u81 81),(R Z4767 u72 72),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z1892 u38 38),(R Z5493 u42 42),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2796 102),Z6432,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3793,Z7436,(R u1 Z213 1)⟩,⟨Z1155,(R Z4896 u72 72),Z1155,Z1155⟩,⟨Z2175,(R (R Z5828 u103 103) u112 112),Z2175,Z2175⟩,⟨(R u63 Z3019 63),Z6572,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4040 u72 72) u120 120),(R Z7647 u92 92),(R u90 Z502 90)⟩,⟨(R Z1390 u92 92),(R Z5189 u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2373 u38 38) u42 42),Z5991,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3184,Z6727,Z3184,Z3184⟩⟩,⟨⟨Z708,(R Z4360 u120 120),Z7835,Z708⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5314,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z6128,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3317,Z6891,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3647,Z7127,(R (R u65 Z34 65) u81 81)⟩,⟨(R u82 Z1000 82),(R Z4788 u72 72),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5607,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u24 Z2866 24),(R Z6475 u92 92),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z272 u38 38),Z3830,Z7479,(R Z272 u38 38)⟩,⟨(R u24 Z1190 24),(R Z5070 u120 120),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2209,(R (R Z5849 u42 42) u112 112),Z2209,Z2209⟩,⟨Z3068,Z6611,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z557 79),Z4189,(R Z7685 u92 92),(R u79 Z557 79)⟩,⟨Z1466,Z5209,Z1466,Z1466⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6022,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3211,Z6782,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z744 79),Z4496,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1659,Z5350,Z1659,Z1659⟩,⟨Z2658,Z6159,Z2658,Z2658⟩,⟨Z3375,Z6945,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3701,Z7171,(R u1 Z89 1)⟩,⟨Z1065,(R (R Z4810 u72 72) u120 120),Z1065,Z1065⟩,⟨Z2083,(R Z5687 u42 42),Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6500,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3873,Z7584,(R u15 Z320 15)⟩,⟨(R Z1259 u26 26),(R Z5095 u42 42),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u12 Z2252 12),(R (R Z5869 u112 112) u120 120),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3100,Z6672,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z621 15),Z4248,Z7719,(R u15 Z621 15)⟩,⟨Z1503,Z5246,Z1503,Z1503⟩,⟨(R u49 Z2521 49),Z6062,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3237 63),(R Z6820 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z4661 u42 42) u120 120),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1765,(R Z5395 u103 103),Z1765,Z1765⟩,⟨(R Z2695 u120 120),Z6264,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3458,Z6990,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3745,Z7390,Z139⟩,⟨(R u24 Z1092 24),(R (R Z4855 u72 72) u112 112),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2131,(R (R Z5735 u42 42) u120 120),Z2131,Z2131⟩,⟨Z2994,Z6551,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z424 1),Z3970,Z7626,(R u1 Z424 1)⟩,⟨(R u90 Z1324 90),(R (R Z5168 u103 103) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2318,Z5958,Z2318,Z2318⟩,⟨(R u63 Z3128 63),Z6701,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z677,(R Z4300 u112 112),Z7761,Z677⟩,⟨(R u90 Z1533 90),(R Z5291 u103 103),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2543 49),Z6092,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3262 127),Z6843,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z917,(R Z4716 u112 112),Z917,Z917⟩,⟨(R u100 Z1853 100),(R Z5414 u112 112),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2743 113),Z6320,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3551,Z7036,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7114 u92 92),(R u1 Z9 1)⟩,⟨Z970,(R Z4772 u72 72),Z970,Z970⟩,⟨(R u102 Z1905 102),Z5502,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2806,Z6446,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z3799,Z7444,(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R (R Z4901 u72 72) u120 120),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2180,(R (R Z5835 u103 103) u120 120),Z2180,Z2180⟩,⟨(R u63 Z3031 63),Z6587,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z512,Z4128,(R Z7657 u92 92),Z512⟩,⟨Z1401,Z5193,Z1401,Z1401⟩,⟨(R u102 Z2382 102),Z5996,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3190,Z6735,Z3190,Z3190⟩⟩,⟨⟨Z715,Z4428,Z7844,Z715⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5323 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6134,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3322,Z6899,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,Z7141,(R u1 Z39 1)⟩,⟨Z1023,(R Z4794 u72 72),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5636 u42 42),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u24 Z2877 24),(R Z6482 u92 92),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u102 Z283 102),Z3845,Z7486,(R u102 Z283 102)⟩,⟨(R u24 Z1194 24),Z5075,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2217,(R Z5853 u112 112),Z2217,Z2217⟩,⟨Z3082,Z6618,Z3082,Z3082⟩⟩,⟨⟨(R u12 Z569 12),Z4204,Z7689,(R u12 Z569 12)⟩,⟨Z1471,(R Z5218 u112 112),Z1471,Z1471⟩,⟨(R Z2476 u40 40),Z6028,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3218,Z6791,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z748 79),Z4512,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5359 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2669,Z6168,Z2669,Z2669⟩,⟨Z3412,(R Z6971 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,(R Z7332 u92 92),(R u1 Z101 1)⟩,⟨(R Z1072 u81 81),(R Z4827 u72 72),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2105 u42 42),Z5696,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2955 113),Z6516,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3879,Z7592,(R u24 Z356 24)⟩,⟨(R u90 Z1265 90),(R Z5120 u42 42),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2271,Z5882,Z2271,Z2271⟩,⟨Z3111,Z6679,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z645 79),Z4256,Z7724,(R u79 Z645 79)⟩,⟨Z1510,(R Z5255 u120 120),Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6067,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R Z6825 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4668 u42 42),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1788 u36 36),(R (R Z5400 u42 42) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2707 49),Z6282,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3464,Z6998,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3759,Z7418,(R u12 Z158 12)⟩,⟨(R u82 Z1109 82),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2163,(R Z5743 u112 112),Z2163,Z2163⟩,⟨(R u90 Z3001 90),Z6556,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3985 u72 72),Z7631,(R u65 Z440 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5175 u42 42) u120 120),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2342,Z5968,Z2342,Z2342⟩,⟨(R u127 Z3151 127),Z6706,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z686,Z4305,Z7765,Z686⟩,⟨(R u90 Z1537 90),(R Z5297 u42 42),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2549 49),Z6099,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3266 63),Z6870,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z940,(R Z4728 u120 120),Z940,Z940⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5432,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2753,Z6338,Z2753,Z2753⟩,⟨Z3559,Z7071,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7118,(R u65 Z20 65)⟩,⟨Z978,(R Z4778 u72 72),Z978,Z978⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5506 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2820 63),(R Z6455 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z244,Z3811,Z7450,Z244⟩,⟨Z1181,Z5058,Z1181,Z1181⟩,⟨Z2184,(R Z5841 u42 42),Z2184,Z2184⟩,⟨(R u127 Z3049 127),Z6592,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4160 u103 103),(R Z7673 u92 92),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1412,(R Z5200 u103 103),Z1412,Z1412⟩,⟨Z2393,Z6008,Z2393,Z2393⟩,⟨Z3196,Z6746,Z3196,Z3196⟩⟩,⟨⟨Z720,Z4452,Z7848,Z720⟩,⟨Z1606,Z5340,Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6140,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3326,Z6927,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,Z7151,(R u65 Z62 65)⟩,⟨Z1046,(R Z4798 u72 72),Z1046,Z1046⟩,⟨(R u102 Z1975 102),Z5641,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2920 49),(R Z6486 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z3854,(R Z7568 u92 92),Z300⟩,⟨(R u24 Z1198 24),(R Z5081 u42 42),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2236,(R Z5858 u112 112),Z2236,Z2236⟩,⟨Z3088,Z6624,Z3088,Z3088⟩⟩,⟨⟨(R u12 Z579 12),(R Z4224 u103 103),Z7695,(R u12 Z579 12)⟩,⟨Z1491,Z5235,Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6040,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3223,Z6812,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4624 u42 42) u103 103),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5365 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2673 u36 36),Z6244,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3420,(R Z6978 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3727,Z7348,(R u65 Z116 65)⟩,⟨(R u24 Z1078 24),(R Z4837 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2110,(R Z5705 u120 120),Z2110,Z2110⟩,⟨Z2966,Z6532,Z2966,Z2966⟩⟩,⟨⟨(R Z375 u40 40),Z3883,Z7604,(R Z375 u40 40)⟩,⟨Z1277,(R Z5135 u120 120),Z1277,Z1277⟩,⟨Z2295,Z5922,Z2295,Z2295⟩,⟨(R Z3120 u92 92),Z6683,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z656 79),Z4268,Z7729,(R u79 Z656 79)⟩,⟨Z1520,(R Z5261 u42 42),Z1520,Z1520⟩,⟨(R u113 Z2531 113),Z6072,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),Z6829,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4684 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1800 100),(R Z5405 u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2719 49),Z6288,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,Z7008,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3763,(R Z7424 u92 92),(R (R Z188 u72 72) u76 76)⟩,⟨(R u82 Z1120 82),(R (R (R Z4885 u42 42) u72 72) u112 112),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2167,(R Z5749 u112 112),Z2167,Z2167⟩,⟨Z3005,Z6562,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z452 65),(R Z4000 u72 72),(R Z7635 u92 92),(R u65 Z452 65)⟩,⟨Z1344,(R Z5179 u112 112),Z1344,Z1344⟩,⟨Z2347,(R Z5981 u92 92),Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z6712,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,Z4320,Z7788,Z691⟩,⟨Z1541,(R Z5303 u112 112),Z1541,Z1541⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6110,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3270 63),Z6876,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z950,(R Z4752 u72 72),Z950,Z950⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5448,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R Z2774 u38 38),(R Z6403 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3575,Z7079,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7123,(R u65 Z25 65)⟩,⟨(R u24 Z988 24),(R Z4783 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1958 102),(R Z5595 u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2847 127),(R Z6460 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z268,Z3817,Z7459,Z268⟩,⟨(R u24 Z1186 24),(R Z5066 u42 42),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2189,(R Z5845 u42 42),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6598,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4176 u112 112),(R Z7681 u92 92),(R u79 Z550 79)⟩,⟨Z1452,(R Z5204 u112 112),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6016,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3201,Z6774,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z732 15),Z4468,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5346,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2645,Z6153,Z2645,Z2645⟩,⟨Z3357,Z6937,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3686,Z7166,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1053,(R (R Z4806 u42 42) u72 72),Z1053,Z1053⟩,⟨Z1996,(R Z5651 u120 120),Z1996,Z1996⟩,⟨(R u49 Z2930 49),Z6494,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3863,(R Z7577 u92 92),(R u15 Z314 15)⟩,⟨(R u24 Z1202 24),(R Z5085 u120 120),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2241,(R Z5864 u112 112),Z2241,Z2241⟩,⟨Z3095,Z6660,Z3095,Z3095⟩⟩,⟨⟨(R u12 Z587 12),(R Z4240 u112 112),Z7708,(R u12 Z587 12)⟩,⟨Z1497,Z5241,Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R Z6054 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3227,Z6816,Z3227,Z3227⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4648 u103 103),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5371,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u100 Z2687 100),Z6252,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3439,Z6982,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,Z7357,(R u65 Z127 65)⟩,⟨Z1085,(R Z4847 u72 72),Z1085,Z1085⟩,⟨Z2119,(R (R Z5729 u103 103) u120 120),Z2119,Z2119⟩,⟨(R (R Z2989 u26 26) u42 42),Z6538,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3902,Z7621,(R u1 Z414 1)⟩,⟨(R u90 Z1320 90),(R Z5144 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2304,Z5942,Z2304,Z2304⟩,⟨Z3124,Z6692,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),(R Z4287 u42 42),Z7736,(R u79 Z660 79)⟩,⟨Z1529,Z5267,Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z6087,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),Z6835,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R Z4700 u120 120),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u100 Z1848 100),Z5410,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2732 113),Z6310,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3521,Z7030,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3769,(R Z7431 u92 92),(R u1 Z201 1)⟩,⟨(R u24 Z1130 24),(R (R Z4890 u72 72) u112 112),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2171,(R (R Z5817 u42 42) u103 103),Z2171,Z2171⟩,⟨(R u90 Z3009 90),Z6567,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4024 u42 42) u72 72),(R Z7640 u92 92),(R u12 Z470 12)⟩,⟨Z1364,(R Z5183 u112 112),Z1364,Z1364⟩,⟨Z2358,Z5985,Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R Z6719 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,(R Z4344 u42 42),Z7814,Z697⟩,⟨(R u90 Z1545 90),(R Z5309 u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6123 u92 92),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3291 127),Z6883,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z961,(R Z4757 u72 72),Z961,Z961⟩,⟨(R u100 Z1868 100),(R Z5461 u120 120),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R Z2778 u38 38),Z6412,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3591,Z7103,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R Z7110 u92 92),(R u1 Z6 1)⟩,⟨(R Z966 u81 81),(R Z4768 u72 72),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1893 u38 38),(R Z5495 u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),Z6436,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,Z7441,(R u65 Z221 65)⟩,⟨Z1167,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1167,Z1167⟩,⟨Z2176,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2176,Z2176⟩,⟨(R u63 Z3023 63),Z6580,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4044 u72 72),(R Z7649 u92 92),(R u90 Z504 90)⟩,⟨(R Z1392 u92 92),(R Z5190 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2379 102),Z5992,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3185,Z6729,Z3185,Z3185⟩⟩,⟨⟨Z710,Z4364,Z7836,Z710⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5315,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6130,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3318,Z6896,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7133,Z35⟩,⟨Z1006,(R (R Z4791 u72 72) u103 103),Z1006,Z1006⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5633 u42 42),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2870,(R Z6476 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R Z273 u38 38),Z3841,Z7481,(R Z273 u38 38)⟩,⟨(R u24 Z1191 24),Z5071,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2210,(R (R Z5850 u42 42) u120 120),Z2210,Z2210⟩,⟨Z3071,Z6612,Z3071,Z3071⟩⟩,⟨⟨(R Z562 u76 76),Z4191,(R Z7686 u92 92),(R Z562 u76 76)⟩,⟨Z1468,Z5210,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6023,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3212,Z6783,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z745 79),(R Z4500 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5351,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2662,Z6160,Z2662,Z2662⟩,⟨Z3378,Z6966,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,Z7172,(R u1 Z91 1)⟩,⟨Z1069,(R Z4811 u72 72),Z1069,Z1069⟩,⟨Z2095,(R (R Z5689 u42 42) u112 112),Z2095,Z2095⟩,⟨(R u113 Z2946 113),Z6504,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3874,Z7585,(R u79 Z340 79)⟩,⟨(R Z1260 u26 26),(R Z5098 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u12 Z2261 12),(R (R Z5870 u112 112) u120 120),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3105,Z6675,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z622 15),Z4252,Z7720,(R u15 Z622 15)⟩,⟨Z1504,Z5247,Z1504,Z1504⟩,⟨(R u49 Z2522 49),Z6063,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3241 63),(R Z6821 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z4663 u42 42) u120 120),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1783,(R Z5397 u42 42),Z1783,Z1783⟩,⟨Z2700,Z6272,Z2700,Z2700⟩,⟨Z3460,Z6991,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3746,Z7391,Z141⟩,⟨Z1096,(R (R Z4856 u72 72) u120 120),Z1096,Z1096⟩,⟨Z2133,(R Z5737 u42 42),Z2133,Z2133⟩,⟨(R u90 Z2995 90),Z6552,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3980 u72 72),Z7627,(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z5172 u42 42),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2319,Z5959,Z2319,Z2319⟩,⟨(R u63 Z3136 63),Z6702,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z678,(R Z4301 u120 120),Z7762,Z678⟩,⟨Z1534,(R Z5292 u42 42),Z1534,Z1534⟩,⟨(R u49 Z2544 49),Z6094,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),Z6844,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z922,(R Z4720 u112 112),Z922,Z922⟩,⟨(R u100 Z1854 100),(R Z5415 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2744 113),Z6328,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3553,(R Z7056 u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R Z7115 u92 92),(R u1 Z12 1)⟩,⟨(R u24 Z975 24),(R Z4773 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1906 102),(R (R Z5503 u112 112) u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2811 63),Z6448,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3800,Z7445,(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R (R Z4902 u72 72) u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2181,(R Z5838 u42 42),Z2181,Z2181⟩,⟨(R u63 Z3036 63),Z6588,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4132,(R Z7658 u92 92),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u12 Z1402 12),Z5195,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u102 Z2383 102),Z5998,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3191,(R Z6736 u92 92),Z3191,Z3191⟩⟩,⟨⟨Z717,(R Z4440 u103 103),Z7845,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5324 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2621 113),Z6135,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,Z6900,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,Z7143,(R u1 Z40 1)⟩,⟨Z1025,(R (R Z4795 u72 72) u112 112),Z1025,Z1025⟩,⟨(R u102 Z1967 102),(R Z5637 u42 42),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2880 u40 40),(R Z6483 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u102 Z291 102),Z3847,Z7487,(R u102 Z291 102)⟩,⟨(R u24 Z1195 24),Z5076,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2218,Z5855,Z2218,Z2218⟩,⟨Z3085,Z6619,Z3085,Z3085⟩⟩,⟨⟨(R u12 Z576 12),Z4208,Z7691,(R u12 Z576 12)⟩,⟨Z1480,(R Z5219 u120 120),Z1480,Z1480⟩,⟨Z2477,Z6031,Z2477,Z2477⟩,⟨Z3220,Z6792,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z749 79),(R Z4528 u42 42),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5360 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2670 u36 36),Z6234,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3415,(R Z6972 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3722,(R Z7338 u92 92),(R u1 Z103 1)⟩,⟨(R Z1074 u81 81),(R (R Z4834 u72 72) u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2107 u42 42),Z5701,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2958 113),Z6520,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3880,Z7593,(R u24 Z359 24)⟩,⟨(R u90 Z1267 90),(R Z5124 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u100 Z2276 100),Z5890,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3114,Z6680,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z646 79),Z4261,Z7725,(R u79 Z646 79)⟩,⟨Z1514,Z5256,Z1514,Z1514⟩,⟨(R u113 Z2527 113),Z6068,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z6826 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4672 u42 42),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1789 u36 36),(R Z5401 u42 42),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2712 49),Z6283,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3465,Z6999,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3760,Z7421,(R Z164 u36 36)⟩,⟨Z1110,(R (R (R Z4880 u72 72) u103 103) u120 120),Z1110,Z1110⟩,⟨Z2164,Z5746,Z2164,Z2164⟩,⟨Z3002,Z6558,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z441 65),(R Z3987 u72 72),Z7632,(R u65 Z441 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5176 u42 42),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2343,Z5970,Z2343,Z2343⟩,⟨(R u127 Z3152 127),Z6707,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,Z4307,Z7766,Z688⟩,⟨(R u90 Z1538 90),(R Z5299 u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2568 113),Z6100,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),Z6873,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z941,Z4731,Z941,Z941⟩,⟨(R u100 Z1858 100),Z5437,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2755,Z6340,Z2755,Z2755⟩,⟨Z3560,Z7072,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7119,(R u65 Z21 65)⟩,⟨Z979,(R (R Z4780 u72 72) u112 112),Z979,Z979⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5507 u120 120),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2821 63),(R Z6456 u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z247,Z3813,Z7451,Z247⟩,⟨(R u24 Z1183 24),Z5060,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2186,(R Z5842 u42 42),Z2186,Z2186⟩,⟨(R u127 Z3050 127),Z6594,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4164 u42 42),(R Z7678 u92 92),(R u15 Z524 15)⟩,⟨(R u12 Z1413 12),(R Z5201 u42 42),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u102 Z2394 102),Z6011,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3197,Z6747,Z3197,Z3197⟩⟩,⟨⟨Z721,(R Z4456 u112 112),Z7849,Z721⟩,⟨(R u24 Z1617 24),Z5341,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2634 113),Z6148,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3327,(R Z6934 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,Z7159,(R u65 Z63 65)⟩,⟨Z1048,(R Z4800 u72 72),Z1048,Z1048⟩,⟨Z1989,Z5645,Z1989,Z1989⟩,⟨(R u49 Z2921 49),(R Z6487 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3858,(R Z7573 u92 92),(R u15 Z305 15)⟩,⟨(R u24 Z1199 24),Z5082,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2237,(R Z5859 u112 112),Z2237,Z2237⟩,⟨Z3091,Z6627,Z3091,Z3091⟩⟩,⟨⟨(R u12 Z580 12),(R Z4228 u42 42),Z7696,(R u12 Z580 12)⟩,⟨Z1494,Z5236,Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z6042,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3224,Z6813,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z755 79),(R Z4628 u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,(R Z5366 u42 42),Z1712,Z1712⟩,⟨(R u100 Z2681 100),(R Z6246 u92 92),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3432,(R Z6979 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,Z7349,(R u65 Z117 65)⟩,⟨(R u24 Z1079 24),(R Z4838 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2112,(R Z5706 u120 120),Z2112,Z2112⟩,⟨Z2976,Z6534,Z2976,Z2976⟩⟩,⟨⟨Z406,Z3884,Z7606,Z406⟩,⟨Z1280,Z5136,Z1280,Z1280⟩,⟨Z2300,Z5930,Z2300,Z2300⟩,⟨(R Z3121 u92 92),Z6684,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z657 79),Z4272,Z7730,(R u79 Z657 79)⟩,⟨(R Z1526 u26 26),(R Z5264 u112 112),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2532 113),Z6080,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),Z6831,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4688,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1801 100),Z5406,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2724,Z6290,Z2724,Z2724⟩,⟨Z3503,Z7027,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z194,Z3764,(R Z7426 u92 92),Z194⟩,⟨(R u82 Z1121 82),(R (R (R Z4886 u42 42) u72 72) u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2168,(R Z5750 u120 120),Z2168,Z2168⟩,⟨(R u90 Z3006 90),Z6563,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z455,(R Z4004 u72 72),(R Z7637 u92 92),Z455⟩,⟨Z1345,(R Z5180 u120 120),Z1345,Z1345⟩,⟨Z2348,(R Z5982 u92 92),Z2348,Z2348⟩,⟨(R u127 Z3163 127),Z6713,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z693,Z4324,Z7789,Z693⟩,⟨Z1542,Z5306,Z1542,Z1542⟩,⟨(R u113 Z2572 113),Z6112,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),Z6877,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z951,(R Z4753 u72 72),Z951,Z951⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5450 u112 112),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨Z2775,(R Z6404 u92 92),Z2775,Z2775⟩,⟨Z3578,Z7080,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7124,(R u65 Z27 65)⟩,⟨(R u24 Z989 24),(R Z4784 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u102 Z1959 102),(R Z5601 u42 42),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2850 127),(R Z6464 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3823,Z7467,(R Z269 u38 38)⟩,⟨(R u24 Z1187 24),Z5067,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2191,(R Z5846 u42 42),Z2191,Z2191⟩,⟨(R u127 Z3061 127),Z6599,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4180 u120 120),(R Z7682 u92 92),(R u79 Z551 79)⟩,⟨Z1454,(R Z5205 u120 120),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6018,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3203,Z6776,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z741 15),(R Z4484 u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5347,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2647,Z6155,Z2647,Z2647⟩,⟨Z3359,Z6941,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3688,Z7167,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1057,(R Z4807 u72 72),Z1057,Z1057⟩,⟨(R Z1998 u40 40),(R Z5659 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2932 49),Z6495,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,Z7578,(R u15 Z315 15)⟩,⟨(R u24 Z1204 24),Z5086,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2242,(R Z5865 u112 112),Z2242,Z2242⟩,⟨Z3096,Z6663,Z3096,Z3096⟩⟩,⟨⟨(R u12 Z588 12),(R Z4241 u120 120),Z7709,(R u12 Z588 12)⟩,⟨Z1499,(R Z5243 u112 112),Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z6056 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3228,Z6817,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z760 15),(R Z4652 u42 42),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5372,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2688,Z6254,Z2688,Z2688⟩,⟨Z3451,Z6983,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,Z7365,(R u65 Z128 65)⟩,⟨Z1086,(R Z4848 u72 72),Z1086,Z1086⟩,⟨Z2121,(R Z5732 u42 42),Z2121,Z2121⟩,⟨(R (R Z2990 u26 26) u42 42),Z6539,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3954,Z7623,(R u1 Z415 1)⟩,⟨(R u90 Z1321 90),(R Z5145 u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2312,Z5954,Z2312,Z2312⟩,⟨(R u63 Z3125 63),Z6695,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,(R Z4288 u42 42),Z7737,Z669⟩,⟨Z1530,(R (R Z5285 u42 42) u103 103),Z1530,Z1530⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6088,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3258 127),Z6836,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z4704,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5411,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u113 Z2733 113),Z6312,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,Z7031,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3771,(R Z7432 u92 92),(R u1 Z206 1)⟩,⟨(R u24 Z1132 24),(R (R Z4891 u72 72) u120 120),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2172,(R (R (R Z5819 u42 42) u103 103) u112 112),Z2172,Z2172⟩,⟨(R u90 Z3010 90),Z6568,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4028 u72 72),(R Z7641 u92 92),(R (R Z484 u26 26) u42 42)⟩,⟨Z1366,Z5185,Z1366,Z1366⟩,⟨Z2364,Z5986,Z2364,Z2364⟩,⟨Z3175,Z6720,Z3175,Z3175⟩⟩,⟨⟨Z702,Z4348,Z7816,Z702⟩,⟨Z1546,(R Z5310 u120 120),Z1546,Z1546⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6124 u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3294 127),Z6886,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z962,(R (R Z4764 u72 72) u112 112),Z962,Z962⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨(R Z2779 u38 38),Z6416,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3593,Z7106,Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34163 ok34163)
