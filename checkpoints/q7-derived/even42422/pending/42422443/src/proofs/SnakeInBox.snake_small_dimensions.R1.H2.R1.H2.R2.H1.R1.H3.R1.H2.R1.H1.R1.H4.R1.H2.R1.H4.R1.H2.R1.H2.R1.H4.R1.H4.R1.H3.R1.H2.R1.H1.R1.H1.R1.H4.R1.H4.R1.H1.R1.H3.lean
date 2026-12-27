import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s23999 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131952334995508) (lf 155653) (lf 155653)) (node (lf 92487031301390908245950482) (lf 95662343880750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553951382) (lf 122609640079442) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077785) (lf 846767993437683750) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 85765396955164) (lf 1220629) (lf 1220629)) (node (lf 1126003273486450842) (lf 1080981565829988404) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827035) (lf 7453331359479384997900) (lf 1827035) (lf 1827035)) (node (lf 2105569) (lf 1044932977064558640) (lf 2105569) (lf 2105569))) (node (node (lf 270363) (lf 1116988373152940072) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1004411577950584844) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 6936777493816350752788) (lf 15503777959) (lf 15503777959)) (node (lf 3162443) (lf 8707709980683172020280) (lf 3162443) (lf 3162443))) (node (node (lf 129204361715851) (lf 6862972516317008347180) (lf 129204361715851) (lf 129204361715851)) (node (lf 16174948559) (lf 122609103093808) (lf 16174948559) (lf 16174948559)) (node (lf 62129722499121) (lf 90164517273636) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408255) (lf 1062970465587003460) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4764917767) (lf 116559171977288) (lf 4764917767) (lf 4764917767)) (node (lf 64324987412517) (lf 837765196524503086) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 8707529812508821061644) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 1044926379994939430) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1761431) (lf 8264916049926136627228) (lf 1761431) (lf 1761431)) (node (lf 103916399599773) (lf 1116994970222919738) (lf 103916399599773) (lf 103916399599773)) (node (lf 942183) (lf 7453376395475658784780) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 129749620391984) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 1008906378532012072) (lf 6509830173) (lf 6509830173)) (node (lf 7315529803) (lf 1004411578487455764) (lf 7315529803) (lf 7315529803)) (node (lf 1117024664621465828) (lf 945837291111743508) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3277145) (lf 945859281344299068) (lf 3277145) (lf 3277145))) (node (node (lf 59926403964941) (lf 94566321913900) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211795902611) (lf 1099000916571226162) (lf 118211795902611) (lf 118211795902611)) (node (lf 1085498367919587536) (lf 828752497295687716) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 95668450738216) (lf 8707809069770579001418) (lf 95668450738216) (lf 95668450738216)))) (node (node (node (lf 1155085) (lf 1008919579315667022) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 9150566940944269787182) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 6936741460621285212172) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 936842186350526506) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 8855256896282189807644) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 1080981565829988424) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 9002947933666353479692) (lf 1990819) (lf 1990819)) (node (lf 3391789) (lf 120952453791792) (lf 3391789) (lf 3391789))) (node (node (lf 88255274414894044026257412) (lf 123151745351720) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315431437) (lf 1004417077119418404) (lf 7315431437) (lf 7315431437)) (node (lf 15772246187) (lf 8707809040083765051412) (lf 15772246187) (lf 15772246187)) (node (lf 3211625) (lf 1062952873400926268) (lf 3211625) (lf 3211625))) (node (node (lf 130303739125901) (lf 963864884029227052) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995624981) (lf 1004423675799896124) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 1044925280483311652) (lf 16577880243) (lf 16577880243)) (node (lf 837764099630121004) (lf 1098993765584666706) (lf 837764099630121004) (lf 837764099630121004)))) (node (node (node (lf 1712269) (lf 1117010368419266646) (lf 1712269) (lf 1712269)) (node (lf 16711622839) (lf 131948912115764) (lf 16711622839) (lf 16711622839)) (node (lf 123709890978005) (lf 1062926485121531916) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 93464394498090) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 927836086473162792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117661570228418) (lf 9150593983432754987092) (lf 117661570228418) (lf 117661570228418)) (node (lf 16443613413) (lf 7748371182666264117268) (lf 16443613413) (lf 16443613413)) (node (lf 3391803) (lf 9002857882564526833714) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128487) (lf 1008923970718318632) (lf 57727649128487) (lf 57727649128487)) (node (lf 8191291231262545068174) (lf 1062972118746890278) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 7674593222366639472676) (lf 7584210991) (lf 7584210991)) (node (lf 3375481) (lf 1062960569982206020) (lf 3375481) (lf 3375481))) (node (node (lf 131403384971431) (lf 8043744281021662281772) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 122608834773062) (lf 134704470319253) (lf 134704470319253)) (node (lf 136355885498580) (lf 8560226089090658467876) (lf 136355885498580) (lf 136355885498580)) (lf 95668450951214)))) (node (node (node (node (lf 1204363) (lf 136352529055796) (lf 1204363) (lf 1204363)) (node (lf 133603213598867) (lf 1080959575597154350) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106603593) (lf 122610311200856) (lf 48934106603593) (lf 48934106603593)) (node (lf 66527500640313) (lf 1044926379994775590) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981059645083369476) (lf 954848888546983964) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33539064504365) (lf 1117012562409111604) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471084095537232) (lf 8560136003903971360780) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3219847) (lf 1044936275599491120) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 4832264232) (lf 221207) (lf 221207)) (node (lf 58829979639883) (lf 1004423672578670604) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642281) (lf 7748434233061047418900) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490125) (lf 101160975892536) (lf 3490125) (lf 3490125))) (node (node (lf 8633913990596238000266) (lf 8043564137036567134252) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 63227757764691) (lf 129757338239024) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225344864161882050265136) (lf 990882084149395492) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 783715955829489692) (lf 909835982286176326) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 5033271307) (lf 117660831105096) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864357) (lf 1008901980485648430) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357895706) (lf 6789140486433576091660) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 936839987864404006) (lf 2056315) (lf 2056315))) (node (node (lf 1237141) (lf 783712100559470620) (lf 1237141) (lf 1237141)) (node (lf 516151) (lf 963883575726948424) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 8707754992490189996044) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 1044943972181000240) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 102259413696552) (lf 417827) (lf 417827)) (node (lf 5033730061) (lf 122605479329812) (lf 5033730061) (lf 5033730061)) (node (lf 136355549880548) (lf 1098959680724041748) (lf 136355549880548) (lf 136355549880548)) (node (lf 3375457) (lf 1098981670956597308) (lf 3375457) (lf 3375457))) (node (node (lf 33538393350157) (lf 8264961094718503436332) (lf 33538393350157) (lf 33538393350157)) (node (lf 133605361344659) (lf 1004413779926663224) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 7305757420083579682852) (lf 1990771) (lf 1990771)) (node (lf 116559171977256) (lf 1062960569982320714) (lf 116559171977256) (lf 116559171977256)))) (node (node (node (lf 11611119757) (lf 1008922875703066708) (lf 11611119757) (lf 11611119757)) (node (lf 135802102669479) (lf 9150666020136072118318) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369947) (lf 765688908372852748) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792886373586534460) (lf 1062942977795948586) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627475) (lf 1008892084880998428) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 1117012562409111624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1044912086343942156) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 1044956066809086000) (lf 3162419) (lf 3162419))) (node (node (lf 1368103) (lf 954876376337989672) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1062972118612672548) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194605) (lf 1098959680724205588) (lf 7584194605) (lf 7584194605)) (node (lf 3375473) (lf 909835981346619460) (lf 3375473) (lf 3375473))) (node (node (lf 130304812884109) (lf 1116987273641525292) (lf 130304812884109) (lf 130304812884109)) (node (lf 51133264076869) (lf 122609103093828) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 7674737337554715590692) (lf 2007157) (lf 2007157)) (node (lf 981891932693938220) (lf 1062977062656868440) (lf 981891932693938220) (lf 981891932693938220)))) (node (node (node (lf 5570207763) (lf 119859854671962) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 981897974504865844) (lf 33539064487979) (lf 33539064487979)) (node (lf 123160135155924) (lf 7748434228663000907788) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105473) (lf 8560226092389193351210) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 1008900880973791272) (lf 103914386186389) (lf 103914386186389)) (node (lf 44535120453701) (lf 1080987064193646688) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 747678905225494548) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 1098976173398458418) (lf 3350935) (lf 3350935))) (node (node (lf 57728185999397) (lf 1008926169741606952) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712209) (lf 122606955561002) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 8707610890496253411364) (lf 16175194319) (lf 16175194319)) (node (lf 3506553) (lf 1044949469739221060) (lf 3506553) (lf 3506553))) (node (node (lf 130853629149350) (lf 963864886579478572) (lf 130853629149350) (lf 130853629149350)) (node (lf 134154714497172) (lf 1004417079669555274) (lf 134154714497172) (lf 134154714497172)) (node (lf 8121147479) (lf 1044925280483475492) (lf 8121147479) (lf 8121147479)) (lf 1080959579020197934)))) (node (node (node (node (lf 1597587) (lf 963877534855512118) (lf 1597587) (lf 1597587)) (node (lf 1089973376418857106) (lf 7600878309163263246382) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882121) (lf 1062977070374420584) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445145505848) (lf 8560090982201348735014) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14295408787) (lf 1116978477548240924) (lf 14295408787) (lf 14295408787)) (node (lf 68723570860077) (lf 123153624596532) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471083827036192) (lf 909804095509397516) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178773) (lf 1044938474622779440) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614215221262) (lf 119852807651368) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 1004392886789505044) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487820840) (lf 7305739396888977145876) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457359) (lf 7748542339243313807416) (lf 3457359) (lf 3457359))) (node (node (lf 33538393350187) (lf 783720901484331052) (lf 33538393350187) (lf 33538393350187)) (node (lf 63227623530515) (lf 122607492431922) (lf 63227623530515) (lf 63227623530515)) (node (lf 132507192107217) (lf 6936777502612443775012) (lf 132507192107217) (lf 132507192107217)) (node (lf 963877533110681628) (lf 8560226107782356140102) (lf 963877533110681628) (lf 963877533110681628)))) (node (node (node (lf 11476770955) (lf 131952334995528) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299797) (lf 8265069182209072152622) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675210) (lf 7748371178268217606156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 1044926379995103270) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 9150368772665060474908) (lf 1269787) (lf 1269787)) (node (lf 17181409464) (lf 963886874261880904) (lf 17181409464) (lf 17181409464)) (node (lf 1925351) (lf 909804096448970764) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 1044946171204288560) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 1008908577555300392) (lf 1466531) (lf 1466531)) (node (lf 6241787973) (lf 1004393987374891044) (lf 6241787973) (lf 6241787973)) (node (lf 7181262891) (lf 909808494495481876) (lf 7181262891) (lf 7181262891)) (node (lf 3490145) (lf 7748542341442337062972) (lf 3490145) (lf 3490145))) (node (node (lf 59927477723173) (lf 837764093523214380) (lf 59927477723173) (lf 59927477723173)) (node (lf 8929206032956583854226) (lf 1004423675531460664) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896979) (lf 8560136017098110894116) (lf 7986896979) (lf 7986896979)) (node (lf 123156241842216) (lf 990906273405534288) (lf 123156241842216) (lf 123156241842216)))) (node (node (node (lf 5301985295) (lf 1117009268907638868) (lf 5301985295) (lf 5301985295)) (node (lf 1107986675685179542) (lf 102259413696564) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 68725987057749) (lf 828739301008605196) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 9002812842170206535722) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 981870488995971100) (lf 14698373275) (lf 14698373275)) (node (lf 43435608825863) (lf 123153624596552) (lf 43435608825863) (lf 43435608825863)) (node (lf 7315693637) (lf 9003074034455920082956) (lf 7315693637) (lf 7315693637)) (node (lf 3522869) (lf 1099005860212703280) (lf 3522869) (lf 3522869))) (node (node (lf 100067236438178) (lf 1117005965339246632) (lf 100067236438178) (lf 100067236438178)) (node (lf 100949364644900102929465358) (lf 1004406082137194534) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302051044) (lf 8707908119275567382548) (lf 131957302051044) (lf 131957302051044)) (node (lf 3482023) (lf 1044943972181000260) (lf 3482023) (lf 3482023))) (node (node (lf 1062952877763674252) (lf 8855364991469339918380) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933972254741) (lf 14965997636) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329169461) (lf 8707755005684329529380) (lf 68727329169461) (lf 68727329169461)) (lf 1008913530458210348))) (node (node (node (lf 12013707411) (lf 1117015865977405536) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 963886874261880884) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510666338460) (lf 7305739392490930634764) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658034801) (lf 1044928579018358826) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386137229) (lf 95661001654312) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874311) (lf 1004392886252634124) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 828743699055116308) (lf 16040927463) (lf 16040927463)) (node (lf 3260741) (lf 9002947954557074407474) (lf 3260741) (lf 3260741))) (node (node (lf 1400875) (lf 1080987063388209192) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 1004423674591936554) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040911055) (lf 7674611236765148987428) (lf 16040911055) (lf 16040911055)) (node (lf 3391869) (lf 990907372917112900) (lf 3391869) (lf 3391869))) (node (node (lf 62125695688749) (lf 8855446056262632734764) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106587207) (lf 1044957722653294666) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130743) (lf 8707854084876131860516) (lf 16712130743) (lf 16712130743)) (lf 107214866432052)))) (node (node (node (node (lf 4630618117) (lf 963877535123947578) (lf 4630618117) (lf 4630618117)) (node (lf 33538661834789) (lf 837765193034842158) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769417) (lf 666609715228344332) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956283577) (lf 8707709970787567370278) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175955) (lf 6715389547731715719196) (lf 3691175955) (lf 3691175955)) (node (lf 68723570810909) (lf 1080963973643829302) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 990868890010025996) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 114354578554928) (lf 3326229) (lf 3326229))) (node (node (lf 1237135) (lf 8321925160) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 1004400583371014164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807751488355205353373736) (lf 8707709960891962720276) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342675) (lf 1044936275599753272) (lf 3342675) (lf 3342675))) (node (node (lf 24741897609229) (lf 954857684640104492) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020455122562727954) (lf 1004418177570586674) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303419347153) (lf 7748434241857140441124) (lf 141303419347153) (lf 141303419347153)) (node (lf 1116999920441557020) (lf 8707908146763358076998) (lf 1116999920441557020) (lf 1116999920441557020)))) (node (node (node (lf 11476885643) (lf 13087244360) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 9150539919346505515054) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 9002749775282748817420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 8707908129171172032550) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 981870486713958428) (lf 6107144219) (lf 6107144219)) (node (lf 565315) (lf 1117009263874179144) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9002920912068589207564) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 990906273405468720) (lf 3424553) (lf 3424553))) (node (node (lf 55528357437477) (lf 113254932742184) (lf 55528357437477) (lf 55528357437477)) (node (lf 6241787917) (lf 1004406082002976804) (lf 6241787917) (lf 6241787917)) (node (lf 15906726059) (lf 8707800032884510294036) (lf 15906726059) (lf 15906726059)) (node (lf 3260771) (lf 936852082492309564) (lf 3260771) (lf 3260771))) (node (node (lf 103915460059301) (lf 9150422824656682041388) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327403610195) (lf 1004411581171810364) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 936838887815807012) (lf 16846332147) (lf 16846332147)) (node (lf 94568939159596) (lf 9003056057440805912656) (lf 94568939159596) (lf 94568939159596)))) (node (node (node (lf 11745222795) (lf 1008923977362178134) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136309) (lf 116553870278708) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 936825693676109836) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 7674692304856976687146) (lf 2105567) (lf 2105567))) (node (node (lf 33537050976269) (lf 94561490010152) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630151012359) (lf 8855446074954330406990) (lf 56630151012359) (lf 56630151012359)) (node (lf 6778560549) (lf 6936714443421567451156) (lf 6778560549) (lf 6778560549)) (node (lf 3473719) (lf 7748461271151486107698) (lf 3473719) (lf 3473719))) (node (node (lf 26940786663461) (lf 1008922871206674472) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858300559) (lf 1004418176765280294) (lf 114912858300559) (lf 114912858300559)) (node (lf 130307833233580) (lf 6567788577942053109796) (lf 130307833233580) (lf 130307833233580)) (node (lf 3178869) (lf 945866977925742660) (lf 3178869) (lf 3178869))) (node (node (lf 91277957943850287122169870) (lf 8265096202707324796972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327672045589) (lf 134155384815684) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320661) (lf 8560199067492894195748) (lf 136905641320661) (lf 136905641320661)) (lf 94568939749420))) (node (node (node (lf 12013756563) (lf 131952335093872) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 1117009263874179124) (lf 138001394393259) (lf 138001394393259)) (node (lf 778331) (lf 8707691942095406694412) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 846774590507466800) (lf 17249018081) (lf 17249018081))) (node (node (lf 846763051944411276) (lf 927837185984806952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57730333745221) (lf 1004400582834143244) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 81369766428692) (lf 16040911047) (lf 16040911047)) (node (lf 3260743) (lf 8560280139982768406578) (lf 3260743) (lf 3260743))) (node (node (lf 96218878664843) (lf 131949717749800) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965257) (lf 122607894986800) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 9002776810074652622884) (lf 1974385) (lf 1974385)) (node (lf 3506557) (lf 127550328864836) (lf 3506557) (lf 3506557))) (node (node (lf 1369155862660497448) (lf 1080958476891324460) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 103367511432038939215052822) (lf 122609505861712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 765703199339659302) (lf 16577781943) (lf 16577781943)) (lf 116561319460916))))) (node (node (node (node (node (lf 155655) (lf 136347495333923) (lf 155655) (lf 155655)) (node (lf 92487031319405306755432466) (lf 927837185984856110) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553853078) (lf 1004423677276291154) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528306077753) (lf 936839987327270950) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 819740897712603164) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126003273486385306) (lf 1117010363385823284) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1827031) (lf 7674692288364302270476) (lf 1827031) (lf 1827031)) (node (lf 3162371) (lf 1098976173398310960) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 95665833492520) (lf 270359) (lf 270359)) (node (lf 6107553867) (lf 1004413776973873164) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 801722102096216084) (lf 1908841) (lf 1908841)) (node (lf 3260747) (lf 891813885987291192) (lf 3260747) (lf 3260747))) (node (node (lf 6862972516324592599178) (lf 783720897994670124) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079633) (lf 122609640030256) (lf 16175079633) (lf 16175079633)) (node (lf 62129454063665) (lf 909817289648767012) (lf 62129454063665) (lf 62129454063665)) (node (lf 3441023) (lf 1098999263142838340) (lf 3441023) (lf 3441023)))) (node (node (node (lf 4765048839) (lf 116561319460936) (lf 4765048839) (lf 4765048839)) (node (lf 64324987412501) (lf 927837185985019950) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 6125057699778824273932) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 1098969576328691750) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159251) (lf 8855211860285916020764) (lf 12282159251) (lf 12282159251)) (node (lf 12684992669) (lf 102262903472186) (lf 12684992669) (lf 12684992669)) (node (lf 942187) (lf 7748524300655548481548) (lf 942187) (lf 942187)) (node (lf 3359007) (lf 134148203774000) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 1080963973643681832) (lf 303139) (lf 303139)) (node (lf 5436432397) (lf 1004413777510744084) (lf 5436432397) (lf 5436432397)) (node (lf 131957033582820) (lf 81369766592532) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391835) (lf 103359999148092) (lf 3391835) (lf 3391835))) (node (node (lf 33538393350181) (lf 819749695013699628) (lf 33538393350181) (lf 33538393350181)) (node (lf 120410819158163) (lf 1004406083345154104) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837136) (lf 8560118002699601379364) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 10939170856) (lf 9002956974950468698186) (lf 10939170856) (lf 10939170856)))) (node (node (node (lf 3020136461) (lf 963886879429279828) (lf 3020136461) (lf 3020136461)) (node (lf 101717107957927) (lf 8855446057362144362542) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 7305676342096147333132) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 93464394334250) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361547) (lf 837755297430192156) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 1117010363385823304) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 8707809035685718540300) (lf 1597603) (lf 1597603)) (node (lf 3359023) (lf 127550328864816) (lf 3359023) (lf 3359023))) (node (node (lf 11544076450) (lf 131948912115752) (lf 11544076450) (lf 11544076450)) (node (lf 7315628045) (lf 1004418176631062564) (lf 7315628045) (lf 7315628045)) (node (lf 1941613) (lf 9002956945263654748180) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 1098981670956761148) (lf 3309929) (lf 3309929))) (node (node (lf 103915460010125) (lf 981879282807144492) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327135158341) (lf 1062972120223285308) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 1062939679261229092) (lf 16846315731) (lf 16846315731)) (node (lf 94568939323436) (lf 9003002015344788996178) (lf 94568939323436) (lf 94568939323436)))) (node (node (node (lf 13959807116) (lf 117660831416406) (lf 13959807116) (lf 13959807116)) (node (lf 16711622839) (lf 136347495497780) (lf 16711622839) (lf 16711622839)) (node (lf 123709890977949) (lf 6789203536828359393292) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023647) (lf 7674737340853250474026) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280076) (lf 954857684640038952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 126457663250626) (lf 9150666041026793046100) (lf 126457663250626) (lf 126457663250626)) (node (lf 15906676901) (lf 738671708655091732) (lf 15906676901) (lf 15906676901)) (node (lf 3440955) (lf 891810587452407858) (lf 3440955) (lf 3440955))) (node (node (lf 57728185999399) (lf 1080981565829988392) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297806) (lf 1099000915765919782) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 747687704002871332) (lf 7449731119) (lf 7449731119)) (node (lf 3408249) (lf 1098989367538040900) (lf 3408249) (lf 3408249))) (node (node (lf 131403384971407) (lf 8265105209906579554348) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206549) (lf 1004423676470984774) (lf 134705007206549) (lf 134705007206549)) (node (lf 1117027414004498644) (lf 8707800041680603316260) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 963877534318641198)))) (node (node (node (node (lf 1335435) (lf 10939760692) (lf 1335435) (lf 1335435)) (node (lf 837769598262853778) (lf 1116988373152989230) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882133) (lf 129757338239064) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950943320) (lf 1098969576328527910) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 83418980840616371454885892) (lf 963856087935942684) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 119855089664052) (lf 33539064504349) (lf 33539064504349)) (node (lf 106389051217826615441096736) (lf 8707709956493916209164) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3285391) (lf 1098979471933243440) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 113254932578344) (lf 221199) (lf 221199)) (node (lf 50033081278475) (lf 1044957718492545036) (lf 50033081278475) (lf 50033081278475)) (node (lf 62129453998121) (lf 801722103438393364) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359055) (lf 1062950674377506872) (lf 3359055) (lf 3359055))) (node (node (lf 8633913991695749628042) (lf 8264925065921484406828) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 47834460741651) (lf 134155384815664) (lf 47834460741651) (lf 47834460741651)) (node (lf 111225898279995991998988336) (lf 1044925280483147812) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 107212853116956) (lf 8707773038774536716358) (lf 107212853116956) (lf 107212853116956)))) (node (node (node (lf 5033517067) (lf 119859854393416) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 1080959575597318190) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139091) (lf 6936714439023520940044) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 8560226090190170095654) (lf 8389615731) (lf 8389615731))) (node (node (lf 1515671) (lf 6715398554930970476572) (lf 1515671) (lf 1515671)) (node (lf 516143) (lf 1008919572671742024) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 9002902897670079692812) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 936859778536783920) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 927843783054671912) (lf 1351843) (lf 1351843)) (node (lf 7315628107) (lf 1004423673115541524) (lf 7315628107) (lf 7315628107)) (node (lf 1925227) (lf 7453376399873705295892) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 7453376421863937851452) (lf 3408225) (lf 3408225))) (node (node (lf 59927477755949) (lf 8855256905078282829868) (lf 59927477755949) (lf 59927477755949)) (node (lf 8929206034056162730178) (lf 1004417078461595704) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255348851) (lf 7453331372673524531236) (lf 8255348851) (lf 8255348851)) (node (lf 116561319460904) (lf 8707854105766852788298) (lf 116561319460904) (lf 116561319460904)))) (node (node (node (lf 94568470126730) (lf 1008922877850550356) (lf 94568470126730) (lf 94568470126730)) (node (lf 100617327796375) (lf 1080959576402952238) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 8560054939110678544396) (lf 6241869853) (lf 6241869853)) (node (lf 1056879) (lf 7674647268860702900266) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 1080949679992668188) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 119855089664072) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1062926485121859596) (lf 7852597349) (lf 7852597349)) (node (lf 3375413) (lf 1062970465587003440) (lf 3375413) (lf 3375413))) (node (node (lf 30239724216359) (lf 963883575726948392) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806791) (lf 1099000915631702052) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389500973) (lf 8560280123490093989908) (lf 8389500973) (lf 8389500973)) (node (lf 3408241) (lf 936857579513495620) (lf 3408241) (lf 3408241))) (node (node (lf 846771849111306380) (lf 94566322077740) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327672078421) (lf 122609505796164) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 7748524313849688014884) (lf 68727597867093) (lf 68727597867093)) (node (lf 1008900880973791267) (lf 1099005860212703320) (lf 1008900880973791267) (lf 1008900880973791267)))) (node (node (node (lf 5570453523) (lf 1080987066810892384) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665770) (lf 1008919572671742004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927827197329564) (lf 8707664920497642422284) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067577) (lf 8707800044979138199594) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572230805) (lf 1080958476085461032) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933166964805) (lf 1117024657305698416) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 747678906567671828) (lf 7047274567) (lf 7047274567)) (node (lf 3547567) (lf 7453376416366379712562) (lf 3547567) (lf 3547567))) (node (node (lf 57728186064937) (lf 1080983764853276712) (lf 57728186064937) (lf 57728186064937)) (node (lf 5436465225) (lf 1004411579963850794) (lf 5436465225) (lf 5436465225)) (node (lf 16175194287) (lf 9002758795676143108132) (lf 16175194287) (lf 16175194287)) (node (lf 3187075) (lf 1062963868517138500) (lf 3187075) (lf 3187075))) (node (node (lf 130853629149326) (lf 8265123224305089069100) (lf 130853629149326) (lf 130853629149326)) (node (lf 1098999269653364884) (lf 1004418179181199434) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147447) (lf 1062939679261392932) (lf 8121147447) (lf 8121147447)) (lf 1116988376039227438)))) (node (node (node (node (lf 106663500726410) (lf 1008913531129298998) (lf 106663500726410) (lf 106663500726410)) (node (lf 8929061901273685835922) (lf 8264961095818015064110) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287332425) (lf 1099008066416705644) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955257345633878072) (lf 9002812839971183280166) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14295474325) (lf 85770228793372) (lf 14295474325) (lf 14295474325)) (node (lf 68723570860061) (lf 1117024657037197364) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345474257) (lf 936825693676273676) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195157) (lf 1062952873400696880) (lf 3195157) (lf 3195157))) (node (node (lf 1269911) (lf 123151745187880) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 1004393986301149204) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807456308923179341512744) (lf 7748461254658811691028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490127) (lf 909828285704781880) (lf 3490127) (lf 3490127))) (node (node (lf 26941055131661) (lf 819749693805723692) (lf 26941055131661) (lf 26941055131661)) (node (lf 63228026216531) (lf 1004411580500721714) (lf 63228026216531) (lf 63228026216531)) (node (lf 132507192074449) (lf 801730898189238308) (lf 132507192074449) (lf 132507192074449)) (node (lf 981891931620196380) (lf 9002956972751445442630) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 13624254603) (lf 131954482479176) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 8855364992568851546158) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 738667310608580620) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332443) (lf 1098969576328855590) (lf 8255332443) (lf 8255332443))) (node (node (lf 1946378259) (lf 783712105391308828) (lf 1946378259) (lf 1946378259)) (node (lf 2097340) (lf 981901273039798344) (lf 2097340) (lf 2097340)) (node (lf 1990887) (lf 8117477196528920117260) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 1062960569982206000) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 1080966172666970152) (lf 1351717) (lf 1351717)) (node (lf 7315529797) (lf 122606552743972) (lf 7315529797) (lf 7315529797)) (node (lf 16040960235) (lf 8707773011286746021908) (lf 16040960235) (lf 16040960235)) (node (lf 3514795) (lf 909830484728037436) (lf 3514795) (lf 3514795))) (node (node (lf 59926403915789) (lf 7822257251347178405932) (lf 59926403915789) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 1062972119954849848) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 8707709969688055742500) (lf 7718199347) (lf 7718199347)) (node (lf 131952334995496) (lf 1044949469739286608) (lf 131952334995496) (lf 131952334995496)))) (node (node (node (lf 1171595) (lf 116561319788628) (lf 1171595) (lf 1171595)) (node (lf 1107986125593821334) (lf 954865381221548084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555767837) (lf 846753699786522636) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 9002839863767970807850) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 9150666010240467468316) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687899719) (lf 1117024657037197384) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693605) (lf 6125057704176870785044) (lf 7315693605) (lf 7315693605)) (node (lf 3359031) (lf 828760192534904882) (lf 3359031) (lf 3359031))) (node (node (lf 126455515504802) (lf 113258019799080) (lf 126455515504802) (lf 126455515504802)) (node (lf 100949364644900102929432590) (lf 122606687125542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152620) (lf 9003056024455457079316) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3506545) (lf 1062958370958917700) (lf 3506545) (lf 3506545))) (node (node (lf 1062952877763625100) (lf 9150512896649229615148) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327403610133) (lf 122610311200836) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187077582389332) (lf 9002902910864219226148) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 1080958479508570156))) (node (node (node (lf 14161191059) (lf 123158389555296) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648923) (lf 981901273039798324) (lf 103916399648923) (lf 103916399648923)) (node (lf 123160135106716) (lf 7453313345080875483148) (lf 123160135106716) (lf 123160135106716)) (node (lf 8658034785) (lf 1062942977796276266) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 819750793317302312) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745223) (lf 1004393985764278284) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 846758097833033748) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 9002956961756329164850) (lf 3293509) (lf 3293509))) (node (node (lf 32438747504683) (lf 1117015860944044072) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434569) (lf 1062972119015325738) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911023) (lf 765702102512386084) (lf 16040911023) (lf 16040911023)) (node (lf 3416479) (lf 1062964968028782660) (lf 3416479) (lf 3416479))) (node (node (lf 62125695688745) (lf 9150593961442522431532) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426915254355) (lf 1062972121162809418) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880279) (lf 9003001990056021557284) (lf 16577880279) (lf 16577880279)) (lf 13086818356)))) (node (node (node (node (lf 2483200005) (lf 1008913531397734458) (lf 2483200005) (lf 2483200005)) (node (lf 33538661834773) (lf 8264979110216524578862) (lf 33538661834773) (lf 33538661834773)) (node (lf 12691792317210438565960) (lf 7305577262904345001996) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905641238713) (lf 9002857875967457067046) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 774704902646890524) (lf 5838921751) (lf 5838921751)) (node (lf 68723570745373) (lf 8855446061760190873654) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 1044912086343778316) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 5906137136) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 100060390408232) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 1004403881905946644) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803303) (lf 9002857866071852417044) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424599) (lf 1062950674377670712) (lf 3424599) (lf 3424599))) (node (node (lf 59926403964965) (lf 1008900880973856812) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222074355730) (lf 122607492595762) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303419314385) (lf 801730899531415588) (lf 141303419314385) (lf 141303419314385)) (node (lf 107212853706780) (lf 936859779073704010) (lf 107212853706780) (lf 107212853706780)))) (node (node (node (lf 13624369291) (lf 954876381639639118) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 8265105211006091182126) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 8560036924712169029644) (lf 1810525) (lf 1810525)) (node (lf 1130536563082215610) (lf 9003056034351061729318) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 3959644179) (lf 1008892084880834588) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 116556554731592) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 936825694213242892) (lf 1925315) (lf 1925315)) (node (lf 3506473) (lf 1044949469739221040) (lf 3506473) (lf 3506473))) (node (node (lf 88255274414894044227608610) (lf 116553870278696) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7315529741) (lf 122606552907812) (lf 7315529741) (lf 7315529741)) (node (lf 16040943819) (lf 9002947938064399990804) (lf 16040943819) (lf 16040943819)) (node (lf 3309923) (lf 8560226102284798001212) (lf 3309923) (lf 3309923))) (node (node (lf 95119232770189) (lf 837764097012875308) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972369429) (lf 1004413780195098684) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 945846087204765732) (lf 16443662547) (lf 16443662547)) (node (lf 107213926858796) (lf 9003074071839315427408) (lf 107213926858796) (lf 107213926858796)))) (node (node (node (lf 13892968591) (lf 1080981571400237142) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136297) (lf 117653516124212) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241820701) (lf 76971719917580) (lf 6241820701) (lf 6241820701)) (node (lf 2056439) (lf 8560136020396645777450) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 819749693805658152) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 9150666037728258162766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 738671707312914452) (lf 15906709733) (lf 15906709733)) (node (lf 3506487) (lf 9002839868166017318962) (lf 3506487) (lf 3506487))) (node (node (lf 31338833174565) (lf 1080980466318344232) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405666967751) (lf 122606687289382) (lf 131405666967751) (lf 131405666967751)) (node (lf 131957302001836) (lf 6789149506826970382372) (lf 131957302001836) (lf 131957302001836)) (node (lf 3277173) (lf 111056580591684) (lf 3277173) (lf 3277173))) (node (node (lf 91277957943850287122137102) (lf 8855392013067104190508) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135043605) (lf 1004413780866187334) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 8707773020082839044132) (lf 136905641205973) (lf 136905641205973)) (lf 95668450787374))) (node (node (node (lf 14161240211) (lf 136352529088632) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 116556554731572) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 9002839847275296391180) (lf 778327) (lf 778327)) (node (lf 2105593) (lf 97861098684464) (lf 2105593) (lf 2105593))) (node (node (lf 990878240020267148) (lf 963865983540641832) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333810761) (lf 1004403881369075724) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 990873288056373268) (lf 16040911015) (lf 16040911015)) (node (lf 3293511) (lf 8707854092572713254962) (lf 3293511) (lf 3293511))) (node (node (lf 129204361732267) (lf 136347764326440) (lf 129204361732267) (lf 129204361732267)) (node (lf 7584096337) (lf 122608163455024) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 801730896981262372) (lf 62129856946281) (lf 62129856946281)) (node (lf 3539325) (lf 129749620555844) (lf 3539325) (lf 3539325))) (node (node (lf 1466419) (lf 1116987273910353964) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 1004423677142073424) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 8707628905994274553894) (lf 16577650871) (lf 16577650871)) (lf 117660831105076))))) (node (node (node (node (node (lf 155659) (lf 136350381572148) (lf 155659) (lf 155659)) (node (lf 102816619585683) (lf 954858784151732270) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 1062972121699680338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528305946681) (lf 91265371078694) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981046450943836164) (lf 837755296490520604) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126002723126591642) (lf 1008926169741606964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827023) (lf 7748479264659274694668) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 936849882931986480) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 100059182432296) (lf 270351) (lf 270351)) (node (lf 7181295691) (lf 1004418175020449804) (lf 7181295691) (lf 7181295691)) (node (lf 57731273269289) (lf 7305712375291212873748) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342667) (lf 909828284765208632) (lf 3342667) (lf 3342667))) (node (node (lf 8633913991695816810658) (lf 7600842279266732589100) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131956429430990) (lf 14965997616) (lf 131956429430990) (lf 131956429430990)) (node (lf 111225898279995991999184976) (lf 936838887815643172) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3506559) (lf 1062977062656868420) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9666409167489918418951) (lf 117653516124195) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 33538930286629) (lf 954858784151896110) (lf 33538930286629) (lf 33538930286629)) (node (lf 67626072694859) (lf 6272631652368769122316) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315186360) (lf 8560181054193896308774) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642899) (lf 9150359765465805717532) (lf 14429642899) (lf 14429642899)) (node (lf 103916332482716) (lf 8855446063959214129210) (lf 103916332482716) (lf 103916332482716)) (node (lf 106994141370981130044981282) (lf 891789697939456012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 936857579513495600) (lf 3490079) (lf 3490079))) (node (node (lf 319523) (lf 1116992771199516712) (lf 319523) (lf 319523)) (node (lf 6241738821) (lf 1004417076045676564) (lf 6241738821) (lf 6241738821)) (node (lf 136355080093924) (lf 990873288056537108) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490139) (lf 1044938474622844988) (lf 3490139) (lf 3490139))) (node (node (lf 26941055082509) (lf 7600878308063751618604) (lf 26941055082509) (lf 26941055082509)) (node (lf 133604958691475) (lf 122607895085112) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731804368) (lf 8707691955289546227748) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 100066497314856) (lf 990902974870650954) (lf 100066497314856) (lf 100066497314856)))) (node (node (node (lf 10537246859) (lf 963886881576763476) (lf 10537246859) (lf 10537246859)) (node (lf 101717107957911) (lf 9150593962542034059310) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869909) (lf 7674611223571009454092) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 990885382684278826) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 954848888547246108) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 1008926169741606984) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 9002956940865608237068) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211569) (lf 129749620555824) (lf 3211569) (lf 3211569))) (node (node (lf 15302172834) (lf 136347495497768) (lf 15302172834) (lf 15302172834)) (node (lf 12249124504285802479628) (lf 122606553071652) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8389533805) (lf 1044916484390453268) (lf 8389533805) (lf 8389533805)) (node (lf 3342697) (lf 9003002003250161090620) (lf 3342697) (lf 3342697))) (node (node (lf 130304812884133) (lf 1008900880974020652) (lf 130304812884133) (lf 130304812884133)) (node (lf 46734814781461) (lf 1099000917242314812) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 1098968476817063972) (lf 16846315699) (lf 16846315699)) (node (lf 107213927022636) (lf 1044956066809086040) (lf 107213927022636) (lf 107213927022636)))) (node (node (node (lf 1204243) (lf 1008926176385433690) (lf 1204243) (lf 1204243)) (node (lf 2039993) (lf 8322089012) (lf 2039993) (lf 2039993)) (node (lf 121510733455517) (lf 6936777489418304241676) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 891806190613872682) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 963864884028997672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 126458200121538) (lf 1080983765658763354) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443547813) (lf 8560027921910960783380) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 945853783786160178) (lf 3506491) (lf 3506491))) (node (node (lf 31339370061861) (lf 1117010363385823272) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125265038) (lf 1004400584847409194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 8117315080136474017828) (lf 16175194347) (lf 16175194347)) (node (lf 3424633) (lf 114355115524164) (lf 3424633) (lf 3424633))) (node (node (lf 131403384938639) (lf 8855401020266358947884) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184283858) (lf 1062972120894373958) (lf 134155184283858) (lf 134155184283858)) (node (lf 134706416615636) (lf 9002947946860493013028) (lf 134706416615636) (lf 134706416615636)) (lf 1008901984982138926)))) (node (node (node (node (lf 1597579) (lf 13087244340) (lf 1597579) (lf 1597579)) (node (lf 1089973376620322978) (lf 95665833541678) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 53332287348809) (lf 134155384815704) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950943288) (lf 6936777503711955402790) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981059645553156100) (lf 1008892084880736284) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 68723570860085) (lf 1080987063388209204) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095537184) (lf 9002857861673805905932) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 103358656905264) (lf 3326211) (lf 3326211))) (node (node (lf 778267) (lf 116553870114856) (lf 778267) (lf 778267)) (node (lf 58829979607051) (lf 1062972117002059788) (lf 58829979607051) (lf 58829979607051)) (node (lf 66527500509225) (lf 8560090972305744085012) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408207) (lf 7453376419664914595896) (lf 3408207) (lf 3408207))) (node (node (lf 1417261) (lf 8855220876281263800364) (lf 1417261) (lf 1417261)) (node (lf 63228026200147) (lf 1004403883919212594) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279994892218925104) (lf 1062939679261065252) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 107212853280796) (lf 9002920943954426413126) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 9597722763) (lf 123156241842248) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 1116988373153153070) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439131) (lf 7305649320498383061004) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615723) (lf 9002947947960004640806) (lf 8389615723) (lf 8389615723))) (node (node (lf 1515669) (lf 783712101901647900) (lf 1515669) (lf 1515669)) (node (lf 17248526521) (lf 1080977167783411784) (lf 17248526521) (lf 17248526521)) (node (lf 1876163) (lf 7674755338759085572108) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 111056580591664) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 954865381221548072) (lf 1368227) (lf 1368227)) (node (lf 6241738765) (lf 1062972117538930708) (lf 6241738765) (lf 6241738765)) (node (lf 7315742795) (lf 9002902902068126203924) (lf 7315742795) (lf 7315742795)) (node (lf 3440993) (lf 891816086218522684) (lf 3440993) (lf 3440993))) (node (node (lf 59926672416781) (lf 9150404810258172526636) (lf 59926672416781) (lf 59926672416781)) (node (lf 8043744303020015894674) (lf 1004418177973239864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 7674692301558441803812) (lf 7852679251) (lf 7852679251)) (node (lf 117660831105064) (lf 8707908148962381332554) (lf 117660831105064) (lf 117660831105064)))) (node (node (node (lf 5301723147) (lf 1080980471888609364) (lf 5301723147) (lf 5301723147)) (node (lf 828762948696850582) (lf 1116988373421981742) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 68725718605853) (lf 8707628891700623392780) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007735) (lf 801734198066298922) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 1116978477548503068) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 1080987063388209224) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 8707854071681992327180) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 1098999263142838320) (lf 3391797) (lf 3391797))) (node (node (lf 88859811120685952419553314) (lf 1008919572671741992) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028197556295) (lf 1004400584578973734) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507057873069) (lf 8707854076080038838292) (lf 132507057873069) (lf 132507057873069)) (node (lf 3441009) (lf 945864778902454340) (lf 3441009) (lf 3441009))) (node (node (lf 1062952877763674276) (lf 7896134299634698403884) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 51133264076821) (lf 115454224400447) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867061) (lf 891802892078989348) (lf 68727597867061) (lf 68727597867061)) (node (lf 1008900885470511148) (lf 9003056064037875679324) (lf 1008900885470511148) (lf 1008900885470511148)))) (node (node (node (lf 10134659219) (lf 1080987068958376032) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 1080977167783411764) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 6936804511016068513804) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067569) (lf 9002947950159027896362) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386186381) (lf 1116987273641295912) (lf 103914386186381) (lf 103914386186381)) (node (lf 57729259987013) (lf 122606687084582) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 747678907909849108) (lf 7047274535) (lf 7047274535)) (node (lf 3178821) (lf 9002902918560800620594) (lf 3178821) (lf 3178821))) (node (node (lf 10920940896786378440740) (lf 1117012562409111592) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6510223439) (lf 1004413778987139114) (lf 6510223439) (lf 6510223439)) (node (lf 16040943823) (lf 765702099828031524) (lf 16040943823) (lf 16040943823)) (node (lf 3219847) (lf 1098992666072973380) (lf 3219847) (lf 3219847))) (node (node (lf 130853629116558) (lf 8855419034664868462636) (lf 130853629116558) (lf 130853629116558)) (node (lf 134155184283796) (lf 122609103208522) (lf 134155184283796) (lf 134155184283796)) (node (lf 7986667575) (lf 1098968476817227812) (lf 7986667575) (lf 7986667575)) (lf 95668451377198)))) (node (node (node (node (lf 1409392645) (lf 1080963977066709046) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579237) (lf 9150404811357684154414) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769429) (lf 666609713886167052) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775554745) (lf 828753596807315494) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558702747794) (lf 6420241642551826022428) (lf 116558702747794) (lf 116558702747794)) (node (lf 33538661785629) (lf 136347764326452) (lf 33538661785629) (lf 33538661785629)) (node (lf 140752589668572) (lf 945832893065232396) (lf 140752589668572) (lf 140752589668572)) (node (lf 3277077) (lf 108856349327408) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 131948911951912) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 1004396185324437524) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751456828358694338600) (lf 828743701202665492) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162451) (lf 8707773031077955321912) (lf 3162451) (lf 3162451))) (node (node (lf 59926672416811) (lf 94562832252972) (lf 59926672416811) (lf 59926672416811)) (node (lf 102157552558725185994768402) (lf 1004413779524010034) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303419347177) (lf 7305712384087305895972) (lf 141303419347177) (lf 141303419347177)) (node (lf 1008892084880957468) (lf 990900775847395398) (lf 1008892084880957468) (lf 1008892084880957468)))) (node (node (node (lf 11476787339) (lf 136350381572168) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 9150512897748741242926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675162) (lf 8560027917512914272268) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 8560280133385698639910) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378251) (lf 85766739230748) (lf 1946378251) (lf 1946378251)) (node (lf 2097336) (lf 1008922871206674504) (lf 2097336) (lf 2097336)) (node (lf 1892547) (lf 8560199054298754662412) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 1098989367538040880) (lf 3211559) (lf 3211559))) (node (node (lf 29140078370853) (lf 1116994970222805032) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436383245) (lf 1004400584444756004) (lf 5436383245) (lf 5436383245)) (node (lf 16846266603) (lf 936830092259754004) (lf 16846266603) (lf 16846266603)) (node (lf 3539297) (lf 8707773033276978577468) (lf 3539297) (lf 3539297))) (node (node (lf 59927477723149) (lf 8264979109117012951084) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 1099000916973879352) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 9002857874867945439268) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 136350381572136) (lf 1062963868517204048) (lf 136350381572136) (lf 136350381572136)))) (node (node (node (lf 1433743) (lf 981902379597906006) (lf 1433743) (lf 1433743)) (node (lf 1515577) (lf 1116994970222805044) (lf 1515577) (lf 1515577)) (node (lf 8389402717) (lf 76970377740300) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 7305757423382114566186) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 1080949680798302236) (lf 1286173) (lf 1286173)) (node (lf 47833655336967) (lf 131949717749832) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 738671705970737172) (lf 7852564549) (lf 7852564549)) (node (lf 3408183) (lf 7305739413381651562546) (lf 3408183) (lf 3408183))) (node (node (lf 126456052375714) (lf 963886874261880872) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912858300615) (lf 1004411579695415334) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080994218402152620) (lf 6272640672762163413028) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539313) (lf 1098987168514752580) (lf 3539313) (lf 3539313))) (node (node (lf 1433647) (lf 927836089560449068) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 127558314950724) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434528969722038816768052) (lf 7748542328248197529636) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 1116987276527599660))) (node (node (node (lf 12013723795) (lf 1117024659922944112) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 1008922871206674484) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 7748461250260765179916) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 1098971775352111146) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719730837) (lf 837765192095219752) (lf 121508719730837) (lf 121508719730837)) (node (lf 48933703852101) (lf 1004396184787566604) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257863) (lf 81368424251412) (lf 15638257863) (lf 15638257863)) (node (lf 3342661) (lf 1044932977064869938) (lf 3342661) (lf 3342661))) (node (node (lf 90068884532266470469812234) (lf 123153624596520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 1099000916034355242) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 8560054952304818077732) (lf 16040714415) (lf 16040714415)) (node (lf 3441021) (lf 1098993765584617540) (lf 3441021) (lf 3441021))) (node (node (lf 62125695672361) (lf 1008900882853265452) (lf 62125695672361) (lf 62125695672361)) (node (lf 65426915254343) (lf 1099000918181838922) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880247) (lf 8707908128071660404772) (lf 16577880247) (lf 16577880247)) (lf 113262784528436)))) (node (node (node (node (lf 4630683653) (lf 102265521143866) (lf 4630683653) (lf 4630683653)) (node (lf 64325524299827) (lf 8855274920576303972398) (lf 64325524299827) (lf 64325524299827)) (node (lf 12691900403601495457864) (lf 7453151215494289850380) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303956185273) (lf 91265371242534) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237139) (lf 7822194192156302082076) (lf 1237139) (lf 1237139)) (node (lf 12685107373) (lf 1008908577555415098) (lf 12685107373) (lf 12685107373)) (node (lf 942181) (lf 1062926485121695756) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 120952453627952) (lf 3440925) (lf 3440925))) (node (node (lf 1826959) (lf 927841584031383592) (lf 1826959) (lf 1826959)) (node (lf 5436432453) (lf 1004406080929234964) (lf 5436432453) (lf 5436432453)) (node (lf 136905372803301) (lf 891794094777991188) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490135) (lf 891816085010546748) (lf 3490135) (lf 3490135))) (node (node (lf 33538124898317) (lf 1080958476085526572) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953392339) (lf 1004423675128807474) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464107210014928) (lf 8560090981101837107236) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 94568939094056) (lf 8117504252211544850506) (lf 94568939094056) (lf 94568939094056)))) (node (node (node (lf 13624500363) (lf 954876383787122766) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855654) (lf 9150548926545760272430) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817045) (lf 8707610877302113878028) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084797) (lf 846770192460939306) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3959644171) (lf 1116978477548339228) (lf 3959644171) (lf 3959644171)) (node (lf 614467) (lf 981902372551442504) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 8117504218126684389388) (lf 1925283) (lf 1925283)) (node (lf 3522857) (lf 1062963868517138480) (lf 3522857) (lf 3522857))) (node (node (lf 88255274378863047984037892) (lf 117653516124200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7315628101) (lf 1004411579561197604) (lf 7315628101) (lf 7315628101)) (node (lf 16040943787) (lf 945837291514511380) (lf 16040943787) (lf 16040943787)) (node (lf 3342691) (lf 8707800054874742849596) (lf 3342691) (lf 3342691))) (node (node (lf 103915460059277) (lf 927836086473392172) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132995625029) (lf 1004418178241675324) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 90165859614756) (lf 16443662515) (lf 16443662515)) (node (lf 819749701120606252) (lf 1044950569250914386) (lf 819749701120606252) (lf 819749701120606252)))) (node (node (node (lf 1171597) (lf 1117010363385823267) (lf 1171597) (lf 1171597)) (node (lf 66524279119913) (lf 119852807815220) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718556701) (lf 990868890009862156) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 8707709972986590625834) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 837764092583575592) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 8265105231896812109908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443580645) (lf 7305649324896429572116) (lf 16443580645) (lf 16443580645)) (node (lf 3522871) (lf 846774592386596914) (lf 3522871) (lf 3522871))) (node (node (lf 57727112241189) (lf 1117009263874179112) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967695) (lf 1004423674323501094) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 747687702660694052) (lf 1957999) (lf 1957999)) (node (lf 3309941) (lf 990902974870536260) (lf 3309941) (lf 3309941))) (node (node (lf 91277957943849737030778894) (lf 9150539918246993887276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134705007206611) (lf 1004417079401119814) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117027414004498644) (lf 9002920925262728740900) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 819750800632234030))) (node (node (node (lf 14161436819) (lf 774704900767809564) (lf 14161436819) (lf 14161436819)) (node (lf 846779546229620890) (lf 981902372551442484) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 778319) (lf 846753700323491852) (lf 778319) (lf 778319)) (node (lf 17248952545) (lf 945853783786012720) (lf 17248952545) (lf 17248952545))) (node (node (lf 990895282651873428) (lf 1008901980485435432) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12101532535098593321030) (lf 1004406080392364044) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577781959) (lf 1044916484390125588) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 9003056040948131495986) (lf 3457353) (lf 3457353))) (node (node (lf 102815948431499) (lf 783720896652492844) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192777) (lf 14965833776) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695761) (lf 828752495148138532) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359103) (lf 134148203937860) (lf 3359103) (lf 3359103))) (node (node (lf 32439284441139) (lf 819750793317351470) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951430) (lf 1044957723055947856) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9150697582724241866934) (lf 801731996492890150) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 119859854393396))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136347495456820) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 133603213631667) (lf 1008901980485484590) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287348821) (lf 1099000918718709842) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926621024345) (lf 990883183661023270) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10182981059645553156114) (lf 85766739132444) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1548349) (lf 1080983764853276724) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 846753701665669132) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 101160975794224) (lf 3195139) (lf 3195139))) (node (node (lf 516129) (lf 102258474123304) (lf 516129) (lf 516129)) (node (lf 7181393995) (lf 122604942458892) (lf 7181393995) (lf 7181393995)) (node (lf 66528037642313) (lf 7674647256766074994708) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391821) (lf 945857082321043512) (lf 3391821) (lf 3391821))) (node (node (lf 8633859947400709554314) (lf 7822203208151649861676) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 122610311200816) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991999184944) (lf 90165859450916) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539327) (lf 1099008059235991620) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2885787659) (lf 117658683621448) (lf 2885787659) (lf 2885787659)) (node (lf 31339638464533) (lf 963865983540854830) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 738667307924226060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410180968632) (lf 8560199068592405823526) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429905047) (lf 774704906136551452) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 9150666026733141884986) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 8560181039900245147660) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 108857557303344) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 100063880069160) (lf 352291) (lf 352291)) (node (lf 7315480645) (lf 1004418175557320724) (lf 7315480645) (lf 7315480645)) (node (lf 136355549880550) (lf 1062930883168206868) (lf 136355549880550) (lf 136355549880550)) (node (lf 3318163) (lf 1062952873400762428) (lf 3318163) (lf 3318163))) (node (node (lf 59926672416805) (lf 7822239236948668891180) (lf 59926672416805) (lf 59926672416805)) (node (lf 133605092909203) (lf 1004411580903374904) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153054011597586640) (lf 9002839860469435924516) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 10939334696) (lf 1044946171204403274) (lf 10939334696) (lf 10939334696)))) (node (node (node (lf 11610988683) (lf 981901280086278228) (lf 11610988683) (lf 11610988683)) (node (lf 101717107859607) (lf 1008901982364893230) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 7748398199865981878284) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672121417788) (lf 1044928579018031146) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 981870486714122268) (lf 14698127515) (lf 14698127515)) (node (lf 5704851525) (lf 1080983764853276744) (lf 5704851525) (lf 5704851525)) (node (lf 1876069) (lf 990868890010189836) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 134148203937840) (lf 3244337) (lf 3244337))) (node (node (lf 125355869642914) (lf 8322089000) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285802430476) (lf 1004423674189283364) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 68727060930605) (lf 1062930883168370708) (lf 68727060930605) (lf 68727060930605)) (node (lf 3285391) (lf 8707908141265799938108) (lf 3285391) (lf 3285391))) (node (node (lf 130303739076749) (lf 1080958476085690412) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135158293) (lf 122608834625604) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 7453376408669798318116) (lf 16309182643) (lf 16309182643)) (node (lf 963877534184423468) (lf 1062970465587003480) (lf 963877534184423468) (lf 963877534184423468)))) (node (node (node (lf 3422724115) (lf 1117012567442522202) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 963883575726948404) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 7305712370893166362636) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058960071049438) (lf 936842186887659562) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 85837127663781805736230924) (lf 981879282806915112) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035945575865442498) (lf 9150666047623862812768) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 9002749779680795328532) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 97862441009202) (lf 3522875) (lf 3522875))) (node (node (lf 57727649128485) (lf 117656066375720) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092016033906830) (lf 1004406082405629994) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 8560036937906308562980) (lf 16175194343) (lf 16175194343)) (node (lf 3449251) (lf 990906273405468740) (lf 3449251) (lf 3449251))) (node (node (lf 96218677297294) (lf 9150548925446248644652) (lf 96218677297294) (lf 96218677297294)) (node (lf 120960574963860) (lf 1099000917913403462) (lf 120960574963860) (lf 120960574963860)) (node (lf 136355885383892) (lf 990882084149723172) (lf 136355885383892) (lf 136355885383892)) (lf 1008913530592428078)))) (node (node (node (node (lf 1335443) (lf 107214598111286) (lf 1335443) (lf 1335443)) (node (lf 1089971177395601554) (lf 819750794525327406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 66526963769431) (lf 1062972122370768988) (lf 66526963769431) (lf 66526963769431)) (node (lf 113643749955258445950812216) (lf 7674647266661679644710) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312403) (lf 1080949679992406044) (lf 10537312403) (lf 10537312403)) (node (lf 33539064438813) (lf 1117015860944044084) (lf 33539064438813) (lf 33539064438813)) (node (lf 106390194929471084095471648) (lf 891789696731480076) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457287) (lf 990895278289027120) (lf 3457287) (lf 3457287))) (node (node (lf 778263) (lf 117653515960360) (lf 778263) (lf 778263)) (node (lf 99740291233317385788735498) (lf 1099000914021089292) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820872) (lf 9002812830075578630164) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440975) (lf 891813887195267128) (lf 3440975) (lf 3440975))) (node (node (lf 26941055131685) (lf 9150368781461153497132) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033483997203) (lf 1004406082942500914) (lf 50033483997203) (lf 50033483997203)) (node (lf 132507192107241) (lf 1098968476816900132) (lf 132507192107241) (lf 132507192107241)) (node (lf 954870333855924252) (lf 936857580050448454) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 10403029131) (lf 123158389325896) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299813) (lf 95665833705518) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733373595) (lf 7674584201973245181964) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 990883183661350950) (lf 8389615707) (lf 8389615707))) (node (node (lf 12349259924) (lf 8855220867485170778140) (lf 12349259924) (lf 12349259924)) (node (lf 1540280) (lf 1117005965339246664) (lf 1540280) (lf 1540280)) (node (lf 1876131) (lf 7748542315054057996300) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 990902974870536240) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 981886979388424232) (lf 1400995) (lf 1400995)) (node (lf 7315480589) (lf 1099000914557960212) (lf 7315480589) (lf 7315480589)) (node (lf 7315742763) (lf 7748542319452104507412) (lf 7315742763) (lf 7315742763)) (node (lf 3473761) (lf 8707755018878469062716) (lf 3473761) (lf 3473761))) (node (node (lf 33538124849165) (lf 819749698503360556) (lf 33538124849165) (lf 33538124849165)) (node (lf 8929188018558074372242) (lf 122607895248952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 846766895805202468) (lf 7852679219) (lf 7852679219)) (node (lf 119859854393384) (lf 9003074068540780544074) (lf 119859854393384) (lf 119859854393384)))) (node (node (node (lf 5301723143) (lf 1117009266760155220) (lf 5301723143) (lf 5301723143)) (node (lf 1107986675685277846) (lf 1116992771199516724) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510321749) (lf 9002776796880513089548) (lf 6510321749) (lf 6510321749)) (node (lf 1007727) (lf 8707664936990316838954) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 85770229055516) (lf 14698111115) (lf 14698111115)) (node (lf 56630151028807) (lf 1117015860944044104) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258149) (lf 8707908114877520871436) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 1062977062656868400) (lf 3424565) (lf 3424565))) (node (node (lf 88859811084653856798556166) (lf 1080977167783411752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 1004403883113906214) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823917) (lf 9003001981259928535060) (lf 132507057823917) (lf 132507057823917)) (node (lf 3457393) (lf 108857557303364) (lf 3457393) (lf 3457393))) (node (node (lf 1062944631225090188) (lf 8265069181109560524844) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327403610181) (lf 122609640030276) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 8560181053094384680996) (lf 66528305913909) (lf 66528305913909)) (lf 1008900880973979692))) (node (node (node (lf 10403094675) (lf 1117015863829921888) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1117005965339246644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123160135155868) (lf 828739301813977100) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067553) (lf 990885382684606506) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730843) (lf 94566321848360) (lf 121508719730843) (lf 121508719730843)) (node (lf 48933703852103) (lf 1004384090159480844) (lf 48933703852103) (lf 48933703852103)) (node (lf 6912794663) (lf 801722100888240148) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 7748542335944778924082) (lf 3195205) (lf 3195205))) (node (node (lf 10920940896786848227364) (lf 119855089664040) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7583965263) (lf 122606955724842) (lf 7583965263) (lf 7583965263)) (node (lf 16040943791) (lf 6936741473815424745508) (lf 16040943791) (lf 16040943791)) (node (lf 3375485) (lf 115454627168324) (lf 3375485) (lf 3375485))) (node (node (lf 26941189365801) (lf 9150566939844758159404) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 1004423676739420234) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 8560280132286187012132) (lf 16712130775) (lf 16712130775)) (lf 102265520603188)))) (node (node (node (node (lf 2483134469) (lf 107214866546746) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579221) (lf 819750798014988334) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426865737) (lf 6936642381429482881036) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775456441) (lf 8560118003799113007142) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 774704901304713244) (lf 1237015) (lf 1237015)) (node (lf 68723570810925) (lf 1008906378532159542) (lf 68723570810925) (lf 68723570810925)) (node (lf 140752589668560) (lf 76971720081420) (lf 140752589668560) (lf 140752589668560)) (node (lf 3293461) (lf 111055641018416) (lf 3293461) (lf 3293461))) (node (node (lf 1826971) (lf 136347495333928) (lf 1826971) (lf 1826971)) (node (lf 1053955576127045770) (lf 122605479002132) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751488355205487591464) (lf 846758099712180244) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277139) (lf 936849883469054008) (lf 3277139) (lf 3277139))) (node (node (lf 33538124898341) (lf 927836086473228332) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438002440724053245970) (lf 1004417078058942514) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507057856721) (lf 7674647265562168016932) (lf 132507057856721) (lf 132507057856721)) (node (lf 1008913529384468508) (lf 1044943972181147718) (lf 1008913529384468508) (lf 1008913529384468508)))) (node (node (node (lf 13624270987) (lf 136352529055816) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 927837189072076846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029609626) (lf 8707601870102859120652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 9003001991155533185062) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 954848888547082268) (lf 3959660571) (lf 3959660571)) (node (lf 1597507) (lf 1080980466318344264) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 8707773006888699510796) (lf 1892515) (lf 1892515)) (node (lf 3227943) (lf 114355115524144) (lf 3227943) (lf 3227943))) (node (node (lf 24741763391493) (lf 102262903357480) (lf 24741763391493) (lf 24741763391493)) (node (lf 7315628113) (lf 1004403882979688484) (lf 7315628113) (lf 7315628113)) (node (lf 15906726091) (lf 8560226080294565445652) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 9002920938456868274236) (lf 3162467) (lf 3162467))) (node (node (lf 90673421238059478307651596) (lf 8855274919476792344620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972369477) (lf 122608163520572) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 891802890871013412) (lf 16577896691) (lf 16577896691)) (node (lf 783720904101576748) (lf 1098992666073038928) (lf 783720904101576748) (lf 783720904101576748)))) (node (node (node (lf 1695887) (lf 1008923975214694486) (lf 1695887) (lf 1695887)) (node (lf 31339772813353) (lf 113254932742196) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321693) (lf 909804095509233676) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 7453331375972059414570) (lf 2105583) (lf 2105583))) (node (node (lf 33537051025421) (lf 783720896249823272) (lf 33537051025421) (lf 33537051025421)) (node (lf 56629748359175) (lf 136347764326472) (lf 56629748359175) (lf 56629748359175)) (node (lf 7852564517) (lf 6567779561946705330196) (lf 7852564517) (lf 7852564517)) (node (lf 3424567) (lf 7453313365971596410930) (lf 3424567) (lf 3424567))) (node (node (lf 1035927981531652258) (lf 981901273039798312) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405666967755) (lf 1004413778718703654) (lf 131405666967755) (lf 131405666967755)) (node (lf 131957302050988) (lf 747687701318516772) (lf 131957302050988) (lf 131957302050988)) (node (lf 3539315) (lf 936859778536783940) (lf 3539315) (lf 3539315))) (node (node (lf 26941189349415) (lf 7896161321232462676012) (lf 26941189349415) (lf 26941189349415)) (node (lf 51132995510293) (lf 129757338239044) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187076642734132) (lf 909817290588504100) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 1116999921515298860))) (node (node (node (lf 14161207443) (lf 1117024662070427760) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 1080980466318344244) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 828739303156154380) (lf 794719) (lf 794719)) (node (lf 17249018097) (lf 8707908131370195288106) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730829) (lf 95662343831592) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729796874309) (lf 122604942131212) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 936830091722620948) (lf 15638257831) (lf 15638257831)) (node (lf 3162439) (lf 1098976173398622258) (lf 3162439) (lf 3162439))) (node (node (lf 102816082665643) (lf 1117024657037197352) (lf 102816082665643) (lf 102816082665643)) (node (lf 6510223433) (lf 122607492284464) (lf 6510223433) (lf 6510223433)) (node (lf 8855513644349823500462) (lf 8707628904894762926116) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473789) (lf 120952453791812) (lf 3473789) (lf 3473789))) (node (node (lf 1369121227842879528) (lf 9150666019036560490540) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 48934106488855) (lf 1004418179583852624) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 9003056033251550101540) (lf 16577781975) (lf 16577781975)) (lf 116559171977268)))) (node (node (node (node (lf 4630814725) (lf 113262784528456) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 9150422825756193669166) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987481672) (lf 7748299120674179547148) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1153058410315284712) (lf 990883183661187110) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1499287) (lf 7895981168451274506268) (lf 1499287) (lf 1499287)) (node (lf 12685107357) (lf 1080966172667084858) (lf 12685107357) (lf 12685107357)) (node (lf 876647) (lf 1098955282677530636) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 127550328700976) (lf 3490077) (lf 3490077))) (node (node (lf 122056126677134) (lf 954863182198259752) (lf 122056126677134) (lf 122056126677134)) (node (lf 6241787979) (lf 122605479165972) (lf 6241787979) (lf 6241787979)) (node (lf 1117024664621465828) (lf 909808493555908628) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3211609) (lf 909830483788464188) (lf 3211609) (lf 3211609))) (node (node (lf 59927477723179) (lf 1116987273641361452) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092925651) (lf 1062972119552196658) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731837160) (lf 9002812838871671652388) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 107213926793256) (lf 8707800062571324244042) (lf 107213926793256) (lf 107213926793256)))) (node (node (node (lf 7453250302387237781643) (lf 963883583041880142) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 8265123225404600696878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 765688905688498188) (lf 6510321755) (lf 6510321755)) (node (lf 68727329366109) (lf 909820588183650346) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 819740898920677404) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1008923970718318664) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 8707800028486463782924) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 1098993765584617520) (lf 3326251) (lf 3326251))) (node (node (lf 88255274414891845003001860) (lf 119852807815208) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6241689613) (lf 1004413778584485924) (lf 6241689613) (lf 6241689613)) (node (lf 16846250155) (lf 8117513229723985657876) (lf 16846250155) (lf 16846250155)) (node (lf 3178857) (lf 8707809062073997606972) (lf 3178857) (lf 3178857))) (node (node (lf 130304812884139) (lf 954857684640268332) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327672045651) (lf 122608163684412) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 990882084149559332) (lf 16577880275) (lf 16577880275)) (node (lf 878301994438541356) (lf 1062964968028831826) (lf 878301994438541356) (lf 878301994438541356)))) (node (node (node (lf 1712271) (lf 1117010366271782998) (lf 1712271) (lf 1712271)) (node (lf 1515703) (lf 123151745351732) (lf 1515703) (lf 1515703)) (node (lf 8389369885) (lf 1044912086343614476) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 936842186350690346) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 94562832187432) (lf 51131384569869) (lf 51131384569869)) (node (lf 1035945575865442498) (lf 9150548947436481200212) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241445) (lf 7674584206371291693076) (lf 15638241445) (lf 15638241445)) (node (lf 3359035) (lf 8707709977384637136946) (lf 3359035) (lf 3359035))) (node (node (lf 31339370061863) (lf 116556554731560) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092566125297862) (lf 1044957720237375526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 7453232293481722200100) (lf 7584211023) (lf 7584211023)) (node (lf 3252619) (lf 1044946171204288580) (lf 3252619) (lf 3252619))) (node (node (lf 96218744414351) (lf 954857687324721196) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510330785941) (lf 1004418178912763974) (lf 121510330785941) (lf 121510330785941)) (node (lf 136355885498596) (lf 936838888352776228) (lf 136355885498596) (lf 136355885498596)) (lf 837765199141748782))) (node (node (node (lf 7748434236364146507923) (lf 783712100156768284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126003273486450858) (lf 1008923970718318644) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1843423) (lf 7305757406889440149516) (lf 1843423) (lf 1843423)) (node (lf 2105585) (lf 97862440861744) (lf 2105585) (lf 2105585))) (node (node (lf 990895282651873420) (lf 1080959575597105192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12101532535098593321028) (lf 122604942295052) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 16577781927) (lf 1098959680723877908) (lf 16577781927) (lf 16577781927)) (node (lf 3490121) (lf 846777890921480248) (lf 3490121) (lf 3490121))) (node (node (lf 102816082649227) (lf 6715398563727063498796) (lf 102816082649227) (lf 102816082649227)) (node (lf 15101206735) (lf 122608834625584) (lf 15101206735) (lf 15101206735)) (node (lf 62129722695729) (lf 846766893926055972) (lf 62129722695729) (lf 62129722695729)) (node (lf 3383707) (lf 1044956066809086020) (lf 3383707) (lf 3383707))) (node (node (lf 63225878470707) (lf 837765192095268910) (lf 63225878470707) (lf 63225878470707)) (node (lf 999917328870719638) (lf 1099000918584492112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 828753594659766310) (lf 2039929) (lf 2039929)) (lf 123158389325876))))))
set_option maxRecDepth 524288 in
private def p23999 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c2da44a58e721292352c73709491a8e39e84a48d1f1cec25241118d4a0442346c6a3022100963478024800f1a3400346878d0e001a341c683000d1a6e0908477091e1cac3b9869b016e03843b886310c8a1ca43bf86df044609b6153826c84df0a9c137442788f2109a1fcc47b07f10d4e23e835287330afc1cc448d88ee1232244c4770911122e23b848a87930f441e4504f8906413a852c501205105d62988174a04f0b0c813502d8b8e40b280bc2c3202d3ffe2698ffea02b0a9c80a501d85864072805c2bb2015050e095814286cf12141b34183825e060a0c3c12f030d0616097818488631204218431b85860c6a18ac2c306290c4e16183128bcf04c42f34361890a0d821afc48506bd0d96242836482af04b40ab4189825e0622105c1310415083e098820e87670b141d943ad858a0eb20a8c12d02a10b9616082e4880b120c20244038906100a200c4830801084e0988212841b04c41064211826208420c5c12f03150b8e16082e285bf0b0416f42e185820b8218bc2c3062d0c66161831887630b141d843fd89060ff21ffc48307fd125623f84948873120421c4435890210d2219c481086510de24084369e170b0c78542e785820b9a832c2632109071e27181c687570b141d544c389864192851c4e502893fce2418ff2a01f04c480745a7825a169a850c29d14a9427e0f781f51526282c2b585a482ab05440aa84fb03d5427650581f31525426e226845915122a3c2408494a13300741645097a08e0b2284ac4b30bbd1ae63b386b88e3b1ccc38e46d78ece1b5a7f5cfeb0401424e2b5859ea123031407c508f8baa1d7616486f30eb94236033906c83cb199c0f2811e85cf1404173508b80b2004a164c2b9059142262568fe2a10f12d40a950858be2420e04f824e9d1f33ec74780d918b93f4e0668fd29a7b34f41dc83d3079e348269ecd3d078e0f0c6914d3d9a7a0f6c7b743af858a0eba675cceb1c3a0f6c6764ceb87a60f3c675508180aa3fb283fc3c71ee141f60678053023d41ee26d85248e6b048439a80e10d431bac350449188ee124283cc4150816258283bc4f70a4941d62b38565098941ce04f824ca0e31cb43b2c7670ec941be23b812108a6123265cc327068232e27e1cd291efa0eec7ba4f839a9e3e0c1e28fc2a0db0ae400e8089208e0b221d7c5c7075d41ae16283e8a0d3120c82181550bee100a833cb2f180e0f145ec43af80fa0eba0e3c1c71fc5419625a81548d7f1ba435f5063a0c605521d5c48109060eaa831c4ff09f6199a100c129040106d60d581b5184d418616283ae8e03027c12846c38e021b0a82fc66b0b9a191282ec04900c5051e09584e5028d416e2668514a0b315cc2b784c4883b0fc420e50578d020ad281eca93151240f454a4ccda0ae416464c83271999416682b9059064a327282cc32b20af32dc659833d1921415619c833506463d72829c65b0ca61892828c66d0c89413e05084009f030cb41948f8082eb049c01581748e4f04ac0e181468de71c9c379504d89ca177a34bc7270d2d412e098807502aa12cc107504989c2177a823c6f50d331ba434c5045896212cc31d50438a02406a820c415091940fe34082b2a07b19b431785450892191c2c5903b8ee21dcc3a5503980aa018a81bc5610a8e162a81ac5af07a6019c04482010d921a42819c2c1090a120c17350318d02125a817c6170c3a199a364c76b0d9140b603e83b2847f0aa411f502b89be3f8a814c2432035409e0198314a04b120c2ad80130182047a811c77f0d854086395901f8ee61a6a0a9c12d02a540760198316a03704b40aa4eab9d7a0c9c75550198cf6098415a4f9f9f3e3dac80c8f569f3f3e7c1948327197d3e7e7cf83411959406619783271925076e2b0814b03b50d8e242805b06c5405e01983188e631ccc39850158c6a02fc136501388fe119c24a5011890218e4333500f8b8e01f4107500d899e04fa805c4ef00460b6a804c039096e12d4258818b200f032400946278ad6168a311c6270caa188a802c0f70095400e0b3818f0279400625684a705c53ffe0918017036605027fec277023d3fee0308f169ff301b40094ff78152047a7fac4d7046605027f9c5fb014e10027f8c08b0d5a1a563a386948d171ab4345869501113fbe2b485a29fdb15ac0f6449788fe125a037c2c300dd169e27b824702a916862d086570b4d01be2a0803d062d01b6037806d023d3fae364876b0eb10d8e2ba83629fd312142ba83669e2b04c478a4fe7890a0d8a37dc7270df51c063bf87488def1dac38046858d0a1bda0a2c12b02891d06050811e8e2f1a2c38b46898d121d0235ac76d0d693f9626f84e31f091ace3b586b29fc704ac0a3455b814a004a2abc55b0952155a7f0c0a300253f7e04e80129fbb168c26d85a49fb70a7c1594fd98dbe1dfc3b745e780e2083a2f0c5e7095617827ebcc4d187e06cc7244c4d834e06940c78c4c8343309c6c681a11ad93f566f58d87035a30ca78ac0710b7a083a785c0c3018e0c62782cf0b1e2a0d047824f0b865e0ca47854f1f85863f5479a83411e3d3f5619783291e4d04f6091813c840f04b4259820702ad31966328c2b044232327e9c65302fa0a0a7e8c653018a0a027e7cfcf0b0215f47484fcf9d26160c7a34aab86f20dec1b78aaa87930edc1e48d3e833f067c0d581b11ad9) (q (ReplayFast.packedGroup 6 0x76433f816d02661d544cf8917027204dc337812108b2123c39587570e0e407c394870b0086152c35d834701c6039c1a286490c9e18b4317862b021602cc05a83db0baa1d6437b86a50d060c3c16c83528493076433f8748836f2a5412481b68d7719bc22a854b094b418c24741b786d21d4c547866f03b20a1c1c08a6314de11540db88bd05460a7c4cf8a550a9618c432387790ede1cc436f848f020209bc0b881730d7506de3a98a8f08aa076433f816d026619bc48b8287100e200c090848f0e521cac3aa870b203e1b043838757133e04e4021854b01c606dc3238347068a192408585310c9e18ac16383530baa0b3c252424986d2076433f816d0ea62a3c54a866f050e0ad422a824905460a7c4cf8a55031e069c31886470ef21dbc39886df091e040413742498ea62a3c54a8455122e076433f816d02b20594099866f050e22f4090848f0e5a1cac3aa86d7203e1d5c4cf82a500861e1c0f781a701c6282c3238109017215ac3268a89202209041248a4e8eef0e0c3bb47538ea607643bbc67d092d1d9e27b81528ea70e0c0ec474b922e1e1c0f7909f20ee282c2b58fdc8e930da4531836b14de1c262b480570b4a3f7485383648c97138c7f143018a020b920ecc301122e192c5498a8f06f6195c3348287152a151422a8709091e040409088bd05460a7c4cf8a5503ea18c40ec864714161dbc02a81eb0dbe1e02384c2870e561cbc3ab874f0c8e193c318858b14aa07d414e899e8c971a04180458d8dfe1de22c4c37914c5137e04980fa83b318c43b3856102e61d2481186df09be0762231c58d0c961622180c9171526298c2858379050e2a5433685450eee16343a9874b0e621c243ab8301117a118c54784550c8e18c414f8a5488c7298c48b8a9306f2142c54a87770a8a19b42c687530e621c243a58757060222f41438a790aae4104323864f08c640f253cc66d050e0a8452a86312082191a180ca93152a15143368379050e117c32386290c9e18c481e8a5501a20a744cf8043068e0d14163830114f210dc2308a8f0242123a3bbc5450cda0a1c0fa81f3133e282c02a82a3053a22f452a845f016e18c4323876f0eee1b7c3a7826f0b0a05c42ae81ea88c7118c765478580aa07aa35ed02101c51aee50581ff80aa07fa35cc09f015d161e019804a8a0b0ccc62a416d82da2a547c0904102d9137e085826e82db05b415a825f09be2a3c1518a630156050c2828d89166603bc08f805f06ee3612282c99f20fa245a26fca63152a245c15a906904aa161a0b6c16d056907fe2b581ea82df15d40f5416d917a2a547e188bd14c62a5435e8a8f02de07fc12f8a4f04aa245c14380ad028a050c25384c709c6137c14e81b9203629540b685a115260df42858eba82db05b448b41ff952a298c84d825f149e095448b8287015a05140a184a7098e138c26f829d0372406c52a816d2072168484e416d8c6202dc090866f100e200c1b4805f091e079c39687290e56282c35c86df203e1d5c0a5816d04da09bc07080e30c8a191c282806703fe14bc00a8ceb01121a64351416f917a1af4547825f04aa048454a866f149e298c48b90a11b0e103454180a10ee2355c0a58a0b0f0a05bc35d873121511e1648b850b0f09428654a8a63122e4284855899f0f0e427c856c4f7203542ae090866f0eaa42a61bb848ea14f13d429250a182422a54337891706d2123c3aa899f20fb1e1c0f781f52036282c54984a7096215cc27b85590b3d1d563958757203e1ca436f8287053a295405b863104de038c32381710082150c0e746bd952a298c83e8255122e161e24b838306fe2a4c537866d0a1615142af816f0b0e1af43aa509b8386050a83ec91720d3125c1438383152607d4834899f0c624282834c36907060dfc5498a6f0cda142c2a2855f0b0a40ec32350638c8e412e3ab872aa08310ec24a468f8de61a3a35fc6bf0d4540de26f8144a06b136c290500d82221cea801c56906c93fd626a908e894b1d1c2524fc38876426a7c0c455151d1e1e0f781f514161e168408a928f071b7c136478182e209ba3bfc07d0b8e08420aac12d02a91df609690628ee704a481a4771825a41a23b6cd3d1f851dae33990408ecf19b481b41db83e6076a3afc48120f906d61978f80836306c40da475b813e412a3a8c67f0b451cce00d8ff48e4b048c80646eb899e400a0ecc2ab03b10c3e15e830e891f11dc24742db85760b6a120c2a904810536092814c829f04940a7423d855208f2135c2a704d5077615581dc827f048c09f413b824604ea0a0c1230281080e0948202872f0afc1cb42dd85760b721cdc2bf07350e5615f8394885311e4214435188fa0d42373c6eb0dcd1b7637586dc8da31bac36846bd8dd61af2088c73302211a7e399869e8e131ccc38447138e661c4a37fc7330e491ba639986fe800f1ba400346b18dd21ac2012c75100491d3e3a8874e8e231d4438846fd8ea21bf2367c7670d9d1c6e3b3871a8eaf1dcc3b847238ee61c8a383c7730e0d1b863b986e08d9b1dcc36646c18ee61b0239bc77f0e6d1a363bf868c8e171dfc38546df8efe1b7a369c77f0da51d1e3a3875a8e431d1c39046c78ebe1b1a38fc76d0e3d1b163b686c48d4b1dac35246838ed61a0a38ac76b0e2919463c386508e7b1e04328473b8f0a194239cc7830ca11cde3be86508b6b) (ReplayFast.packedGroup 6 0x445e11781af0281445629c81bf0ab13fc611680d91fe20502889c537062d44462e985450a1d443e300850e8d6b150418c46878d6a1a1a886c243041d442e05083fea0fb17ec83e5109803e050224ec49d02811ade36386b6a20f019c044510589b61562881c06b0b660e62880c4e10bc943fe29b8558a1fb019483650fb8c06175287cc1b3027943de2c18512a1eb13ac28946bf845204fa0bac5310d7e05d2879c4b10ab143c62588550a1df15e428950ed8a6e4072846c3db211943ae31285dea1d312e42ef50e78d8604fa872c541007a062a871c52f0d494386265822321c11be638b86f89007133c4018724a1c316bc86d50df8a6e405a86ec6c30281436e30083d30ba9436629b8550a1af03cc04a50d58c0202ca869c0310305416e17684eb20b5434627a82e4a19f16cc03583968d171a2c09f50cd82821754865c7470d5943262d785d4a18f24342098908a0070e0480150c5854e18c439b4a51916a29941498a508c5b18b409e43a789660b8c1d345c5825e04b40f443a7874e10122e0c5c50b81422e2f581fd04b208f2323c6310c8d05de009908b02ed182e2f484110c15430e34880888ac701442b150c18caa19842cf4809888218bc33781210e960a6440448bd8cde22f285fc6790c4142f60298012a17719e424a50b9816e18c413650b785460aca85ac5ed01360902859c1ed0c6a195c7ed50b18dae1b8a857c6b10d4542ae26c82c8a153412c32450a78cf60ad2850c55b08053fe6018812f1ff1427e09080b908861af635e848c98a331440d981ad1b15314662f81a7186930a684f8c51034e30a284fc1b3035a35f26d2cc79034a369284ecdf51d9e06946674fd59faa42740d981a718b5427676281a51995151e2a38648a0fb029c20250698c5e12927d5c5e90c1d3d7666681b51eba0d047d5407780f601dc08f4fa99f52332c1948f7aa0c715242a289fa99d7142c17e48d188aa115c21f88d0840f081c67550418aea016c1b2503d9afe314c0cc8e3c9f8700c47c0c539030d3c2e0c380350062018a765c37114693abe56d8aab15cd2b6e1bd836d15b514a62de85e28a4f149c25385289d5702440094a95873a1002549c1bf0aad1b962ba86e4951f1a0424a4a6f8a7e062252ac12106f61d2a527c62f0c8d06de0db80e09417028c12647118e221cba4cfc1fd2029201604d8804922f029c20148bd891a20268258644900b11ec15385ed03fa08fc387c6dd0ca1129633784a488670b1416184328dcb016c0f6469b8b7a412231cc5d10106353a2c4c6390e1d118e065811e836f1a7c372417b88b21a6a0bbc17903d505be14e817682db016c0b741078a2a1a2437740b3816605ec54940b38b12041c0598a7902da118c549410782da267c059810714f22a540db8a928f03014c031416d816605b4024810720ba2024402805301811dee06690068b173aac74c416d917a041c0598a9502da267c14d854b1e7a076e53c855682db22f454a816d0166162c1498a5514f205dc0ed458b917a2a540b6877b08be041c059903f056629e43c08a8f0cd2194c5498041091e15143958f3d203e070407180b1016e162a0b6c77b016640fc53c8a8f02da2a4a3bdc0b302421dea3c0c107016640e453c81db9416076c54946c38c5a0b222c5c28314a906de2a385571d7905de0bb82b28183004c060808f01f1041e083817b816629e2083c107016640fa083c107151e2a4c05982af0566195c32c81b7024222f448b81f303ea282c0bd899e836f041c54981b708c73abc4cf41b795262a3c05981070566196432b82af036e22f40ed8a0b02f701540f581ed04be410c0bd41b78cea02cc54a8455091e1ca436f82b30cae076c5058055036e07ac52a817104df02dc13741db83e6245a083ca8f08c6048445e8107020a2a4c33a80b3055e0acc12f8a950cae196452789170a8a076c505805503d607b4821817b133e155c749829114aa03147e8875b023d05ee02a80ab02f6047c3c0838483b715840ed86c30b15118e5498463151d298e08f88078182030c009464f8192047a231c675152a11542a2848f0e5e1d3c231880714c505b633a8457091e1cac39787570e9e02cc1598a950cae15142c5864f0abe15843238a6f14160a4c14d805702d93ae605084029d5f07d448b426f852609ba675c24b041d1c36391870c98bb317462a832518ad31161948ea0951317cc3334a838606158e2b183508b8317043334a798cfe0aca403c50b122d200e28a87878d121aa23c0cf0b06cd1dee81f8a8e8eab1d5419f832d1d2d1d5674e83291d5d1d4e34186a7028105b64cf816d14a91d2e22c866f091d05de0bb86530cae0a0c08a816c84df18c41374749834a31123a0c4830e811c1e33f85a48d831bf439746a1811e004a31cc71b07f118de1ce904e8c6b079c0f6856f031118b635886f4885318d418184288b1b01441a943478c7210e21a2c54f09890b6602380128493103416685ed01360fe2104cc2f188a063c62c41d98c6e03241048284836f01540b6c17703d504e62a2866d08be02e431783030c8e163421441378d421dea05ac0bf0c6a09ba059ca95036e092405981d905461d4c54780b5133e19fc22a874b1d7102d614f82a3122e03dc52a899f2072018c505805303de05cc0c18e408167200c40382870ea62a3c54a8249117a04843378459091e))) (q (ReplayFast.packedGroup 6 0x133c0919163163e007c87b84a909560eac16486ed0dea1a943588af487570ed41e183ab164d43de588801f165e217424090df1646133c87b8b2b85920c941da9127165529a62408485060e0c1453450f78902437c59182bd099e048c8b186ed0dde1a94344853121c62c52877c4cf02ce43da871c4cf22c614e40e0914f21de155257ac531162a07040188189229e04fc110822f15ea2c6262ec481090a00cc18d4b73a2c22ca2572c51115ca2bba57ac27116392b9658f8481090a2b92092c269024a2bd40e38b2c95eb09a458f8269090a04942408ae5a04e0c9c591485d890612042d685af0c832c9c89c8b1884d309a409280f3227918fe1a48aac8ba7199432c847f090a167c1c2450f85e60bb45e8412584d2144458586590cc62bbc2e38b0d0992049458090a3161e44bc2e9861f160e1804287857f15ed174e8518b0f161604945809173160a196424186630c3e2c1c30083f107722b7a092c5c7161a2c2c572848509060b9c579863f099245cc58282bf225e217409287590c82174c3008b068c8311fc240864108da03d457e463f89da13248b98b05057e0ed41f18aff160e2c3c62e8601225e049439f875922210496276812509921a9431f852d15ea0d34581485d87722c1a287c4eb22e62c1415f8483076a2bfc5838c5d07e2143c42e873f0d0a1c5488c86a48b8f171c57f463f824e13248714269a2ce144432c82690c7e426c159463f96122c3431f8ae5a1462c3a134d16b22ce144458586650cb2167c0a1918715ca09a45b98b0895cb19642408ae50afe2c345b9c1c3056509a68c3818d090612048bf857f161a2d840e181bb227e2f0c5b98bf322fa049c15e82c5205a416c5cf8bd70b5209a42668174a2ff11fc8bf51878902121457b8b89170e0cac8138b80a2ff10fc574517d97e6108c602516b9656459c596851115de1204242902706562c8a8b3c51122ce071c5845167a2d60c948b3516ba256071c5815167838e2bfa8b2c3dd2275453607a846ea2932fc45f045d58b5a17525b0c483090a13b42758b608a23144489586650cb2167c8b34511a2924594288917c96f305a45bc508f835e08bc8a64511a24e005c58584cf076a0f8c8bf8579211e059c8c486af0d521bcc344916b230e45645ec86010a21423e00b908f16f945fe00b84cf22fe461c37a86b12312423e5c58b8505f245cc5c184cf0c0216b4847822916f302b45bc5189802e133c0d281670279461e16482f922d545fe00b84cf08fe12145be915917b22f440d281670c0204f435486890a2a0bec1c28bcaa2cf11fc242838522cd45f68be917f17e60ca45eb5185831a050a8c1c18d0c9546061c28be8a2ff45fc1949137167d45fe89b8b3aa2fb0cbc1a08bc8a2f72fc459e4b6197ca0b9c5b0517981ea11fc24083e308d945de29c8188a2eb0be417b8bf8a2e70f7c1d6517189da13ac59882e7167945be17c908ea2db16f41f19100a2d72f448b4c32917d945968b28b22a2cf010408e8062a2cb0ca458f51638906121427684eb16260b9c590516185e62fc4590515fa2be180c3008baea2bf30343048bb4a2bb11fc2408ac9159e2ae422180931199456e241848509da13ac5ab82e717b54466251849f22314566241848509da13ac5a982e7178d455e0b38b7ca2ab120c2428b5b05ce2f828a9c0ad17694546241848516c60b9c5f3505b8906120482d514b8906121427684eb16ba0b9c5f15149a292452c1969149a2922fba8a7c167162d453626780170281452e1948bd2a2930cfc5e451478b7a45160388210a2872eec10c8b5717522e548a0c2431e29442626c9108a27f120424290268e731d9439c513d88fe120423751338b660e5a838d0710c2143ce0e18146a1d73c540568250a09b129c879500d88fe12041f18468869f02b432c86630c490d362408485007a150418d404f869e0d34806404d809a013c3414c118eca18425fec483090244e25f8c483090a0b825eac5bd21d52c2e6088bf117aa0ca418e8b0b00c22ff2608cbd509021214813912b16160d046084743a0e212222e3cb0b160e171c3a18609015a2bea3a1cb070b8e44d48269133161631742668742a26b0ed41db83ad160944ce58590a3226541365838b0b0cb2198c587861f079e1804826512f890612042d485ad160a416e03983b2a09b317426680b3225e1d0e82d87430de60b2400f904ca25f44d457e822f209b44dc57845c7960e2c2c32c866315de171c587861f0c0202cc1188233225e2bf22e3caef16162c1c1e885c70bfe007462e84cd05921bbc344905b09c21bd43588483090a44d457e913715e205741168af322120b9c0c6819716022bd427585390a1e15e42a945c795de007462e84cd160e0f4416486f50d322bbc2e38089209a2bf482485bd15f2087c897504d95de08b410d8af115f216f482645c789061204032806900ce2c1457c85c707650eb62418481075944ee2dd83aa875b01cc1d65139858a40b289bc4e3028944d6896913395e2059c57b513196020b9c579512f95e244b60e2864aa257120424291298a6e0c4a893c47f090211a262ec483090a0bb462e505b8906121482d8c5d85c22c023aac75518b9449681f888ca247099415a476b88ee11442e5876b20e2183a890c2670311447e011814ea23b13dc814511b89ea0b8a7f8c1af1fe144661cb800305b5) (q (ReplayFast.packedGroup 6 0x1204162902d22ca2a0255ec483090201a40338b5922722d32536c13f05e611fc241848114da2af421f8abe94db10ec2818a87027e0bcc26684a105921bc43a386f50d320204241848107e22d64162902d14da2d341f6806715962bcc06e8b5120da087c8798b3095e7019c0424acb95e6036c0424a87803a007c0928b3094db120c2408503058a40b41d6913b169a29b41d54a81969a29b68708b6292d7019c2d78feb21c121765b1860116b51bee32c8243205212cc10682b304861bea379c11d046608b4113821f0de62d8c5e28bb5174214ae1219029096614aa379c21f044e08b45a98bb7174a2e442de8665023a1bca37dc271023a0552379c24302a2083413881ea8cbf0dbc4a644a18942197c5ec83d317a1197e1ed83d11819128625083b522762f3c1e88c0089430f141dd8bd087971bec357430980e20252173c01f099e140c288918907a21b0a09fcbf1027e2f7432f84b1090212140308acb06262f6c1948bc6827f2fc43798bb916fe160c32c83690a0619942d28b55027e197c258834f21462cf426784a102ce068c5658c5d17b60b9c1d5801b045a0f2a173c2bd0246120c240848515ca2c5c1738a6d15022a1c09d8309072642ba173c219044a0b9c8a08b148de72fc45bf85830cb20da428186650b4a04fc32f84b10902428c59e81670de614441d58acb15ca45e462e8b1717c62f6c211896a8de72fc409f8b5521462cf432c83690a0619942d28b7f0cbe12cc08e801b0796087c11382e7162a090c295c20d04e205521e5c583069e11fc2428a6d151a0dc41e544a1827e197c2598503099e1444250801b1fe20ed489d8b1707764552250c4830902019403483b3162d04fe32f84b522a212845f8813e8943120c24085ad0b5e2c5c81682e6827f217459e812316aa4544265865f096e12d425984b1069e140c5b0813f0a220eac2508acb20b62bd462e8b1717b60afc352853116d600c4009806500e22dfc29582e6827f217459e91510466006c2658b7f02ce04fc35687470de52d86265875916c208cc3794b618d4e2d54265865f0966140c1d584a115ea04fc00f8bc695eb088411482e7162a090c2f3485d8cbe129c0a2465fa0662f1c819865f15960ca41a08bdb22562f9232fd033090212148138bdb063a01845ee452b869a2f6c15e81fb025200c432f81bd0d9204a435282030a56448232fc031069a2f6c15e865f022e2ee414081a302761a9c352852b0a5a06240e08be48de7436c8aa44e792e20dc44a744a182ce2dfa1e5c4cf02ce43bc3c3813e869f140c27384ed09d640cc1e583ab069e0b9c57a80ad16290d3e28184e709da13ac81983cb0756128458a8b7310ba45441f185bd22b2452c1a7833d16c1128681984a0879713b427583cb09ce2d545c386f3028a428c2559151045608c41118b1516f20b9a5c3c21f044e0b9c8148b1495eb0f2c2818215042e2bd25bcc665023a2d545dc8243041a09c40f5815685cf120c24282e690bb0f2c27584ed0a06144409283ab15961bcc10a8225172621745dc4b738796140c114822b15e90f2e27584ed0796455257ac1250de512868148b54879713b427583cb15ea45421e5c3cb09d613b424c84830902128458b8ae50b76458c8ac83b305f243f25b8c01b011112868ac82f9079612842818a7d09322d3e034906c88d703cc23543cb89d613b41da83cb22a244ec5b88b16879713ac276850307720f2c1e98b17229645cc1d544a189d613b48aa84a1162e2d3c5b8c3b722b12d3e27684eb162a140c59581250de605a48aa849922b22cb600f82f921cd12862818b2b024a1bcc1d584ed09d62c548aa86090932128457283ad22a245641da801f22dd2cae08d8081015d0b9e5c982e716992c5e241848516b20b9c5ef4af58b9213ac27686590cc6140c57a4b15890612145d382e7169d2bd630f90d522a92b2e2418485226129f605683aa94d3007c87346f3890612148b8414d875604942888481029a2bc486f900d167e2cec1928b468dd700c40c3434f8cb2198c534414d87562c2c32c8663069e0534379900d0dd62ec410a8b9d0b7a29a631290488dd740345e9801f15ca300c26784e118120edc16486ed0dea1acc3588a69170e1bac88a8b7094d340348a5865f022e2f0410c8b9d228e3c541418239048614e40e08031030e29a45ae46f38a22171a0a6c34f1616133c1d585110902171c86f8a7d0de6456c5e4801f077a0b2437686f50dde1acc358868915962bd48a18bbb02ba086409e8b95031a065c78a8b6d047214e4018814d030d2bd624090df09c22e04375911516d92b2e8ad84cf02d2085428a8b950bfe1a6a53ecae50cb2198c0568625175a085434d8b9894d305740a6c1d50299217603880f101291bce211847f09022b1422a8aca8b53046c33190ea869f16a41a783aa8b53217458584cf07562b942708511090202cc2e390df14fa0ae400f813f0d4e1abc37982c9076a40342f185a914d20c941de8bea94d3133c091914b17de29a43524a7d8902437c572847f09062f245e7900d17a6108c5428a7d081e2f42572c3e1075921761d58b0b02ce2de21d5c1250a222c2c5778b1115ca2cb45b983ab099e2dcc58f801f10ba1bbc34486f50d6213848718b150dd62c5a42ec48121be2cac59143ab965e2174240851115de2b9459690df16460af458581251622) (ReplayFast.packedGroup 6 0x2ddc03081ad16ba3f541798fc3218e438e0f881f52172141c48041ad985a06b46e8504796e612a42538fc30aee015c03180ab208d437e6f181ad185d436e85c90c7928607bc51550b983e207d447b509f8a962b52273c4e7128542766f581951ae530de6bb8193186d317602c8c5c984b06b40ca8c24a133378c0ca8d709aa704546a981e6a11b034406382a48da31b443284f6b84e6084269cc57f1ed534de69c8d36a0e33ecc2bf8fb49aa315d45434d398b0616046a84d379a7215fc69b4dc99b9240b2312c6570cc21892834c80513c93fae33585cd0c1d372613285271b922dcc0a1826513ee23ac32e86650cae097c4d5877d138e14347e18d67029626327e1c0551f863faa82dcde902c2358a2d3c5a7023d411e72c86f29b933724816c6570569334e6b58cd31ab3088c6ac500386fe40c2800c8d903e625f26e4cdc91fe309942934dc9828634b45b984a9094e37242bf805f00c230d47e18feb0aee0d5c1978dd89fd719945d580ab1aa6047a7e1c65d0cca195c12f877c9b9334b45bb8df51ba2372432e86650cae237c2848161139235a4130877c9f5f075c46b4f15848e406a77ec545139534b677e85811a593bf66fa85831bc53bc605584029cb300bc076804a9b930bcc6f54d2d8afe3782360c8e11a5a237a248c6c109210b6e376868505b51d36338874c9aa709dc01c86349a7709dc0c44d2d859a2392686c665041e08341398075023d341e7e58d4504463bd262ec03103cd30ae16683f8982317344fc4c0980ae15da601c99913be17344ee4be380ee0eca5edc6570cc2187a5e0c41920e21242308c5eb0c212ec639685eb18212ebe2f589ae8e9b17ac2c286110eca1d325d5c05503cd1d3e397874f0b092e9e1948fac973b3e1c7d7832919a12e66475854b12f12e1e111908c96f31b2410141a996f206ac0d48c3696f330ac0d68db296ef0d6c8004b6b894e2daa5b9c65705652dae0f08152857b07cc4e34175857a05d20bbc5c502ed132e26590fa96c3005c7f8476b8cd61daa5afc44120d12d76628909c8a8f19b42a3463988ba18e20bdc28d02f51dce11187728d1b04843464475888611d2541c01721f10aee26682ba92d7088c4b5442980a22a0a05fc0bf08512d6e33f82b48afb0ed42be4b51852642e23a5c1210e951cce0918732969b07047e14269810209a25a3c057200500860108b5e968304b40978b319cd2075c7154b2d822a018a58bc1a3031e396258ac2fb05e2373257ac63503052bce07a809495db01b404a49178bf6245a572c4f109e6199a3b5c4150ed52af62328abc847f17ac11f4adb806200b40f54711891e1c441a94abd873a2af2565c6750a8a42a452a4abd818e10d2554c4b5095a147a1d3c0a5074d2a1e27c82e295032a04685821919c52a06116821b1b3529b617682f71b91217642e821f04663bc242ecd3b0442341a412c8250442087c69648259a0a08cc776473b8e763bf41198d0c8e77088410f8d528df7431c48946f3890a015c08f45d38226174a346c443091908de0fe82368ba703ec0228fde885f00ec21783188b6300c40c444638ebe004c24084628b3b19ec891457d87760f4c1e88bd922762f3a23ac0b901c7048407142e78466088c59a42bb85da42620a6c50305760eac572813f0a1e053423a8503075604fc05682e689430fc486742e78cc6140c32c86250a1e0b9c60584a106662fe2250c5030ba50b9e28185d30cca196423f8483090a140c2ce82e70c122b0c5678adb07e22fda173c6650cb2140c2ce8483175a2ecc5d583f10afa2b0215dc2bb0102008408d873a857704fc17382bb08ea128428784cd003a0b2437786890b6241b434690a30de51a361a7821f172e43bc5bb45b180ca16c434646f3827e0b9c15d84750942143c266801d05921bb438a8b41166a019c379916506622d1a173c4a108ea133409f850f05ce2e6c033906d043e0eb68518b4485cf008423a84a1027e143c2668bfd214630045a2806920da089c37d8bae8577128423a84cd027e143c173906d00ca01a42d882bb165a428c5a142e788ea128409f850f099a007416486f50d321bb438a80810042046c85183ad05ce1cee37d80ae875b428c033821f010a1bcc8b2806107590b9e5bb8b3505ce018457c46f3843e2d0c1f891328d1b01a40338b988d17019c10f906c8c67255420789588b63120c24085a98b760eca15dd0a3057511d623a8483090216c45e785bb076616a4303d0a3167516a603284a1099e006c37985a88b6311d425090a316761bcc2678069003616a68ab868a88eb2f4409f8503024a0eac59d8ae5179e0fc45e886590906198c28180ad0c4a2e94304816912c910762de85de87c325244ac837512b5022e823808a875b2bc406d8b46869712c40c242bb9686059c5c141118ce6427a026c04d166a08b45c7404d843e086c59c402196b62d4c09f82f3069e19643318503099a2a1c010812507562cc4091804d16b20eb48b983e1076a2d7430f885d22b9013615d83f1076e0b2437686850e2a446435285ad0b662d8c2d48b4c8043140c54384cd027e0bcc57682bb069e11fc2418475090a128416486ed0dea1bc434287150d321d1c3908a6d16ba2af45408b5907e20e5c1ca882515522afc16d85b10c66013401082f3010a107430380b902420444346873b0e520d2c2474a818906)))) (q (q (ReplayFast.packedGroup 6 0x3f6c049820d08923f0c47789af137614340a581fd1c22164c70744498ce6121c6f08477050e15742e684491b3a268c68689b08893197421d84490d8e174c3af8316901320247e188ef0a1a2af2404c6730b9a11544048d9d113520262e686730e9620243268419081e270c31b89c09b73263c4be89911306115433985cd1b3b10647344abd8ce63f0c4d78e2b114d239e32e855d1b3a2af44734d0d8bd618c4862876f20bd07e632b82b3050e0ad412f82550b3a039c2b4856b03f236e25d8c673082a122439687651a1a2ec42e789950a1a2362686c6130c1e17ac4d1850d11b507e624384a702ae12ac2f08de11a1a113c0fc89fb11da02cc4d685d102963f8471b8fdb08e53f864d680b3041a26e40fe8e1283f319cc20a84890e5a1d945d789951342236428681f8975f1cb43b285cf0c1e19345d74d0d93be26fc4ee8999180619bc20c8d0d1cd319342444bb18ce610542e784891762264a326c72d0e561d943ab860f0c9a417a6dcc4770cae15744c3898f12fe25f420a85cf0ce60aa42f5860f0ed21d84398873720de22547ed89810c622642686c455089e277a23ac12108e9122e6dc848a88eb122c3958043203e11d256bc035030d29b66868a6d031e39a255dcad71576173c53249d59f8627540f7897506e2254a7d9ce730dd63f524eac9f506e227527c7cfb31eca0bb47c7470d817e1c342144fc3939607bc4a34a2394520db45114e6b834e39aa739ce73213928de51b8a2f06e2291a73bc05106a7026c1a941378c5e02e4322813701c128e673b8a391ed717440594e2d9c5a1dba735ce6b031e378a782c91d06d6246a77ac8f906d623da73bc5cd0b9628121a9c2cd0bda0d4a739c18f034e39ca4f5c94503de28b2224c44908aa27aa6f0cde106ee0dac4e74de1938a0db44de4c4d989a3782736c5cd0b962662715c1210bd62f026f0cde102b238aa731c36d11c135860b38dec989b059c0b08d608d6f313435b4e5182e607f47284e4f82e6393a72fc271030938b62f590c49bf7284c0fe8a1a81cb152c22f80e5026e19226fbc673052e152c2e684550c91379605382529b3b23bc46e88db11d22394318866f1009365e73681d71c59151e33985cd1af10a5614a85469af311643a58299215131761be84190e9918d662e86348a8f17342a347358e6a123a672cd79032630e266fc97703de292239dc73b19ca36746fb485d90ba379466f82231b2d374e80081f503e223c26dcd02101c51d36283874c9b3b088c1198d9c9aa7266c2e689f48e7342e446f81f313051626317873881cf155c07343538b120d4a536ca6d1bc13436536818f1cc60bb472f4a6d94da36e21fcc5e907f1339639d8ce4904b20946e94c79859a2092073c4af01cd31ce6a9811e94bb04e452e427b84f6047a637c37f092d31ae03c811e987b0bcc7a94c099662160471c81d71ced2dde7828c7918de0c9c6394b6b814e09421abcccf193a0bb465441f9882e172c30941ad89de447a073c1ad01ce34341ab81a5034e31345b58c3d02b230245bb8ca9004613bc32b82b3050e0da425484a703f207542bb818506fe0a7c138897112f2223c48a8c6b0242087c87541f983f2053a686c3570cae0acc15a81331a1a149c5ae8fc321c5343632b912294ab1b4c120435794aa05640b38c090cae0ad42538d0d0aea0d5c0a982650a4e38e461d832f1c4d343632b82b3056a12a42538fc30aed295660488eb00be195c15982b5095612a425388df208e15dc1bf88e904ca23b429385070832097c05688d91a1a1d3e6a2821f1de91b1603c8f6a8d531b14354813c8d3f0e1403140e7835a039c0d3818f0d3e056482384a9094e1bac0a98dfa8d3f12a4253869f035a039c0c781a709521d3c4b890470dd60184735837712851d3e0d680e7031e069c25481f1208e1bac47e837b00c239aa355c0611e79039e25484a701ce1a7e80190470aed039e35581ad01ce195c15a89f10566059425584a9094e197433289f90cde1a7c82385770dd6015c1528e59050a047c1228d0c8d3f195c15984ad0952129c2ae8fdb008a03b44db899d0d3e18c42bb86f31fc2156c83489aa8d57039c0f981ad02ce129c2ae86ab208e22544c8898b0cda151452a837b0e9d411e32b82b31f860ad26b3c0131fbe193a363d08d086d1aae32b82b3050e3f6c02280ed01ee03c434f900113022644877898a8d3f195c15a8055209642ca34ec061092d039e32b82b511d601040d6904710fa43cc47488ef11b2195c47584a9098e129c073813d0d561b1c0fb81d5200615da073c45f05660a1c12a801b04ca23b434e80e581ca0404073469d8b9a19b434e869f0eca1de482f86490c9a359a879c1ad11d6411c43e88d90cae0acc14388eb11de116413288ed0b9a2b2a823c65705660a1c7ed80f701e2237447788d9208e43be2a2866d0c620dec22a84a50c8e3534080876f043e1e0a531cfdf14c51c3e387908aa097197433286570cc23c540f24e4f83fa393a2a3c4590e96412c2a350eb88b21d2c81080e6a08f2a3c4744d678afe18320bdc66f02f530de6a88152835b06b48164c2582d6057c6b346b7984a30da0d6cff1035907e635b81f8981312a425390391812018a58acddf162a37a26e9cdd319ba088c6ca4dc988c22a3a3bfc77f04a506b65b98dc9035a411a873c0c3019a0a920d6c2650286) (q (ReplayFast.packedGroup 6 0x15cc072859d0a42271c46f89c9098e1f1482c8657056a097c2ba89bd04aa3f8c33083750a9626fc15489c1081e11d22a5cbb108a2272a263c12f025a2eaa23ac65d0cca195c3be845fa0b6059c0ac8e30873f35847e542a9873e413a124c0e50aa907e6735909883bb0b347cc41018cde11d2073c5cd0ce639a2072c1dd01ce15ac2ce80e5020207e40f7877712e507e63bb8a44820303940ee80e70ad604040f781f90eee281a0fcc0e70ad603940ee810103de07e43bb8a4683f3039c2b585690cae0ad412f80e5020207740f7813505660a1c12a855d03f23f6c3bb85cd0cd637ec50d8a31142608d4153863108fa17ac36841f98952039c2b585690cae039408081dd03de04d415982a503f214343bb85cd0cd6195c1598287056a097c12a865d0aba28c4509847d055217ac30687610ec61cdc366862f046a28fc0fd908d050a061c055875e83f31ddc514410181ca039c08087771225040607381dd01ca195c15a825f056615a42ae810108be3f6c263828704aa17340fc82490bd6152c3bb866b129a24c41b586310852190a22fc0e701ca117c263c77712e9117e0ee80e701ca040432b82b504be0acc14382550ad215740fc82490bd6117c3bb888c88bf173422f836b0eee253222fc66b0eee152c22f8649129a10a63ba87790eca1c4c307860d05e61632124c777124107e63bb8940820315ac3bb88fc81cb077432b82b3050e0ad412f859d01ce15a42b5866101ca02cc0fc81ef142a293451a8a2d0cde0dc42a5824908aa22c47ed8a1f0c6207f432386bb0ede04043c1424986e219bc05984590e961cb4395871b0eae092451e80a1149e35e45208a95147107e6073856b0b3a07740728657056a02cc12f8569095612a44a8890112f624944a2805106e207e44488fdb030a083449a817303fa392c2a585911c9d07e633783710aba198422c81210e220b2c1668eb912c9039623b81dd0cae0ad412f825501ce15a42b5855d0ce603940f781f91402280c4fe8a0d083214341b885eb0c222f043b08121218a22a47ed89fe83f3077407281ef0ce6121c32b82b504be095407385690ad607e47ed8429145e28dc50b8a21083214342f5861103fa2f043b081030da608fa214c65703f23f6c07281dd03de19cc15a825f04aa039c2b5855d0b9a10a420c850d0ac6184a214c67308ee283c50c8e2d1bed07e60ee80e503de19cc2438657056a097c12a80e70ad215ac0fc8a2f146e285c21488b283f3077407281ef0ce6195c15a825f04aa039c2b4856b0b9a07e42f584c70832183c2b1c7630eae37da263c487115a288c17f41f9941e2844455837105fd039633984770cae0ad412f825501ce15a42ae856301ca24244858919120a106402883710bd607e44408fdb120e4314394847588aa12220fcc3710ce61574330845902421c4416582cd1d72243a072c1dd01ce195c15a825504be158c15982870ad215ac25584a90aba03947ed8185041a07e47e18927126e10640b981fd1c9907e633984770b9a07e42f58df70eea1dbc3b290c50c1e106449441f98b9a19cc48d8f050dd1039607280e70cae0ad412a825f0ac619cc24381dd05660a1c2b4855d0cc2131c2f581f91f8627544a9889308320144090845708ea1c444b782cd0c6e259a0fcc6730b9a152c6fb87750eca183c20c89390c56221a072c0e70cae0ad412a825f03ba158c15982870b3a15a42b584ab095217840fc80e51fb6061410686c7124e394449b46c78ce61b1c728892912560dac374c4551b391b1e339891b1e0a247c20c844f1cd103960738657056a095412f81dd05660a1c2b480e48ac719cc23b85690ad6195c2ae88f911ee23c4479890308320dc42f585cd0c1e1da43b08731218a1d2c2b144c7924e220c263891c8c570db42a3456390fe3f6c47a40e583f219cc07285eb0ac6105430787690ec61cc43ab906f1bee224a2b1c94912be2224263c36d05ff152c2a341f98b9e17344af40e5924e247c44185cd0086020c07241dd83f2039c2ce81dd0eee27ca0eec6c70aba039c2b585690cae0ad412a825f03f20bfc22484c70eee0aac4fa89c5139e1f2c4d48d531bc219ac286847d00a217ac0a5860d0ed21d843899023218a1cdc2b1858d03ba18ac16781748d8f039c0fc85d38eee23a2224c8d7131626144bf897d1322260c23e82a90bd619ac2e6850d151e1834230844885ff039c2b5859d0cae0ad412f81f904aa15a42f082ff0ba626544cd89a111b239b436345d381ce15ac2b4859d0cae0ad412a825f094e055c0fc82ff0bc216243bb85d28d8f039c2b584a70cae0ad412f81570ad212a428686c7029638ec2c990308d8f26941c1836b1e16365a2e9c9c511d226a44ec814b058e388a17fc8d7130a261c4bf89911306143416384170cd60dac30887690dd20bfa2c4c5cf180511262c489888853143471541f983f2121c32b82b3050e0ad412f82550b3a039c2b4856b094e15743308de11b7211244e489fb016626b44e9866f085222947ed89b90c6220144f380a105c6100a214c05108aa19bc2ae86610e96048439487110e160b3421489e70c6e27ba224c0e70ad2121c6f08657056a097c12a8673089226544d088d91326106428684550e861842224c0e70ad6167432b82b504aa0acc1438569090e37846dc81f9094e097c0ab84af095a12ac25486611012) (ReplayFast.packedGroup 6 0x195c23a82b5056602ac24b805f0d9a047c35b827708a511d63bb805181ca01447f1904701ca15e4374809b03ea07c432b855d21c642e448088fd06fa0ad412f841904aa23cc3a68195034e31443268d7485bf14f40c3405185be411c07286e90136123466f8657056a097c04d90c701ca3f8c20c847500a215b42a98fb280a315743308a871d7223fc4a7896300a2248a246c97103de290a16fc0e50ace14942b2856b0ad2026c32b86611fc60b7c15a8a7904be055c4f582e30156192475c848d0c1e07bc6268ecb1489183e4b9840d12c9123604d8475091a25441b8897285bf159c2b486570cc20ad416f85d185c63bc216fc657056a097c53c80e51fc615942b3856b0ad2026c16f80ab0c923c2c36d85d10c1e103c23a848d06da24e236dc09b0db6104458a848d031e39c41788e648db7026c36d841912c207bc51d46db813611d4246894b06e22582324c5650ad6026c332859100c2017c35b811f04ee0612307c94103de28a22e8c93d03de289a2ddc039023d163620c840f1581162626083b08a9710642a544f18a76407224ac3e707da16ec2ef448d9bbe06940c78cbb0dd6399a23ecb171b5a06446b844779fb2191a229c53d0309112607286cc885304d46e74353832a35ba1a8cc291b4909066ef81591c51026e2ce809a820b13c4291409b86a2090433080e50faa11244fb87d720ea0aa44f3856913a6159c082898f0cae157415a825504be23b44d68157029617b404d90b50db61c7438989c90a4a0b7c1668c2b0b1a0bec712405180a20dc41a943518482195c15a82b304aa097c1438351092a125c21d84610eee0da422481050aba26344d5899d13f227b41bf85eb182219ac31789c713a210a432243518482039433084530aca159c23b847d08320d44154839e88fb27143e287c3081e131415489c088ef114c2b385690aca195c07282b51fc6097c12081050aba1984292847511b61e743cf88df08ee131415488e488ef23a446b88e11cc639da229c44913e2114c20c89c688a7112432b88eb056a097c07286e91fc611d2120c453048211243bb89f688a709043bb82410892276c22480e520ae097c37488eb1fc6271c20b847484831c2c2b381050cae0ad412f8157048227cc4ee845308262722229c98f11da0ad412f89ad029602cc4ee89fb0bc2174471942418cae0ad412f870b0ad204142ae847704823f6c22984151316273c47489a9133627d44da82ab08fa17ac0a5866b0e1d114e120870b0cae0ad408285651fb606142f085890ace097c0ab80e51fc61922120c70b08ee195c15a81050ace097c0ab82b30482105420b89c48483097c12a84531142225443e8899112e19cc0a585eb0b9e183c3b086d30482040c3b588a688a7097c12a84531336264c09085eb0ed62682229c28704be173c12a85e108a6262c47489a9029638ca229c67320de114c5d744778cae0ad412f81050aba27644c388e3134e266423b86730556052c2f5848d1fb6277c4d9870f8c621c3a246c657056a095444e848d083226fa246c1210ce6266424689de8e1711240828657131a27dc4f889db082a19cc15a825504be23ac4d5899d029617ac2e7860f0ed21d8439886d320de422c4518fdb136d1b4625984b90aed1b1e16282c120fa1f1a360c11900c5192673a8ded1c6605647d7454b8cd61d8a224c6570a961b042438105056a0994159828704aa1574363873904be19c41bc8743092a125c3858dd30bd610ec1bf85cd0a8a1d2c22484290c911b060828657056a099436386d10efa041432b82b504ca1b1c12f87430bd60acc3608dd30e161734368877508ee19c47ed854b050e09542ae80e70c1e11043b088e7218a1d5a360c1050cae0ad413282b3050e1b1c36887111ba61b04385477d88321ce23bac37d0e711b062e684591595152e0828657056a09942bc80e50d8e1ba43608739082e141c2a54763824212323abc1f313011d2e47081f313091626736858913411d0e4bf81f311b5193629e86ea891b0a6422c85cd0c9a1232388c87d03e62252385c8ef03e626420dbcb51052602dc0db46e989e2147a368c8e903e6262a366c5330aa91b1e4c781f311d91b064c381f311c51aee6a083b71a4d18de006804a8c57158c4e089c9081626fa2a5c2c71ef10ff616282c107f90e7e3e687d1098907761118d9a820b15ac2b785730aea039432b8661073e148c2ce82b50566354412f82871fc6152c0828eb9151e404c2a984610c6e07744e889f713ca0b3431541dd8a1611d435d841113a6418c0ee46bb939a227c4f4813913c118de47688e50d8218ae29084111f2d04160728657056a3f8c12f859d0ad615cc1cf8523020a23ac4fb89f1083211d2082c5750ad60e7c07285730a46167432b82b51aa23f8c12f82550aba19840828eb908ea184e1a889f3081a279a1a8c4190822278a082c8e911c223b446d8e63083219cc62e85210bd618445e08769020a1cc43898351065612222a5c0e50cae0ad47f1825f0ae60e7c6a8859d0ad6148c2ba86611d72152c23a85638ac6104420489dc8ac7275c20b89e68a97238c47686c10a42105c7cb45218a0e1434475439f8ad615cc2ba80e50cae19847f182b3050e167429089c711be26f46a8854b138a2a3c75c89c1073e404c230889b139604e44e1439f939226544df85cf0bc2102c1cf454b8ad6))) (q (ReplayFast.packedGroup 6 0x1b8c5a8826d04d6042c084810d016202ec05e852f033608fc15386d90dba13a4087850d02ba021434886930e3e115420d80fd0d4a1a0c2da83f1004903f654787950f9e0a8c07e410f803604f43578697010902662e686310cd607f412c86cf0ede190c2a18645087617ac3b0860d0992140c36582371fd608d400d86d7047a08fc0ae84ed021e0264153855d0af61f1c54787ca8f8f0f3422c8419010a1f1c28947cb92e21b4e33f859e8d9f1b4c36f87ca810707f45a880830d9e1b8a45ec9a300b626022edc459024222f22ecc5db0bb213124ffd0750b491af609086bc819f033c4ff4a11854629e2507c4b90bc900de01b8316941b099415849ff8196004a4fec0571fcd0d1e068834693f7015c1b2431980760c624fcc05720b913ce27985f309891afe0b486be93eb00cc00949ef805a00cc7f349ed8bde413a100c5b30401123e33a848e93d705144f4c4a702a5279e2f88666868b15341a246b5807a1ad24f2c0a108c5278e1c0805513023fb24f0c51d0a3613124efcce5034a063c62745b98b7208cc1108d0293b7325c65282ed1991260628082e288bf117c4c049d78bee100a4eac27914dd16e666d82231b2507a62b58fed0b7207a24e9c4b1095214924e8c5c10419273e55d85cb14b2173455c49cd89ae43322e7c9cd10a621ec2e7880c939b172c42885cd0ff1169e2d38fec80b3016480d8fec8b97172c7b545bf8b8616fc33344058be6199c2e184048b7301640c4426f8cd618c41378fd90c8916de2dc85b70ccd189e33b862692b719f42d248d78cfe15a41c080571fba168c87f8fe687530ea421c416392b6235c0b481631aad245e48b893a939713f433345c58b8a004a4d0c507122923ce0ac81651c2d16a61f685a907cd0f4e4d088f307a5270e25b82e2937b1024428495192a23a7476683db19f526ae25384b10aa5256e74489ab1af9245e4ae850712b51dfe05389171fe6268c3bf46798cba194c2d1414d829a2c2a046c679092d021e0468001010d037e06d80df19e526ee0f088f893730f6c36149b798be066472349b59fbe118a4d9ce9f18be0ca4758420780ea081a0d0c6b70341243e26c890e874f17cc1d349b189a62a0a154c5f3055126be2fd8b6a934714040a948e19346238456784071585235e704815b1b1513ee27d8c368c1f183c46b435b86b62a1a4d5c15d1bfd26a670e815b1b7926767cf899d06660cec1908c90934f3ddc66383291f4926960af816b1c6118263e286050c123b42492c0610b4106860d089251fae066463048e19346105447049a3956a2ae42078ab093430f4c1e783d119fd26764ce8323066a3d824cecc9d063a32da4c8c94306f625024c6c98d1e960bcc7b4498d85f20bac7c84949989a25224c4c2eb05f20bd47c8498799763e6c1948f64930b1db469e83d1076e350a4c0cd871d860574702497f89b615522ebd0cb0bad0dae1bc837706d62b624b3c3251959259600f90dc92bf3f346f9815d1c6d254e70f8dbf02ba3dfa3aec4d5003a0f6c3ae85d6926f24dc748465f89ce0dec32f495192a233fc1ea8cf492a30f641eb8ea292972adc0f98a249293361475d815d1c0524de6bf815d1c0124be05c80b7125d24ae78c81611c29249e75c860e924b06840cd8fd6923f14342858ae28d87442426c801f0d85247603483c520d9243e26884cd1be9241626784d309b23e1247cc4fb02a5200e0ae880291ef16b47fa48f59c86066c76248f39d8e0f6c67c43d39d463a6c1e98cf491cf3af40cd8e4091c7104420b88448917115c090848a91c3102c55f48d7928a2504207893c8c1f183c208841912c122ce1b68aac9157105441048a98f620df43d948a7928a24ec20a8940914700741ed8ff4913f437c0d38cbf034a437a404c809113e3aa41758e9e913f0bcc17c8e9490133a9c74d82ed1d85067e0cf8808913b362c723819b1d9d225e19083331d2d1f3644b87cd1d3e0ba475448979d323a941768eba833f067c72481971b19202671e8e93033635fa402c00b00951f5e5558acc878734fc1e18d248fa33b0474d83251d591f3617882f71d291f167438ec30c063b1a39cca9508dd1c4606587388c9319243e246cf8d9e08da373c113023200fc7ef46518cca14f40c58711006a047a153c2a70bd609640fe86510dba1b9c3e5c23f021209b20dacccd1eba06d41a1833f1ec11cf6318866b0bd61b860fe873d0dc22d4223bc47704dd1f1e34c87448f8b14cc2a8479f8a8a151a2f4c47b0bd11e0e03983e48efb0a34461456d8ada0db41bb881e8eeb0bb4412476b9e1e3c641768f088ed313842a8460b9a9637bc10f8ef88bd317a42e690c50ec2182a0bec17d007d1d8e02b837f00c51c4601c87108923124417e4757803e006c691474f990e3ccc1948f228e9b3cf42bf8f3a8e970ca469347398e7210e23a1c5bd041d0d8602b83608e7310dc1d184728e6341c42c185811f911c763a78de88e2739bc0eb8e2e8e2314f40c54649894e1922387c3fd21411c2e097812b039d1b6e36d869d8d3a1c2c20788288db71b6c438470b88321a72374cf9b1eca0c947d846db90c2103441b469d90b210444174649895215da2b6c84106d620ba29dc53b062d00be017802d023d078e33281e103c631ca246c66508a62b5c7fe447580f209cc1054051a08e195c028869d01ca3f8c028809b0cca) (q (ReplayFast.packedGroup 6 0xb0420c86730a6a1ecc49988eb0086223c4038a630e8200fc1a582e4808702dc22b828f00861af229ac67308322fc416582c10a0e124417e86fd0e5e122421d853510fa07c443f45358aae14d40898807079a04ac2f4c1a10f3914d67fb80fa81a301f4016835506fe01841b4805712b61674068817d13462fc416580c30e621bec338888d112221fc4408885112619d429a85070ac217a412f89af111519c6338869f12e519c63388507092223f44ba89311226158401285e91242258412f89ae8923048424846fb946a1bec49186550e0105f6066817c892319d4283841909211cc64a189451282251c484879f110d030e00582a3018611e67fb876081a301f4016837f00c20da402b895b0b3a268c16582c101a21d0411f80cf100e004c06480790d5e248c23c8535128e2424443817b125111e64b988fd124225d444689691262244c155856108f21cf229ac53511221a7e49a80b302f625ea29ac6750a0e1064248812111020f864428893004a220a068c07d005a018402b895b17e20b0417284b71fbe030625884a7028a047c2a89009039d00b603e80570582018c06082e5096212dc27c802d1fce02742319016818301f402b806312b627942ce89a30582028406086550cc217ec7f38a3f0e820f8406882b301da161a24bc90112ee07c447640d180ae018c4fc869f092e03240688013097a405a24bc49721ca1bec29a87b512e62404448846306fa0acc604812112da0a1c4bd857f16bd1bee51a82b48d3f072415945358a0e1cc4604841911f90f864a18945123642e415988df053a24244948025128d030603e895b17e20b041f080c089cf42e446f43e1a062264402b80a100c600bc81888a914d10306050807d00ae018c4ad89e50b3a2fc4160802f209e01dc00987b30f4e1ed43d08507168101f64d1859d13ca256c17082e3094e12c427e869f00be017402982c1138642f429a811509662fc40a290310182139c81880a1209e01cc03e83a10bc60f8442e86fb1295139e273837d06eb0dd449c494b9eca3edc1ed8d34818325c44a6894112e623f4283837303e22cc4474818b053a25d448980c1224a0a6479d4535828a3134818904f08be3abc1d08535129610543eb469f85c613f41708a871386256c5f882c1148202848278077002600bc34f4aab8242110c39a4a418d0229024adcbf1058216e44ad805f0702270c17082e309fa19fc520c0a10cce1d0423190451482401a4adc5b913ca1c1a1fcc38312b5025e04b83f89513106428684909507015c1c0806294df11bc0da4a69802601dc82749e58b3a0b0429384f52236274c172852500ae1b641c084af141a279480b4a0d80ae018a252c459024212923e7c7cf184a283252aca17149f28541948a0f949e05645074a4f9876059c6114a418e82199c066904487c30f8442e890c8b7315a4543444f8f52113c3d8423d8b7208f229ac45f05ea285a299c5330a6a199a51fc009001600b251ec4a721e128ee26c862c9473352467182211a15193e0ef864f22ed09ee32a82b48497092c13d4a378a6614e43c24a3584be248a518c4a921d115be4ea82ad0ccd06060c0856f0f09243e357807d1fe500b6160801313ea00b2482c22707a21b8a264c905121e370c2648dc094530a8c157462d803e18b22c0c5810b0634e2316c62d059116067b485811f09289e32b87848e9b3f3c3a64923922a25e44998977004a248a512c1b90285288e66583b719851c8e391816102ce35a2391cdf502b238e236ac7230da9094e2f882528e231c442374a218392401250bca171aba05846e04a1782ce05647104a15942a059c0ac8e26942b37640b08d5e941f058461a403780ae00da016c02d1fcd28363e78d5b02c2368a479c5590b411f3e0b388f28f970c741938fb48f8f1f1c18e832919751f1e7cd833519611e5632a86610b491d86160810e8e3f0594371c4d914d11b7602a81ec8db3015c2b483811fcd1b5e27b86ba8d9f14e40e085b08d970df467546bb813e406a043d097010d06c614381b1034606a20d8c1b11b1a06bc63046af8bf6379234bce83043e33fa11ec23d1b891a4e077846e8d0f02b485690850a49190e2d689cc8c23088411782331a011836306821f045a3b82306cd1b0432343a2ddc67b141916d62548a0e8b13136c2cb85508af712cc25585248abb120c544427389561542109c2730425140e26b911689d3088c6c7448f935640d220dc055175607ac2b9901a804b0a3401243cd830600d42dd4315862a334464f8333198108060358200862b0c5419a83411f750c567c3833b1ed90a9e25e84af0ab109b60318119015d09ae03d8589100d08fe11a870a80e70ff4200811f00e642f211ec1330b723ba410f8d28846f0edc1e78cc4846b12f42578550829f12ec2568550827b0c544ce40a3814631ac2f8824e821f201c07c410da0ea167a085c687029d042633b85a282072bb40758ff681fb03f46a38f7b078a3efa07ec6bb07a20eec7b940df883219cc286825b029618445e087610206295206ec0df182a037462940bd8376050a04ccbd3013201842428099090202f48138bee817b0c745fd40bb8b2e018a04ccbd316120ca45f783412256303a042c37b091d009612c81fd0bd618c433585cd0d9e1b2c3b0876f046e08d47f5860d0c8a190c040801b02460f34264843b0132) (ReplayFast.packedGroup 6 0xdbc25f82c3092208b42b68d231a6213641938d4722020ed427d862c892309bc12380f301ee0dbc25f8011095a345c1198227043e3d0c77f8edd0922177a27ec4bf095a0ed42f2816e84df091c25684bb05860fcc137855505461562137c2c30aea0fcc25684bb050e15442cc82b2848f0b0c16284fd04de0fa4056824707e615d416283e9015a12b425d85510b320ad22bac2c30f8e261c7ad8323192d091e82b824684df13f4008809504dd15b6117822d1a911556161874e89fb12fc25684278b3a177a1f9cfa907e63d6c1978c9686c3269c2138f5b065a325a123c00d05820b0c025806106c215b41238f64884b1e2c40687fd0ffe10942ed44fb845a089425684b5150241ac68a841d2052186c676815d1a89130e78480ad1a451246131820e89130044579436f8586375c6de8329063a30cc1a5c0611bbd091e16082c306c20d2c40f8f9b06de091c2b6434b85861f1c3e581c906950fce19383f288ef00fc0c34427864a0cfc65843f3868232c21f5c2870cf60ac2137c16f1045091e3bb883283cf0ca462d41e3895a05120b7c2c51a7a3df40b1cd49078a3f02086c7cf02c5020e1f98426807f00fc25f8011021a05bc1088055095a003425a82c3058a167427385df028a406c8408bab03da05c432b86650cba0acc15a828704aa02ac056811f07d2034c2e784310876020c0f180b281072aa41608825047a1cec17681e7102e203c3c680831071078e3c5880d04de1fc2086c1e30f0a01540f6810d096a406c12f84e704e20aba0f2c47709121e6a0f1c657056a0acc0f280ab03c5079631b81e483cf1eac426850910a1079602a81e70cae0ad42b584ad0d9a3f8c25a81a1203608e427d410d801a12ec1528189144e0aca01fc055001a091c85984c3048e07941bb84bf095a003425d82c52032177c086829f031207fc3c2803f00a20fac2e78490821b01540068247216612ec25a82b3055e195c8148785021a0622123c4b51452097c2aa41e5895a05140f28049142213f20f2c57500aa003425d84b5216607943c28189053e043481482ae83cb198432b86650cba0ad4159824701de07922bac055001a12d42aa901b2165155602a90b70cae406c0f6410d853e043229ac6110c1913f6151814f03a513ee12f87be89cf097c04f827b049d125e16182c5102e0d1c41540f1858a3f147de83bd1ef100fe25684bb05860a8c078803e89230b0c16289511d6a3b3475f8423108d1226439844310d111e631884a488ef11dc226845910c911de3cb84410f25117623b845d08b2212a23bc78f08a21e5a02dc57505820b0c02d836688ab12fc25685e487fb17bc1fe443385820b148854379858a104c20b840910e227b442c4377818e10ca1a5ca79029d085e02d8fe8821b3f4415940e1894e12cc28d810c816f02dc0908673081e1a3439687290e561d9436f901f202a038410b82231f550bf613186b8859719fc12f82b4851f229c1478973082e2562147c4190826257211fc3010dca0b820bdc17b045e18320bdc17b19ce087466b417b843608c46cf41018dca2a1c0f640e78e7211ca021c29308ed00b607383012086029c021802d130205b427d88bd17e20b04200811f00ee00e42e240e7805a1b9454386dc8183106453a40978b7e0ec203ec2a12121010e27e85fb05c900fe2aa81b4805b268c5f882c112b601f401680970182010c073805720061f945238a07007e286c012823f1425039e801898b03ea290a021c0c1012e00b44f289a30086039c0fa81011305039e4d1895b0086030404b802d13ca040451540438182025c016807d00ae256c5f882c10086282451587e91496097420c803f06ee1154073828d1439010e03e80c100ae2fc4160828f0fc22804517803f06f628640bd804311590a3e03e80970ce600b402b89e513460b2c160841906fa1b2c22f86fd0256051439784a709120b94050874108c6201c46840c1805a07bc0f9809700fa015c4ad89a317e20b0480180c113e221ac01f8ae9151a2a940128a9b047f027c12f827b04a1030601681ef03e6025c4ad89e5134603044e381018832030e0a1845e818300b40f9809700fa015c4ad89e50b3a2fc41608101007e030c0604101895e130411f8879100220c42ef806106ee17342868fb8818719cc5f882cb008e030c0318369051e143420c8a8905fa048437e88d50e5e0402147cad5153e29840bd88ca818300b40f9809700fa015c4ad89a317e20b0453180131fbe047c03c80c115aa2a7c53080251532037e12f9072818301f402b8097005a07cc4ad89e513461434060806106ee2cc40dd8948818319cc4d18bf10596018c060836905ca2a243578121118203462f580de812f00b403e805712b616745f882c12006025c5698a4910ea2b9c0f789f7007e2bac0598aa706ee05ec02188d2812f01f42ce802d2006015c5f882c103ea07cc3f5898f145a29340598379007e287c522817b1162010e02480c314c500fe14e82b31fa6359a016c95b0b3a034424b895b01a20a3c03e802d06fe010c030836900ae2fc416582c10ce600fc20c847909221ecc1a5888f08ae1224396871b0ef61d0408f809712c512465f882cb092207c43d0834b10fd11e6165879d11d6124443e834b853e031423c428f89ce250a021c97111fa07c4474403f92b6034403e802d06aa01841b4805717e2))))) (q (q (q (ReplayFast.packedGroup 6 0xb141018215044e091e76a83f11db1085616082c51b320fc46ca420385820b1468483f11a0903c60ba824701e2080c21987fa840712fc0088203041e1fcc208840d01661ffc13185f1217d080e056821504de0b0410183f11b2a3b54776801f0c0a23da101c2c51b32080c76c421584de0b0416182eb042a3baa137c2c1058a3b941f88ee281e3091c0ba80f0848f12fc00884ad0056177c123826785fa083a123c4bf095a0b0c16285df07fa1fec12383f11dca31a41948eee848f0b041618eeb1dc608561948c6684071c7c73e4175876a05be00882c502de2bcc4c2416f876a11520afc13b1b0d050673988f51b0d04ee09d8c49034a390a09dc18f0332316a07ec1170ccd03c683587f880570f8c2444007800e05940af8d62800f361c0ad8e04800b00040c690888007031413e400183c6091c000800500060b0401580f1000e3c3c63b82e91ff503c616089db00c201aa003c0ad095a12d41628525073e186c1f44003848e000407882ed05d20b0c001800681e3000416082c306523e22035cf8f05d20bdc7cb4005800a000412382c105863e2417482ed000f3e6c7d3806109760b0c003402b8582373461982e90695001612a802b000203c412382c1000600147968c8705d2018479c400589760b04161800500c2276c003c58907e5001600682c30f8e28843e54003865200060788247056e0b0416182c51e9e3d6c7b78dbd02760ed40ba8001071a0e3c0018c97000e0c1c002402b850e0aba003c4bf09a6135c7bd91011ef9001600b81230542050416b90ae800704ec1628f6f00020e3407e80f11b7a05d409182c31eb6091c15b82c105a23dec05480ad09a614b41ff8f0904061a94353826e800303f40788dbd02760ed40088267048e36f40018f7b01fa03c409d8175056e0b047a782c31eb60b147b780010a5a0ed40088007005205ba000c52d09a6001400083910282108c35382cf0dee0c3a001c0fd01e236f409d8175058a3dbc1618f5b05823d3c10a82d1192e005c015849b093e128c0a086a70d0a1c541cd8003060a0b72015cdbd01e204ec07e82d1192e005c015817502460b147b782c31eb60b047a78247056e001c03583911dce45b47be84d702821a9c37b86a5059e0c3a168c00d01e6012c05681c9055d085607880fd005636f409d8175076a0b147b782c31eb60b047a7824700220adc16a838b042a001c133c01702df435c64b402b85863d6c006802b005205ba10ac2c31eb6003415b849b0a620a840b7ce61192e03cc0e0804a800f048c0b782d1059a001c34187190d4e08520b7c123061e05bc382870305aa1ac438b8215893a0e6a0b7c0070e0a0c3a07ec24701e20b047a782c31eb60b147b78dbd027605d43ab80fd02dd080e1608f4f059e0b4c277883f1c3a016c84340fd876a12fc25682b7058a178c88083fd01fa1fec1698389084505d61da84fd091202b479182251e1104ee6de81750276085410f84c2827704ec7be81751b7a03c4123830d09a63dec10183e30ff1080e1628f6f00d6048c3ab8d2321860b147b7806b0b660b0c7ad82c11e9e003425d82b70d921c54101839704ce0b54341802b0052398464b81c103110c361628f6f02ea01ac2d98dbd02460b0c7ad82c11e9e091c15b836f0eae0504353871522060e5c16982d5061a1a921b7c13b1efa03c425f84ad04770f8c2f2413b858a3dbc0ba81fb1b7a0b0c7ad82c11e9e091c25682b7096a135c110836f1a4602b4784823b027605a44d486871ef108ee1628f6f0b6607ec25684b50d4e1ab436487470402132c11d8f790d0e3872150c123072505d66de82c51ede0b0c7ad82c11e9e091c15b8ee705423df41b781750452130a0bac2b7048e0b047a782c31eb60b147b78dbd1dce0a847be836f0b5a135c09184bf0022083c108907d04ce1fec169817506ee39821c9c01700521d4a1bbc4bf1dce004410882711a4602b4157426f84de04ea1b7c5ad09ae048c00d873300d21a9c3588715072e0e6416982d50d460c361868682854303c41bb8d231b7a1d5c12384bf002212b416082c5041e084483e841d0542089c1318f0885430b14161834704ce17247b78f5b05823d3c15b87bb0ffa1fec1c982d3059a1fd42118f7b06de3c8c15081c90ec610921b7c2c51ede01a41618f5b06de133c7bc861b07d50dbe0918b6102ea0dbc64b44238246134c29690af02810dde00882c307c645b486b83f286df070473040f186de03c46de82c306c20c9419880611f3503c61b78247095a12d421f80f10a46149433b82b484df059474d40f185820b0c27d837701e20bc41378f8e86ef0ddc25f84ad05860b142aa8f5b1ede3de421181690f561ebc1f2843120a6177a2aac4fb05860bb41928fa689f70b0416184fa887f0dbc12382c105860b1405683e7073e10fc27dcf89064a3d3a21fc2c1058a02ac1ff80ad07ce10fc07882ed1ede0f04691443f8f562114166883d00b6421c22f439f85820b1405583ff015a12fc00884ad096a148c2928b470c36098c0b7820f0ff2211463c883c86ef12b425a82c105863c247878f130ed60ba42918f170b2e0c9c78d436f848e0b041618f771f2a0ba47d8826f80c20d82123c2c3048e09bc1b783771eee3e9418e80611f610dde1bb84bf095a12ec25a804900c21f24818843f073d124604983e686df1fcc137824701e6) (q (ReplayFast.packedGroup 6 0x1b6a027c04f007e1f8c015843b20621a0431b83690eee0acc42d814f10c60a1c14e88290cda15142b08819042a191c81d8584809f05bc01580f710b2013c2dd80f2809f16ec027416f805603dc81f40f3897e12b407982b681e30184046407d822602ba027c845082a2182015c1e3053600ac078816f07de013c0fd84ad09760b0c162882f0db60de44259065102615643ff81fd10360d1c237809300f90a6e01580f102de0fbc0278407081a1b6c411829b03f64194407846f0842125c0fe87f2853707ec832880f095a12ec04985590fe601f40fe881684df0bec7a84261855600fc3f3417583a6073c14e818a80b7157c2b0884100b61f9a078c2c1058a05d40788261065e0a6c64a417585820b1411b82670652330c1f88ca882df00ac3bb816f0a8605d44198545107105be0b7802b0eee0b14137814f02ea08dc4118329144509be0158777095a12ec2a8826682df00ac3bb82c308c2053c4ce849318de05d44158839106605bc40f4175858209bc0788261065e05d414dc3f1191d098616082c3058a0982078c341064e03c2137c2c104ce08dc19482eb195108de16082c51ee60fc47a9421585820be461e417585820b1465182eb192905be181854504cd03c616082c3058a32841f88cae805710cc11b885901e22114414841710c205d43bb8845105212b425d82c7005605bc2a88f1e82df05bc422402b858a085463e8c9500560eec60c423781e22114112c413105105d614385ba81e303c42ce86db050e119c230879110aa218c161877710b6053c09c899d06fe20fa078c8630b7603c43c8804f03f6218425f84ad05861fec2ef82990b9a319479483291e6d03c62dd84bf095a0a6a027c4bf095a03c4219804f02ea1e4411285bb053508962dd820384de21820bac0f1009e05d411284070816080a112c0f1009e05d411b82cf044a03c40278175046e12fc256829b01e216ea167c4bf095a17fc207884b0537024c15b427186f2101c4174247859e212a11bc797081a1e320bac175046e214c2048838846f05d411b840b0822208a11bc175097e12b42dd88510bba085411b85cb048d099e16082c3058a099a0bac46702e9099e7d083f11f1505d62dd82710f31013e0278267082205d441c82990fe505d60ba8267809e10cc34e826710c509be471882884cf17fc16082c30eee216c0a7854510522aa42838f85174e0d5a123c2c3058a0b747d1423785820edc1dc83f11ea908561628237192a0ee464f404f809e03c481f417581e205d2027c43301e2013c10a80d882eb05d41338246842b0854112c5bb10a1085620382038b7621c206cc84506f220a2027c43308760b0c1628215009e216442a8121068e2064431863116a219bc14981b70dbe02043b7906b0b921912027c215076a03c416082c504de1034027824701b2080c1f88c2d045e08b465583e31835080e618822f045a33141f18c1e81b3003425d82c501b20fc46188c950d8606340cb803f030e311a06cc00d09760b046478c2d0d86065c0c684771885013e20683b505820b0c16282d101b2013c101822501ae09867ac83f11e91089616082c3058a371c1f88dd484070b0c162820307e23754697822f07c63e8a101c2c10586371c695822f07c63e32027c0d9081a0ed425f801105820b0c162804f07e20a6c1f1820319ba34740d784d912ca0894107821104c2344214dc3f1076a0b041948db71eaa08bc0d780170c85013e20683b505820b1416983e3009e3e4c6e58f4d045e035e0d786c2809f035c090847b07ea0fdc16a866f05320a6c1948029058a36ec5e68f75002e18f428189cd0d4e128c37b804f061d0b5616283291b763dd4117801709ae175c28142d381b212fc00882c3058a080c6908ce1035e1b0c112820f0422344c130c34704c2219a168c17504cf0ca416082c504cd09be16082c3058a21941a3881b10e60a4c0ba82470652099e79083f11e39091e16082c518fe0fc4642421588420354237417585820b0c1628f2b07e23cc2078c43301e205d425f8011095a091c244884504de21442f282670406085411982d0859f1034411426f82ea091c4718822848f12fc25682470bfe09bc15bc5df20d509c6208878c84df03c41f1824704de02b425f8011041e0b0c1388605056d09c625f8011041e3b6c1688259102109be00883e3097e097c273821104de09c414e86c710c61734167825d0f590b3e6d38e53033231ea123c247015a091c83584bf095a0a8613285de848f03c425f801105860b141508247041e08441a3826f10c217c417e83e3217e11ba137c2c105a600ac13782d5059e0b5c1948c71044e306a16bc2c1058634ac1138f0c859f0b0478182271a3909be16182c507e209bc16782c3058a089c60f8d21065234ba169c2c3058a0b4c16b83f11f46331416ec3291ee90b5e16082c31f1a32ac1948f5485a70b0416182d305aa08a47868c7106523c0a16ac2c1058636dc6e3832918590b4e16182c507e209bc11482cf9b7637541948c3084df0b0c1628f1118ea0ca4783424781e20b0416282cf04de08541f182d10452091a168c2c1058a3bcc1f88eec859f167443042b79da6318c1948ed6854303c4143843b097e12b407a846708ca41ac2ef85c9054209bc431885910aa19bc17e862f102219143b786df133e0a7c40c42a1897e0044133426f8582) (ReplayFast.packedGroup 6 0x2e7c89c8c0487eb2ff459a43ef85e218fa1e4c3c917b10fae5e290c9171d0f261938bf487532c2c1cfc16102ba2cca0b1c47f0906058c4ae439d8a222c121cdc01b10050e662088adc872f2c1c5a281a517090e4e8948bba8723046c30d80ae8687088459b433d9736087c5a2432b80c22fda192cc0704662d0a173c117165e2c441108b18822f0b9c5d0821f1695036e23f848501b60c9408b8bc906624602192d12b0685036e19286650cb2169408b84850902036c1898bc9022e121424080db06260cfc0308b02864b045c242848101b60c4c1958bc917e60cc42cb8be8822f0c94196831f15fe01845e540db81b6045c18f83251795045e19e853701b62fa41988bc881b712c425e84b9067a0bf429b8597072214e45b68b8100c210ec23f811709022c0c28881930102036c07d88d111410e4619e8597065a01842e3438f979e2ff45c8433d86860cac5f9832517ad0cae19e832b17910d0e2408485204e0e3c5eb834315fd0e3e19e833f16190e3626e861b08390e2e45d844d1509091e098812d048d01f626f809300f90db6424836d10750e261ce83fe86f333fc677822119a90dde1758ca686df296c52f840714b100f601e8541030d0dae6da82231b210d5e25b84af0a490d4e32c8657023e027c1608adb02ad0d2e28c84990a2d0d1e27c89ca868b0e942de807e800300044da40e180020382135c00104d50c3e00085d8861b00044fa430b800213ca067c001019d043e000810e860f00044ff430580021712181c00113c10bf6000834485bb000437342d98002118a16bc001100d05de000817685ab000485e42d380021a82168c0011d550b3e0008ff8858f000416c42c5800241d2161c00120490b060008fde856f00042ad40138002004a155c00109890a6e815912d0b3d05ce0b9818f0e9105ce6b88193185d052e2e1842b0765037606e812b025a04340a580ad0555052e095812d021a02b467440dd825604b422f829b0542000c09880dd029605cc098812b1b1635ec4b58d8e82e7006c0ae8e810ee63b4206ec003026204ac096812f1aae38246fe8df91c16006c2d7806721c2180406e875902e62de214dc081054204c4095829b0e760574158c4e91af50aae66a815d19f90a8625784c1084d03762d780dc853704c4095812d053635ac10f8e12853704c4095812d0466356214bc297106a20b42078826852f0a5c20c840d10bd0a5e437841110ad0a46095812f02bd0a3632e85a484a704c4096825282f70a1c0bd4289899e1afa109c0790425032e06583a884fb048439a427186d61f5a133c2550c11098629e848c846f1304007906101e62082101c4c1095e186c2ef41fd91ce36120cbcc3f032e309a06fc131025e080c133879d01be09fc329826081bf080c133800301be1e740a58131025a1f0411b87b903fa383206fc4af097a29e4101855301be09c2133c27d095e12f453c82030aa6099a13ec4af097a29e41018553000604ac09787b30fa607bc0cf4267800604ac097826684e3000c095812f102a1ef4133c1f1033d037e098812d01bd098600184c1026204ac257812d0fb216ec15887d50bbe1ee412f85cd0f7a052c7098e1b043235aa001c4c70005091e83987a4846f08dc3dc87ef0522202a11bc237051a0a5c3e042378fb20a2440e422586a636ca10ac18f034a3102001c131025a000c06f87dc800716743f580030fbe1f6c01287ec840704ac0978a79046a0732001c131025e000c3c484c1095e1f6c101827f0fda194c14c82b1042a02b41508131025618346da42158fb6173413287ea840704c40978003053a1edc095812f100a0a9c0d041e5895e13042f241e384ca17820dbc00100260b643c0416f850209f429f86ea82c741e4319414f95a223242268ac4826f13b4267815d0a2903ce69e876d130a058a078c0f110ae102442440f18826103442140dd8442273206cc0dd1d1d02de62b8e9706823aca041c4db0aa1016e11e87750e7500fe5ce8cb91ec60cbc64f402b899a0aec275868e80230a2c22180b680070a7c001400d8cfa0e0c2d1400586161a0a000c01100020634256800d097600fc0c38559002200040028140802310cc01580f301e242ec008886d009f19dc891401181e600ac07890bb10e61ffc130804f0f2e04dc23d84bf00220b0c162805b0cda020c1a38431103608443149065102617b4370408381e600ac07890bb01b221cc336805b009e1e5c3ff8299058a0f942e48261026e11ec0f28865017218bc82887790ede1bfc041873681b3013c00880f3005603c485d884b10e6117406c40f1805612fc25682c501e2177c1f240f3890e03ca09bc04f00560b0c1628791029e21141f283e70b9202043fd816f10b204840f1886308b219bc14c813710aa0d1c40c9147036e41940fe881083c7053c42286db02df0b1401583e5097e12b485d85de829f00ac1128a8f10b1036604a802b058a0f2469283bb1ee1013e0a7804f005642ec06c802b217609c401590bb009e091a0a7c04f01e305bc101404f80560b14248402b805610cc079402b8eee10cc02782c100562aa40a780f1082221dc43d8545046e08541758f9881e310cc027814f01e220cc41c854504ce0c0c801881e81e300ac219804f01e211840b7c16f106e102c411416f882226f2078c867082220aa015c0f10055013e02780f38b3a))) (q (ReplayFast.packedGroup 6 0x4cc4708bd1161604cc1a7814d004217fc1cd8606804f00a4013834c82c70fd445141298042036c04c891d17ee45945fe8bff009a2e5a093c021123902e605c8aaa823b120c2408640822f036c04c857d022e2f6459783b722e6301a08bc57d01b602641e783b9163e45cc5e7410b876a0dba05eca5f081e02ca033c02114b1013626a8b868057008423f8483090a29ac1668a7e8043013405e802b0cca047481b8a25028a00840f589e8809b00ac05e804d213644b45be8af706822e22026c10b0292047433281ed017a0134015865908fe120c3319037144a44b4585861f00ce167c0b081d711fe240447e88fb0afe103c6054067817a115402680670cb2120c331848116de2d9489c903707d22c2c30f816102c5042e05e8455009a019c241848102162e8489c9066821702f422a834300ce0f1c1ed838e820f2e4488e8b52817b04a408380bd015a2ca205ec117020e02f40268129090a049c1738421165e2c441d583b9223644745908b13004613bc1f48b1f0216007c16d90aa822f04a4056810716520134242842107560fc488d8b20820f02f4026848501020c9408b810722360fa40fd83f117ce08cc59e41fb809a02f419283bb09062ac4085c48308fe2b74094841904ca2b7a083c04d0cb2198c30f81070216045e0268c0d04662d12085c47f0906183a083c04d022e00ac094811d075214ac010404d8252036c04c9165009a041c08581fb071a2c2c0a6834f21462d0c5a28b3b078a007426682c90dda1bbc3428689084a2cf481984a7043107ee033810703f5042e083812900ce042c0998b0b071a07ee8518b3482670be4219410b875a041e085814d1616057408380db01324594099843315fe2f3c5e881fb094e13848198bd7178e26c41e5842483f704cc0338b91020e2bfc0858b0b086605340ae84cf069e10742ff85150e8a1ac48c48b7c8267042c58581330a1e0be48a4413382160534585815d020e04cc02680db013245940fd8c01078a0e5c51d41fb82160534585815d099e0d3c083804d0036036c04c91650afa0b2451d86ed0dea1bbc34286b10d1204dc28985ff0af207ec34d841d094e40cc21381b3160a109458041fb82160534585815d020e00ac0338af9136206645cf8b6509c2108a085c4930251041e24c802a809b00ac06d809922f204a403383ab071a2c62015c129009a042c015822d14f900ae08381fb009a0534585810b02ba00ac05e8bbd09122efc5e183bb176e0be451d81a716f5041e085804d03f6086c1168107176d086e06d8099201a0eaa083c10b003e07ec270804d029a2c2c0ae84cf069e00ac05e8067171e2ef42448bbf083a0f1417c85ff020e0b2210cc41d0bfe0e7a085c02b03f62d14026814d017a2d0c5858b3b05f21334085801d07760b243768685084a45ea026c1fb025200ac10c838d009908660fd80db013208641f183b5090a446c094802b017a019c5888b2916422c9c58c8b1f05d6007c26c82c90dda1a14212911d162508660fd84dd0252186c01580670a5201340568b1883f700ac0fd8b4b178a08b40938b2e83f707ec0158b39046612220fdc02b045e08c45888127815a04a205ec0db01320e1c8b29173084100ae01580bd214644dc5ec8341182502f601584852146051489b8b0f0952304c80e83c8805740dc092823104362bf405e8b67024e40dc092823104321204241845503f644e481b812504622ef41e385ad057e2c2c0a28bb7094e00ac8198bb8843740dc0928231226e2edc1a08bc284331204242852f0a620e4c5e141fb80ce2e3c1188b18825311ec0948bb503f62e8c1178231044107ee23d8481090a07ec10c8b370e4e2bec10d8bb322522ea41948ba4843711ec1a08ba4843311ec0948bb50902036c04c847f0466453458d41fb8952036c04c81fb09c6123407b847b090212141898b7683f711ec0948bb501b6026459b8233163603d4246412988f6019c5c6811b0cc6120424285bd025205340a48251041e00240fd84a909c20c6c5d28bb3064e2ea20fdc6590cc62f52094c11b015e137423d8067171a16f406d823b0131019e23d8067043a086c10c81fb0252088659b9037024907ee5978b4b092209a2094d0a3015a2c42085c0db013211fc2408125075614441f1846b15e1019e0fd82210446019c02690a31789019e1108b2b0442087c04081fb01b6026424b8b0b00ce0b9c8b2814d067a2d0c1dd917b05e611da033c221092e2c2c1a7822300ce04a4332811d214628940a2909b03d62dd45ec84a7161e2e2c4f58027057200748198b6317ce075c0b080230215125e81b808103f6125a24cc0db013211fc24080f708dd08860fd847b0912088458d83ab0686125e17384938c3613742bd85de868740dc1d5422188f60d0c11080ad206e2cda248d0371695088611080db013245e423d91528687036c04c917908f609a405683431769123606d913d0131122658e847b015a2e8a23dc2550cb20ad21c5c38b08b2110445c447787e2109437c90ce88c72b6c009445d8292053426e861b20ed115681b826888870d3c887443f82b22e0a219c50f090612141708bc6873f0e7c28a4427980a2f94212c3f12015108e29c81bf0aa51086240848305ce44e41928b26881705645bf434d97920d345b443f58b5a16bc1fa8b4287fb120c2408b9522722faa1fbc4830902) (q (ReplayFast.packedGroup 6 0x4fc0a6894113f60dd20a6c37d06e627ec4a6413f928625c41b889fb129d04d6185870e8267028405741279b662d3c10f8edf0486049a094c4d90d15049e8218f2f203613fc25981511b6642b47a3821f044e3b7c780875b041a403c88684031e7e03247a083f1003a077c0e68e5d1d26063c0b388e4824b04d46c54103820604946a183d51a4104961de83bf1a51040e1e18d4e81b7017c04f826320ca007416c80a301b60b5c069c03901a502662b58b5b00aa4204081801d01323c5482686d2820707fc5ad8a790ad619fc13b8039020645dc0c490930c2e274a07cc6310526176a062c0c5053e03e208fc11f1dfa271a091c2331371047e2a4909e823b027c08e84e6814f17ec053877f121e004c16a80cd0039047602a8785003a00e403c8012823727f41714005800a0d1a08bc00513a1042e002864e820f00142994097800a025a081c0050add036e002824a81af00141e64073800a01ca06ac0050205028e00280a2817b00142024099800a169a017c005005d022e00285be811300142db4087800a279a03bc00515d901b60028ff680d300145724067800a1702032c005059d00ae0028076805300148174023800a01b2010c0050ccd0076002811e803300142df8be2800b007400283350031007600e80050042008c5779135160d008e00e8019000a44fc01580db0132120423f83b508d5008600c8369000a008406d8099004644fc01484d9003e01948b98067161645d409186e3215605340b486f10e8e02b45d68bb522be1752033c019000a121488d806705d20bd45f04067890a446c06d8099227e00a40329173000a007c01086650dc642ac37686c900ce2f7c0438b55025a42b43b38239040201a45c94087890a446c20540678052001400f90ab0dda1b2434280db013244fc032917300ce2fac0438b57084a2fb2043c0db013245cc89f8beb0042199409690ad0ece08e41008b9500d301c42314067800a0c7400c4065800a007400c802b863a2c8a014c01d00560494014402ba06e00a2011c019000a12042428023161a44a418e8b02804700141998018803b01940158069000a0f14011801d0032008406d809906660cd418e8bf31606071c89e802901aa022c855402b80ce006400280db01320ccc18e8065005645945f5406780320014033831d00ca0ff400280230099019e00284d50046049a032c00500320cd4199912b227e2c32015c481090a304c8948bf480530064002831d066612042428b4922522cfa011c0050032120c24282e905ea0b845f04019800a00645fc8061160e45a4002801917f20184583912b0682302a00cc0230cc6196406d8099000a0224175802b07e2021c0339165003200a400280db0132459408b802109061204293857b0b2e0ecc032906d09a213546094019800a036c04c806722ca045c8b98061004211fc5778b2f023a00642d78ff5081e297a033c02108fe120c06b8b270216036c04c86590cc6019c1f180bd015a188205ec02108fe02f206bc11b08fe120c04080d7072202bc22e90a30c1e2d6421f8b4281af15f404083e900cd021e044802b07e22fdc044800505d6036c04c916522e62ff45ff8b97009a2c92011c02300c2036c04c808722e60eac0028b0b099a02241758128810f008c044802b07e20caa011c08900560fc406d809900460eac28891731609008e002808905d600ac1f88133004604fc585802105761bc43a38107010e2ff406b8b4b0c02058a06bc00501120aec37a86b105d60084361918901ae3ffc0cc8b8b000a022415d86ef0d121bc43a384cd00560fc417580210c02438422183eb07ee2d942bc8a92810f0014585808905761bc439086f50d620074175802b07e204cc09f84cd0042301c5a1860111461d7484785ab1ffe107c2528086827f2c2c06d809922ca05340918b4282672c2c044802b07e20014092857d05761bd434c90a3000a04942be801d1616008432c86630c3e04cc6038bfd220e2e82099c02121a9041e06d8099160a45945fe8b0f21c22be2044c08917e22f740308b00811302245f88b0b000a0be409f80410046048c0838b3c82470014010815d0dc5041e58580210cb2198c851861f21aa2f9a044c48522362f74002848522360184580847f070a165c1a08be48057001417580210906296a011c00501b6026408b83b70afa45941ce400597a2001401086590906198c242802305c22f1c0158419016600a613286208047008423f84830046009e52f840f14b5008e00280210cb2198c01186210165008e0108265016500562068ade800b036c04c811b08fe120400a8aff000a02bc1f1846a800b036c04c9165179e008485180ad16762f4458f80690afa006c5b886950d5a041c5e880ad163e15f48518b3b0042036c04c9165179e01a45b886910e2a006c091801515fe44fc5e482bf0906121488d84dd0c362f1c1f884a1072a2e442948a670046001200ac0db013245945e7802907c62c7c0348015076a009c15f8021023602bc04490a30d221a5459d87150d5a048c3418023020f2c2c0a6815d0e49008e5e883b501b602648b28bcf090a446c5e384a10046041a014c0290a222f4406d809922ca2f3c242911b178e0fc4010847f090629fc538841306dd00a60108bd10afa120c06d809922ca2f3c242802922362f1c1f88a7080532f4423f84831616) (ReplayFast.packedGroup 6 0x914018865f040e1f3a15dc02f009507c600181f103de1eca0c9c089209105be0b78a0f02ce05840c98d5484f312f42578552834b05bc4ef86010275063e13c818482df05bc0c781a51895081654e8a97040a297a146d04d05c50a26329828c848b09140fa81ef1486292c4578a4905fe2822103ce5900960a940178207050909161448244852b2b5454f8a99004a2b4a088c3ed086203cc0884289831a0a24447897712f225c45cc8546851307c4480887f11fa0a54481424591e207c448a411d823a063412242498b3a0142122c785175601442b99019203504760ea8003031a1674028811d031a16740288245007a01540d381ed0286406c25885b103122d7401c81630e823f5405590570491094605586248493183c0b58350848b063404c855684870f5c081423b82060f6c7c142278aba17dc15542258e7608f417c81dd947208ec0ee8dec832b065410a81a5044a323c1798c9a844b0be41bb4215842a36dc1798dc0842b0be41758dce840b00945674111918a238455c8ab502222aca0f0d02d0f09076e0159060835b1d2c69941ab983230841938c1c80ff022c03f4005800a0b8a0d4c5f90bea0aaa0d3c1d5000605fc13b8104834729945308a5d14ad06564ed81a5032337a46de82ed1b9905be6ba8193186904ee09d8c33032635ca0b2c021050a019c2fe415784ee04de01c9176824f09dc00e403da30a00f2085c06f13390416160801c8147032400e403d824e018401e80a300aa2dcc0f640a38216055c01e81e1024e00c40c680a30b42189c27b819513a60622051c127007a042c0ab803103c20c140ef8165020a42b42938263014504160858157007a077c09381370062041406f818d032206ac6d882f102de36a20c8cdf505e237440b7c23f13020b0c2c3836282cb042c082816504a234b20b2c10b207e0acc56686550cf600b45698eb90b1a059209bc10b020a36b40d58de2821700f40c6810b210204da085c10b024d05960828deb035636ba0abc1050576089209bc055026d049e53c8126826f11240f64127820a05bc0d44105807a063409b8055024e42040f680e581ca0412093c1a70346055c0d28c8b024e3c9c0308f3d005a0ba47974127807a069c0d1818f02ae39740d28c8b1e4e13640f0805500620c14032802b1a323cfc0c883c502ca049c7804137834e068c0ab81a5191600f40ea818d1e8e059c0ed86e51c3201540f680510bfe06b4359873f026e081479341ad835a2a1c79741db8346055c0d38f47031e39740d28c8b006200f40c681df03c2076c03080df1e7a0bc4797850105ca260416185871fcd081617b86aa83b7069c0d1818f02ae397401e81a5191607840ef8f47099e059c018830500ca00ac68c8f3f1e4e06461e286e3024e089c7804157831a055c29c91050322018401e816f210205bc01e856b0b4a055c0c886cf031a077c122803101be004c0648352832300f40b7908102ae14e40c6910502de055c29c81a5034600f40c68c89040a278c63f84cf02ce15e42ac8c7d09c2007c17681db21ea31b43a286b10e4a06441218c64840b068c0d28c83007a055c016904100de320418e8c7c83b7007c0b385790ab21384646860305121e1c1a5410b82ae00f40f0803101be063418282c10215065602a901b060a03240b44191895613846468c650466179c60b4157807a07fc01e818d146e09243c2403d94f200f4157818d02ae136c1024157807a055c157818d035206540c881ab03b635da0cac157035200f4157818d1b6606546b781db8c9a1bac25884a90a7e00a428f403d82ae076c0d4818d042a06440d58d771bea00f432686eb1bb612c4369806113fa34b46f182e307de374210ac15703b606a40c68db11b6615fc0ca8d6f007a193437584b10da601844fe8dad05c636a410a82f115590aee0c881ab1aed076e0c681da848b129c25888f2842b36ac1a48da8830702ac00e4157855e06340d1818f034e06940ab818302ae0abc0c684db14f2081615989ab0c3a147a0c1ce5d1916193437584b1095214fc014852482af055c03081a5034e068c157818d042a322c7c08539001200d401c818514f20acc00e85530ca612ac1408245041d055e0ab81a5034e068c0c6821519163e0401a806282af069c0d1818d005a29e402e82b30cae0d940c1803d169a055c79a8f3d1e5e1c8c1a48fcf129d060e0d3818f0346397423e8e5b1caa43b42c181671cae0d244a741578dd600c42588157030505be0c6855682af037c0098157019208140b7407180e2004a158c2bb056108ae113822b1b1d0b6e16080ae85a7033c21a42cf9d7208ba166d0a716b6149a164c6550cc2168a15fc1cf04ee074a15dc2330d2d0ae60f78a0306e2281a013c027016508267438da102b238520fec90912160dc4489419983f207f20b9c209008205cc6c281991c810a4e1b88a3284d726544cd8371132d09a66c38cf9043e39fa128ca790b76149a013c0270832104453f424b8cfe01a200cc2d9003108ee51c8233043e3bda118c063165a01fc16a422f8c2627244e0840f138908867178de702b23b02066c0cd043b0324009421b904a0bbc42e4219931a3e3a100c0c704d507ee62a8e9906463a5a0f5c58b112e3acc18e8ea083af0e047f741c785ae0074029805d05a603ea0b4c09f0039058e02a801c829b14d41b58cd8827f)))) (q (q (ReplayFast.packedGroup 6 0x3201dc0c3021240ac00380c30b3a0424070911b06ae00a4025822f00a2028408e910b05aa004c057907b07be0074017803b036904262ce80c313a60d5c2bd902b210200a405680e1223619fc53c825f02d604240c381dd201e08341098e5f02e6442c1258164830f266c135897d132a02cc068899282e709d410641098052012c117805105aa0422070c35700ae1b645a3838115064344384865505cd030e2ce802901c219842b3856916b617440618777045d03861fc859d005219fc53c88d70e0e1b4c14d805f08be0a9c1468109045d00ce07080331d4e0ba474d4007800e0822025c04b02e6271420b89f282e7104c20a89c882bf00ac1d8404b937e277420c89d8805300a48c1804a82b73d9c82a8c988147028c009404b809629e207fc0df05ae03fa0a3c3af01e505060099113019504ee067831881ef03743d440e58d8208c2025c04f0095029619c831f0662324204cc3ed07d203bc216846e811302242ee406b843202640358f4f05e23de204cc98905de09ba028c0a50281012e0c6804b00ba396404c404b805200f40c6804b0aca15ac2c886c100c60c2c01b805080970634014804b0d822cb401e806302c62a0c029830b22260142025c029009600f40c683810706166402f828d01ee129c25584af09c2202408482cb2036420409d80e511c2183c08680ad01560fb400e82d90d25042688587410056439c00940f7831a00a402f8383007a156415391150a6e0b7400e82d905ae11bc3aa404b8b3a012a043cd851d323adc67b8e85010e2412070cea51d320bac75b40879b0a380c0ad8e8480a3057c0b9404b834a00a2019c2f505de3a52014c02900661682011c02300560fa2019c0330b720382019c087031a40ac01e8d8d168e014402580330a760382025c0870052012c313818d00a240ac01e80e10c9a360c1908198810f0144043803301c215a429d40e1809600a4084408781c2021c07b8b47009619dc0288029007a3a842d1831d09e23aca07bc087005200f475e40e18db2446a043c19b009619dc0c68051205600a42d186270c9a00f40c68199033e0cdc1908e451c7e03dc2c3406781560aea025c051031a00f40148357020a012c01981ea80b30b040098023015d0146014818d0d8240ac0d0819500a219dc31382610b4501460c68029205606843608b2d02c6274c56b806280530184033805900a200a42f88677031a06847f184e50c3d019e02c80510cee06348c280670062424c16f859e80cf065402c8051005219dc0c690930b3e159472f906480b3014428e805900c206347f181a080b300a402886770b26021c28e851b025e14fc155806720c900a6030802900b2014433b818d028e2f6c2cf4059831a40ac014c1a1025e014433b818d01c2065480d90810052167c12882608053014433b812f01c206340ca80590b2600a45ad4185927a24ec203894080b3275402c818e8277063c010813b030a035c25c80a10bf9052e0a583e880a306340a18050819300e40c48187019215ac182405180be01840ca81a100a209dc04cc01d0cfe02ac15a405180c206840ca805f031a01440c6809908a61b4a028c9d300a206140f486d70039065e01e81a9032e06bc0ce8d6c832f00f40cb41b19d860bdc74d41a9807a40f20cac03d036235fc62981b31d2505be00591130ea9053e468814e82bf07ec19a831d18ad039601e815e81b70bec74f40c18166030452c40bd954228b4564870d155d02ee0d4908280ff019c03f4051807234ea01ec0bd031a014401e848f214e19ec30b8194807b00f402a816f017a063481586b7017601440f880e503da13dc80d80db00c500f60b780bd031a40ac35b80bb00a200f40c790a701ca00a205dc0510a4e02f2028c16f017a014402a80bb017a014484084f703fe131c0fa862701b6406a0fac0bd00a2420427b81ff00aa00f40c686bb13a6058c0d381ef80720622028c59d017a0694028414187420ffa028c59d02de02f401e818d00a2274c2bd81410b3640ac02f86b7031e061413b802100d21d040b485fc828305bc05e818d00c640ac0a0416f817a16740b7852683b30aac0ec82d482df07bc05e818d0b3a05ba0f7c18d0b3a01440308750834b06340b74195820e25fa0b7c4db13a615620b5c4dd0112177a0a0cad70d6d04ee13b87410bf9047627a89d6817b02f40309031017a0184016805d031a04740b589250b3a01441b290db03e246140b780ab005e007400980c921a607e40a0813f02760bec177842882df02f40b5892503e20414030802d00ba06342ce805106ca0ad4329820681470b04051410580ba0b5c022810482d702f40309031017a0184016805d031a04740b7859d00a20d945a6864b21b605ac536416f817a01840c6859d00a21c1a0b5c13f03ea07bc1498a428277047415c81fc817b047401e818d017a461435b8b5d0276436c7ea82fb113e017c0b580ab024f049c06b416ba30a02f47ea811d0276167486d8b5d005a0d4415a905702d61954493413b817a063412486d2817b04740ca90db031a04740ca859d00a2192c016803d0eee19fc5ad82cb01560544185816f0276183c4a280bd209206920cac18d0c9600b40ca430b9f02055c029801c85ff0c74659418f8a7e063a173c033061a0adc015840085871394311424589c228c42a94207831a050c08e803d0096) (q (ReplayFast.packedGroup 6 0x36c0d8419fa06e0b0c0a2419d94621da20cdcc93065a3d5a0ccc22b19aa08a467f419385c20b942b889fc831716d43b440db8316036c74c418b85ea050617c8eba814f029c09886ae80a318640a0401f80a20de200bc01f002d020e0c58082831f063c6228c60831f0c9c1978c5481f3251c494894101f2221a0c5c4b10952148a09fcf791a8a0f6c7e5401b86d204fa00bc017003630620c4c2d500c5061e22c896e82bb381c764815d1b1105ce255855282df3f147bb82ed1f2905ae01e8983057a237a019c9a50065059613387c51d121804745415b82a201540aa4157897209ca0a3c3b5028d052e67e8d8b043e3a020a0c615020e0c3a09acead03ce3a6a087c0df021d048e01e889c814b0da40524111807a0a42085c03d03ed04260df815681e333d46c0821f1cf500d601a803900d9038674d8cf91b0e048c76340c987d20fb423283b2818702947ce8cbd06523d9a052c0a5019103061e082431ee9026604c8c610a0a316204cc0991d320d0475e409986760cd475040018596000203fc47308de10b41f4406982760072027c39915c100ee06f82d4800300045ad403392563a1a006c00d116900864908975122625cc0128930801b0084466400b9502345c6d7821f1db900161028ad08003002c002800114f100163bb8357040619dc019400180d2002c81b8287015a1ddc002800d02b601fc020804700c20174163802b00020b2433c8183018211bc044807921a22d1c813804f03c60444079803b03ba29d203fc069001640dc8569081015600340e7807f00be013c14e801d13a6026a03fca8300d2002c00690370216073a034c00b0eee165403480f106ad01a60ad800d0a9a0724005859700c600dc0298a8322362cb42ca858f0a9e40dc05680ab0eee00140db813500fe0c0c17e8069053a03840b99045046204241d1814106c200ee10d80268017002c53c800d03922492005c005001600ec53c400b801a2a0c3bb812d001604ac41687b10e16270c8898a55101100ee0ad803b0b421b4c2b287770156017c00e82d900b704ec537403b82b600345418777000a15342a79115038a07fc055815100762a1c32e8591058a01ac03181b7018625040a780370e221d540648c4c8077056c2ce800d038a153c2a68a830eee001405580ad0cfe0a743838193022e017c00e82d9013211bc0a58141007603cc170805b14e9056e508800c82832b444648a5f0c722ad2070c5e1068a4122060c2b7080100ee01d904e800b001453c40219186233c01288be800b00142ce835713a6121c00680ab015a42b40709081206e0084030805d0092407416381bd039200ac16c82c9209e11bc46883e701821f4437482210e263bd2010c0050b3a038488d90ad210202b4055857b13a6003414e820d0042165c02f81cf003a026e01c818a8043003484083570af6274c0db82310012062c0e784db22260bf409a824b208a0e8c21580c106c100667c1823b20fe040a002c59d090e003405580ad000a018402f801901be1c2c2cc8591004200740c9809880430064095812d0b3a121c010844f08be026c2098419109d026e4558834804300141c08019138602ac056814107fe003c26083b100be0074216800d00c21c2c005911301be000c096812f0042202404d84130e2500860059113025604b43d3816f149e254a00cc00500be01841c080ad01561674243800d0032430416c801d05ae11bc468802107da022485187710ba2073c840900881130f9c01585a8804302ac01084010ba200ac25983b0804303047e38f770682331a00cc00500be01841c080ab090e00342a685990b22022400c82a905fa17dc54a840106260e84009817d208a008200cc0ad01560b6400e801905ae032e23783e68113001400685910b32153402f8061070202ac2ce8089019610040a5c2d9012d032e24380c105b20c4c0a540c1890e238400ac41300290226002800d0a9e16442cc854d00be01841c080ad01561674243865b044e0b6404480190626056c23480f306c2005620c8014813700342a780050b3216742c8808900c202b4243912d053a045c1b0805b018100162ce8487001a1e542d08005096e04b409580df03922a0c4e185d100d60a5c22f87a6800b00342d08005039229e2002c00d0b4215340db800901360c5c2a780ad01561674596867f05120c1c00280cb074e01ac0ad83a5068a0fa20adc48711c2052e234836081e3186c019c617001a00cc2cb80610e1500ce05680ab01be12dc00680f10b46075c38585b90ba2017400e8099006503c605680df001e12dc006858f03922a0c88d85d1004200cc0a583ec80671304007812b025a418411b80f3006603c41b682410f5105062608131001e04ac0f29061046e03cc02d87f6823b01ac3d3407f965a01fa084c47308560fa204bc02b012d03260ad905505fd030e3af8140801b00345ad409b8b42015c36c8569150614dc4f78001202d00a602f801c801b003401488ef0052003453c88d9009e23b412f88db004a237414f887d04aa237c2a585d280a30204158404b83b204c4142403b8cb6089a006cb5b001a02ac165901b02a212c40ff80c902c50036014859d018640ac2bd8357001a19842b3809b0ad216e42c982c509ba2d6c01480ad0ba21ddc01983d3045e3a6c6c38cf91d8e08cc361400d8b3a030c4e9803b220a) (ReplayFast.packedGroup 6 0x73c01b9031151e37243b1806f0052007c01c83e902720764518901b02ea075405b801714aa03f200bc191002e295408540378016000400a81cf0e160a74156826504be02ac056803702c6007401486f303fe194402982d501ca022c0ba83a1074611bc518822a806f002c0008015039e1c2c05681150072033c009802b0195007e0e782bf085a01ec069400b806e40fc01b801f00023fc4132825f076a0acc12281d91462194c32b819520361b740058b2d00c628341718ad700d60a0c0b58213020d002e01b82b30cae097c00f826503b2406c36e8001048a065432a80df1fe202ac056836900520344066807901ae029422f800b0205029611782cf209e00b41ee80d8806f007c0008ff104ca02ac1da80a502c200da052c12f0982075c06e90490bd100de156801f0002099412f80ab015a05345968063031240e4506834503b228c41718577006e029c052414d8156057200fc01f207e02b400f80ab07d2037c0a6401f84be02b41f4900f00023fc405583b5003e055c0b0d03102bb00a40acc0cd0549055e05580ad07d20536064846f07d9034644a887d1136228445280d11131052e0a581f503ee0cbc7af414b9fca07dc6674147870a0c440c74089886e022203cc11500f1050609681d7021a06643d1411183ae0a5c088812282730b8417185f7209d047e08f82208263075c0d0812381ba1e7208dc97d1326266c068899480430a1c14e80210916086a08bc8ed0a42237a081c1a90246236207ec939128607e4443401f825a075c00f810281cf039c07dc1512036056c0b184b103dd039e0ae80e71bde056471a40e782ce05846b2401f803e089401e80fb11bd038608d801e81930e8c3af8012818737c46a6821f1df5030625580c88177030c88040b9936e362a012c8dd11de236c01288ec814f0a94239846f071217f48084083804208a449780b9030e09f203fc1530176054201ac03505a101a603482051522111c5424071826201c2025c115009501a61038a7480a301d4105402786c6268c10c40158106014489b825f04ca02ac05680a70a86009c035880906d201840148015050e06fc14e82a308ea056c11281a9009e089c48a888112321e8c3b180cf121604e4488404f8322117c0d98a16802b01ac02f806101be40fc15981cb021e033c32a80391d72004c011802b00ea11b4079814d002a29ec1c5816e804f44dc12f8265015602b4053818d004e0a1c0e481bf055a0a74151815b083601a402780c108ea083408b86f30da101a68188763151e00a410481f101ce442c03f404f8a8601a4506818b009d01a611a854306d20e14110806914a9009e89b818d01be40fc15986550ca6195c75c802702b603f40a880e1038205340b980f3021e084c108411b83ba03ec307404f92920882013c04f1212009c22f404f828e013c101845f1275041e49b81a481fb05444dd81df00ea05e418240e7801a0da421d842d08e202f41da81a3003e1cec11e81dd036207f203fca3d02ae08d403f85fd019e1d8c083863b0c9203f2070c15103be00ac0bb40c187a60382053c0a70cc20d6c543823100ae413c031802b03920302070c14b01c1029e0538a3d046a046c17184a900ae27f409d8182814f014401680ad07a6050402f8061015628f40ab823505c60dfc1aa817d226e029c00f821d0e820b5c073421d921a29dc52c850b1365029e852820d0dba029a0a0ca3d05c9046e51e90d90235036e06d81408297007c02680b30c023a8c3618d8e809b3a7c67e8ed1009a3a02078c0f104d20be40a5417d82fa08743a04233956e142455c423189f20b920a0ceb702823a62115c3e507661e0c1f6422987c22242113c8811226246423c89068443251c4a289091282151c443421b910622444428881004a224a10bc2171566112c4624217888a116c4634051846a01420b6c16d0d6a085a0c5c27106f622ca028c157147a01440c5421991f20d7a10ac69b201e0fa2028c0512091084e52882130efa233a109c29905162a8a0fec60103fa3712108c1a91b621b0c79240eb81d600720fec1fd187108261058117041a01d41ae86d0840f29ec2208a72840b10f42288a8a8407005447041ff841a1b4408b41fd86523772027c3e9201e053200ac015009d01a629b835900d1051e0a3814c83ef0ca41a08fac8177129c25884b3228a02ea0faccb5064e326a0cdc1f5033602cc12d8992830b07dc0c241fb8a1627da0fcc947027224fa0fbc1f712c210244ac41f7881a104c4aa41f591da236c12c88d883e7251448d82591211066e12e82571359039e1f483ed07f6039a0bdc075042105ce13f828102fe0872061c4b902e5029605280c303e6066a0a6c17b029907ce19f896681df03bc00e41f18a6e10ba0f6c9490e460c8450a41d7807a075a076c0ed003907a60cc816582ca02ca0f3c07514150766253909483af000c3ce81f30fa5040e06e87a28183037c16340198032040c1ec80c0832308540c841b5940a07cc53b40fb8e76059c0b08cd2818f031c07d41b385d6056471240fb88ca03ea085c6a9021506b646f89c90a12271a0d5c1ab035a0cbc1a08d1e836300f40b38a3a835f33f476882231d0101e63a1807580f201d400e4199833235f467882331d1506a605981a91212142453041a98a1a26820c7c46f0b5102de0c780b6834b35fc51d8e8c81b7))) (q (q (ReplayFast.packedGroup 6 0x2c00d809f0039006e02f800b00ee004c00d81430016167400085e1005f188c00b803d006a18ac0cd8f18802f066400b401b80be004c005801b0057028400ec077015d006e009805f00360abc0058077003a009e2ce85e0803b02bc04f809d001600043119057056a0a7432b820b02ee054408680e1051e24340d4813e8037017c095801101423ae488585f3004d004602f80130016051425581db055e428c02f800b00ee03cc009812b00b20024057809f028a12ac107819f000206e420d9057056a0a7400884730ca60b4a009c0011fe202ac01480ad00be01840098369001600ac12f8265028600bc06f903f0566033432b81e300a203ec00e82250dba006a017c14304ca097c05580ad00020ab423a802f007a20240789043020206a409380b8805f050c0058001006a00bc0788cfd1d3e3b0c1e88998805f000401a8143001600b412481d705b2033404b80fb2216013c2b1871d11b100ae055800b0002097c13281430056037c81f82d9019a11b40a780e7023d00ae005800100561f0c0ac402b84be11d413280ad007a078c00fc04d07a600ba00ec195026e065a009c0011fe2000400a80610e16017c055801d019a0b64056800b003e073c0b88039002601d40158265008a03cc017873b14f629cc45b8a7714a602cc335844d0a8a010a00fc001002a0184385805f0156007406682d9015a002c0a290a3094e12a4255802702f603cc12f82652036012404d81d10022007c5474011805e11b400880468093106c36e8a2516e5011e76481af00d10046017802d2216080c0088d070369011600581e2808324244a180c30afe182a018c12d006100be0178916806304ac086879c805f247c119402780160b640af4025807a2ae455b8a590a120492008c90d12aa24b44ae8959111200444ab401b8166046c46c400b8016024c013800b0126006c0998001004a011403080af05b6027425b812d095e04ac0eb807e804b006c005809304da002c049801b026602bc04e8025214603047f140258016024c00d80af013e04cc063807d08ce00041c2802f02a2155c062859d059a04343078fd5004900be11f816c8037002c049801b004f0124011c2a3021d006e055800b0036008602e80ed01be041200dc0ab0016024c00080c700362cb403186f300a6155c09e401b8016024c087805f0156002c049826501de071c257849480170004005801b013e00bc02e80270a4e008409580230025009e04f826304a60162010c00b00ba006c04f802f04be0164096823903ce04341238012803700040108527003616ea010c01b055e002c030805d0036037c1da800104aa02b40558057008205c401880a300261b3c023818d037600ac16c807507ce1ad421d804b02921dc4013802103d6019469685811a6e08b4361406595322b045638aad153e42d436a80be804300843a68a9915822b1c54f90b5216202d2025c05703d6012c0f68943147634b2025ca170b02250a023c0fb15e90106005805d0036037c000804b058e00540e68023a146008a012c02511b100866798d7f1d1a04a473c401b80160004033801b0122018484d8021037a0b1c0ad84b7095e148c01fc05700f5008600d800b2136018402e8067059a01b40328155054a015c08687a70199006e033800b008204cc02e8061059a415c15a859d0cae00fc02381c3037a056c086801b003a0b0402b87a68037183c00080b100f2006c010403f80ce04cc00582b50cae415c16680af013a01ac01f40818002020201fc0af0226018402b805d0002426c152803f02a205ac040c087021a006a03fc06b0a461f3403dc10d0f4d01e61728193096212dc09d406b80c20b940c984b70619019e025800b00ba0104055801d01620184143800104ca0a748188ff100ae0034002845701c6048480f872b010a0a54530405781b600b4035404b80ce002a00bc52702c9002e00b800b055d005e0059057002d00fe0b481a70835005e0058001007e012c0e280170232014c02f8057015e0b4425b812d095e270c291806f821a047202dc24d049e13fc0a94017807e012c0df81c50a86005c143800b000205a4031815b06d20a7485382cd00da1d0410a819d021a0384113404b801600fc025801700020ad400e806d0e82018c3858657013a0b041c2814706ce00b405b404b8232014c057870b05a100fe005803f056a018c360865300a602bc16882a5025e12dc25e84af009500fe00b802900020ed42ce800b059a017c3a0811105820ad432b8653013a01b41c2818f028e0d9c21c808905ba00b41ee8a2503d1005e0059057002d00d601a8116802f044c08a801702560b640a291370952016a01bc1d7024500d60d6852103f5005e08982870016000400b8543021207841668b2d0b3a0ad41b480350cd2195414e8235015e045408982d9010201fc08687010106089a01ac00104f2056200bc11300160ed416680170e16073c01a80ae802f000415280cd04ee04c2005c00b207e005a005c0ad0016428c1f680ab002e118400f80292061007e0a284a70ec60b8c2548313095640dc8968a250876428c09580ad00022cb406686c506d2097c132841b07e600fc0d5814b0352180411180bd05f20bcc7714017801602b485183e907da04ac05580c908dd002e000800b002a074c000800b002a063405580ad050e097c1328ff10992) (ReplayFast.packedGroup 4 0x2c03b80af013e015420d8063030205fc2d8400f83aa000c1639038800f004c0078001000e05ac0a18005001602a4184805b02a204342ce81f320ae0a3c743400f8002001c0b58143000a00440578119013a028404f8151001e0234312806300d60202007c00102d6050c00d8016800f004c003800f002200140058077015e027431182a1036d001e002800b001e01dc057809f02a202840089057055e273c470806303860a7400380f88037002c2f0400f8b3a001408c80af00a601c402d815100160254007811520ae0abc15a85e1139e0a7432a807311c203e40198ec6800b0014009c01100ad0016055801302c6075400180cd00aa001400d863504be03ea00dc01300aa0044031401384ca00040028143015a002c2f0800d801a05ac1e9400d937e009449d400584ca002c008801300ae01740c1800501be033c10b80cd206201144e7821308e63d12002c265002606f40e1801100ae01740c18001002a02b4005825f2062011414e841b02a211d44e7800d08e6001400f845712be0102009c011000200540058265008a015c4e783148023004400982cc8023017c009800b0056006c016806100020b841728355002226ac05b40118026006c00582e106aa0dfc180802d00c2004408681850269006e009801b04f63ae200dc05f0026)) (q (ReplayFast.packedGroup 3 0xc004800100c20414096812b007d000600480030002002c054808f000e03fc0e380e9096e04b409586f305c601ba005c001001209b2000c0030016017c000806d01aa03a407f40018006017c004800b000200340a1800f05ae05a43a08027005d003e09784c10062050488081a0801b000c5148009800602ac01080ad0012018c02a800b0002015c007814302d6003405d8098801b0994006400f800602b40114009815602b4001800b0002018402f8029021e03bc16b820103ca006407b8009007a00da004c0150e15001e07a803b01d5000e00180058002167429340038022001c02a800503aa000c02c8009001e) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23999 : (runProg 6 (evenMask 217) (s23999,get4 s23999 0) p23999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h38 h68 h72 h76 h88 h90 h96 h98 h102 h108 h126
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u66 := (R u76 (R u72 (R u68 Z178 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s23999 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4410 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1259,(R (R Z5421 u90 90) u100 100),Z1259,Z1259⟩,⟨(R Z2238 u108 108),(R Z6656 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3085,(R Z7309 u88 88),Z3085,Z3085⟩⟩,⟨⟨Z459,(R (R Z5059 u84 84) u90 90),Z459,Z459⟩,⟨(R Z1496 u95 95),(R Z5574 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6984,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7498 u88 88),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z5220 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u113 Z2636 113),Z7096,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3661,Z7641,Z3661,Z3661⟩⟩,⟨⟨Z1065,Z5315,Z1065,Z1065⟩,⟨(R u72 Z2066 72),(R Z6372 u88 88),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2875,(R (R Z7205 u88 88) u98 98),Z2875,Z2875⟩,⟨Z3882,(R Z7764 u98 98),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4562 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1297,(R Z5453 u126 126),Z1297,Z1297⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,⟨(R Z3120 u108 108),(R Z7359 u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5084,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1534,(R Z5670 u100 100),Z1534,Z1534⟩,⟨(R u49 Z2515 49),Z7001,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R (R Z7529 u88 88) u98 98),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),(R Z5243 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1927 38),Z6136,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2695 u84 84),(R Z7131 u98 98),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3729,(R Z7691 u98 98),Z3729,Z3729⟩⟩,⟨⟨Z1086,(R (R Z5339 u90 90) u126 126),Z1086,Z1086⟩,⟨Z2113,Z6448,Z2113,Z2113⟩,⟨(R Z2908 u88 88),(R Z7233 u108 108),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨(R Z4194 u84 84),Z7806,(R Z4194 u84 84),(R Z4194 u84 84)⟩⟩⟩,⟨⟨⟨Z247,Z4636,Z247,Z247⟩,⟨Z1366,Z5501,Z1366,Z1366⟩,⟨Z2351,Z6935,Z2351,Z2351⟩,⟨Z3195,(R Z7404 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),Z5124,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5776 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2538 113),Z7021,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3528,(R (R Z7557 u88 88) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z889,(R (R Z5273 u84 84) u100 100),Z889,Z889⟩,⟨(R u38 Z1943 38),Z6208,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2745 113),Z7161,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3794,(R Z7725 u108 108),Z3794,Z3794⟩⟩,⟨⟨Z1112,(R Z5376 u100 100),Z1112,Z1112⟩,⟨Z2143,Z6520,Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R Z7254 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z4266,(R Z7836 u108 108),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z4688,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u96 Z1427 96),(R (R Z5548 u90 90) u100 100),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2375,(R Z6957 u88 88),Z2375,Z2375⟩,⟨(R u127 Z3257 127),(R (R Z7448 u98 98) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R Z5200 u84 84),Z694,Z694⟩,⟨(R (R Z1813 u67 67) u100 100),Z5848,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨(R u113 Z2572 113),Z7047,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3591,Z7587,Z3591,Z3591⟩⟩,⟨⟨Z977,(R Z5299 u84 84),Z977,Z977⟩,⟨Z2025,Z6288,Z2025,Z2025⟩,⟨(R u63 Z2815 63),Z7181,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3858,(R Z7746 u98 98),Z3858,Z3858⟩⟩,⟨⟨Z1168,Z5403,Z1168,Z1168⟩,⟨Z2172,(R Z6584 u108 108),Z2172,Z2172⟩,⟨(R (R Z3014 u90 90) u126 126),Z7275,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩,(R Z4330 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4416 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1280,(R Z5428 u90 90),Z1280,Z1280⟩,⟨Z2244,(R Z6676 u108 108),Z2244,Z2244⟩,⟨Z3091,(R Z7317 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R Z483 u12 12),(R Z5066 u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1505,(R Z5579 u90 90),Z1505,Z1505⟩,⟨Z2475,Z6989,Z2475,Z2475⟩,⟨Z3320,(R Z7509 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5225 u84 84) u90 90) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1885,Z6088,Z1885,Z1885⟩,⟨Z2665,Z7101,Z2665,Z2665⟩,⟨Z3677,(R (R Z7647 u98 98) u108 108),Z3677,Z3677⟩⟩,⟨⟨Z1074,Z5322,Z1074,Z1074⟩,⟨Z2086,(R Z6396 u88 88),Z2086,Z2086⟩,⟨Z2882,(R Z7211 u88 88),Z2882,Z2882⟩,⟨Z4130,(R Z7771 u108 108),Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4568 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1303,(R Z5469 u100 100),Z1303,Z1303⟩,⟨Z2319,Z6905,Z2319,Z2319⟩,⟨Z3124,(R Z7378 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z5088 u90 90),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5762 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z7007,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R Z7536 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5248 u84 84) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1931 38),(R Z6152 u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z7136 u98 98),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3758,(R Z7696 u98 98),Z3758,Z3758⟩⟩,⟨⟨Z1090,Z5348,Z1090,Z1090⟩,⟨Z2128,Z6464,Z2128,Z2128⟩,⟨Z2912,Z7239,Z2912,Z2912⟩,⟨(R Z4226 u84 84),(R Z7810 u108 108),(R Z4226 u84 84),(R Z4226 u84 84)⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4658,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1376,Z5506,Z1376,Z1376⟩,⟨(R u38 Z2356 38),(R Z6941 u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3203,(R Z7409 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z656 79),(R Z5153 u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1736,(R Z5781 u100 100),Z1736,Z1736⟩,⟨(R u49 Z2542 49),(R Z7028 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,(R Z7561 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z917,(R Z5285 u84 84),Z917,Z917⟩,⟨Z1978,Z6228,Z1978,Z1978⟩,⟨(R u38 Z2769 38),(R Z7166 u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3826,(R Z7733 u98 98),Z3826,Z3826⟩⟩,⟨⟨Z1122,(R Z5380 u100 100),Z1122,Z1122⟩,⟨Z2147,(R Z6540 u98 98),Z2147,Z2147⟩,⟨Z2965,Z7258,Z2965,Z2965⟩,⟨Z4296,(R Z7846 u108 108),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4708 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,(R Z5561 u90 90),Z1452,Z1452⟩,⟨(R (R Z2395 u102 102) u126 126),Z6965,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3264,Z7471,Z3264,Z3264⟩⟩,⟨⟨Z703,(R Z5204 u84 84),Z703,Z703⟩,⟨Z1819,(R Z5870 u126 126),Z1819,Z1819⟩,⟨(R u49 Z2595 49),(R Z7054 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3613,(R Z7596 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z985,(R Z5303 u84 84),Z985,Z985⟩,⟨Z2030,(R Z6312 u98 98),Z2030,Z2030⟩,⟨(R u127 Z2840 127),Z7186,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3863,(R Z7751 u98 98),Z3863,Z3863⟩⟩,⟨⟨(R (R Z1177 u88 88) u95 95),(R Z5407 u126 126),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6604,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u63 Z3024 63),(R Z7284 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1286 u90 90),Z5435,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2250,Z6704,Z2250,Z2250⟩,⟨Z3096,Z7329,Z3096,Z3096⟩⟩,⟨⟨(R u76 Z489 76),(R Z5071 u84 84),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1509,(R (R Z5583 u90 90) u126 126),Z1509,Z1509⟩,⟨Z2479,(R Z6993 u98 98),Z2479,Z2479⟩,⟨Z3412,(R Z7519 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5230 u84 84) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,Z6104,Z1912,Z1912⟩,⟨Z2669,Z7109,Z2669,Z2669⟩,⟨Z3684,Z7661,Z3684,Z3684⟩⟩,⟨⟨Z1078,(R Z5326 u126 126),Z1078,Z1078⟩,⟨Z2093,(R Z6412 u98 98),Z2093,Z2093⟩,⟨Z2888,Z7216,Z2888,Z2888⟩,⟨Z4168,Z7779,Z4168,Z4168⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4578 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z5484,Z1307,Z1307⟩,⟨Z2342,Z6911,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z7389 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z618,Z5100,Z618,Z618⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),(R Z5768 u100 100),(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨(R u113 Z2530 113),(R Z7011 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,(R Z7543 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1935 38),Z6172,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2719 49),(R Z7147 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3762,Z7706,Z3762,Z3762⟩⟩,⟨⟨Z1094,(R Z5353 u100 100),Z1094,Z1094⟩,⟨Z2134,Z6480,Z2134,Z2134⟩,⟨(R u49 Z2926 49),Z7245,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨(R Z4238 u84 84),(R Z7823 u108 108),(R Z4238 u84 84),(R Z4238 u84 84)⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4668,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1392 u95 95),(R (R Z5522 u90 90) u100 100),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2360,(R Z6947 u88 88),Z2360,Z2360⟩,⟨(R u63 Z3247 63),Z7422,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5186 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1772,(R (R Z5785 u100 100) u126 126),Z1772,Z1772⟩,⟨(R u49 Z2547 49),Z7036,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3570,(R Z7565 u88 88),Z3570,Z3570⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5290 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2001,Z6252,Z2001,Z2001⟩,⟨(R (R Z2800 u102 102) u126 126),Z7170,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3830,(R Z7738 u98 98),Z3830,Z3830⟩⟩,⟨⟨(R Z1126 u88 88),Z5394,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2151,(R (R Z6552 u98 98) u108 108),Z2151,Z2151⟩,⟨Z2984,Z7263,Z2984,Z2984⟩,Z4300⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4716,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1478,(R Z5566 u90 90),Z1478,Z1478⟩,⟨(R (R Z2399 u102 102) u126 126),Z6973,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3269 63),(R Z7480 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z714,(R (R Z5208 u84 84) u90 90),Z714,Z714⟩,⟨Z1824,Z6036,Z1824,Z1824⟩,⟨(R u113 Z2621 113),(R Z7083 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3637,Z7617,Z3637,Z3637⟩⟩,⟨⟨Z1023,(R Z5307 u84 84),Z1023,Z1023⟩,⟨Z2035,Z6336,Z2035,Z2035⟩,⟨(R u127 Z2849 127),Z7195,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3874,(R Z7755 u98 98),Z3874,Z3874⟩⟩,⟨⟨Z1186,Z5412,Z1186,Z1186⟩,⟨Z2191,Z6620,Z2191,Z2191⟩,⟨(R u127 Z3051 127),Z7288,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4376 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4492,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1293,(R Z5444 u100 100),Z1293,Z1293⟩,⟨Z2259,(R Z6891 u98 98),Z2259,Z2259⟩,⟨Z3110,Z7351,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z524 15),Z5075,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1519,(R Z5614 u100 100),Z1519,Z1519⟩,⟨(R u49 Z2509 49),(R Z6997 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R (R Z7524 u88 88) u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5234 u84 84) u90 90) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),Z6120,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2673,Z7126,Z2673,Z2673⟩,⟨Z3706,(R Z7679 u108 108),Z3706,Z3706⟩⟩,⟨⟨Z1082,(R Z5333 u90 90),Z1082,Z1082⟩,⟨Z2108,Z6428,Z2108,Z2108⟩,⟨Z2899,Z7221,Z2899,Z2899⟩,⟨Z4184,Z7794,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4588 u100 100) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,Z5492,Z1341,Z1341⟩,⟨Z2347,Z6916,Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z7395,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5110 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5772 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z7015,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3510,(R Z7548 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z877,(R (R Z5269 u84 84) u100 100),Z877,Z877⟩,⟨(R u38 Z1939 38),Z6192,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2733 113),Z7156,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3771,(R Z7713 u108 108),Z3771,Z3771⟩⟩,⟨⟨Z1107,Z5361,Z1107,Z1107⟩,⟨Z2139,Z6500,Z2139,Z2139⟩,⟨(R u113 Z2943 113),(R Z7250 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R Z4258 u90 90),Z7831,(R Z4258 u90 90),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4680,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1398,(R (R Z5544 u90 90) u100 100),Z1398,Z1398⟩,⟨Z2364,(R Z6952 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3251 127),Z7437,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z688,(R (R Z5194 u84 84) u90 90),Z688,Z688⟩,⟨Z1784,Z5832,Z1784,Z1784⟩,⟨(R u49 Z2551 49),Z7042,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3577,Z7572,Z3577,Z3577⟩⟩,⟨⟨Z971,(R Z5294 u84 84),Z971,Z971⟩,⟨Z2007,Z6272,Z2007,Z2007⟩,⟨(R (R Z2804 u102 102) u126 126),Z7175,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩,⟨Z3842,(R Z7742 u98 98),Z3842,Z3842⟩⟩,⟨⟨Z1153,Z5399,Z1153,Z1153⟩,⟨Z2155,(R Z6568 u98 98),Z2155,Z2155⟩,⟨Z2994,Z7269,Z2994,Z2994⟩,(R Z4310 u126 126)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z4726 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,(R Z5570 u90 90),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6980,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R Z7490 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z718 u80 80),(R Z5214 u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1832,Z6052,Z1832,Z1832⟩,⟨(R u113 Z2632 113),(R (R Z7090 u88 88) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3647,Z7627,Z3647,Z3647⟩⟩,⟨⟨Z1052,(R (R Z5311 u84 84) u126 126),Z1052,Z1052⟩,⟨(R u38 Z2042 38),(R Z6356 u88 88),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2859,Z7201,Z2859,Z2859⟩,⟨Z3878,(R (R Z7760 u98 98) u108 108),Z3878,Z3878⟩⟩,⟨⟨(R (R Z1207 u8 8) u32 32),(R Z5416 u126 126),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨Z2214,(R Z6636 u108 108),Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R Z7293 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4396 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4413 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1260,(R Z5423 u90 90),Z1260,Z1260⟩,⟨(R Z2240 u108 108),Z6660,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3086,(R Z7313 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z478,(R Z5060 u84 84),Z478,Z478⟩,⟨(R Z1497 u95 95),(R Z5575 u90 90),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6985,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3317,(R Z7500 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5221 u84 84) u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1873 38),Z6072,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2647,(R Z7097 u98 98),Z2647,Z2647⟩,⟨Z3666,(R Z7643 u98 98),Z3666,Z3666⟩⟩,⟨⟨Z1070,(R Z5317 u100 100),Z1070,Z1070⟩,⟨(R u72 Z2076 72),(R Z6380 u88 88),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2878,(R Z7207 u88 88),Z2878,Z2878⟩,⟨Z3883,(R Z7765 u98 98),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4564 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1298,(R Z5465 u100 100),Z1298,Z1298⟩,⟨Z2300,Z6901,Z2300,Z2300⟩,⟨(R Z3121 u108 108),(R Z7361 u98 98),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z5085,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u96 Z1540 96),(R (R Z5671 u100 100) u126 126),(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨(R u49 Z2518 49),Z7003,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3460,(R (R Z7530 u88 88) u98 98),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1928 38),Z6140,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z7132 u98 98) u108 108),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3735,(R (R Z7692 u98 98) u108 108),Z3735,Z3735⟩⟩,⟨⟨Z1087,(R Z5342 u100 100),Z1087,Z1087⟩,⟨Z2116,Z6452,Z2116,Z2116⟩,⟨(R Z2909 u88 88),Z7235,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨(R (R Z4198 u84 84) u90 90),Z7807,(R (R Z4198 u84 84) u90 90),(R (R Z4198 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4650,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1369,Z5503,Z1369,Z1369⟩,⟨Z2352,Z6937,Z2352,Z2352⟩,⟨Z3199,(R (R Z7406 u88 88) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z646 79),(R Z5128 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5777 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2539 113),Z7025,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3536,(R (R Z7558 u88 88) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5274 u84 84) u100 100),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u38 Z1944 38),Z6212,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2753,Z7162,Z2753,Z2753⟩,⟨Z3799,(R Z7726 u108 108),Z3799,Z3799⟩⟩,⟨⟨Z1119,(R Z5377 u100 100),Z1119,Z1119⟩,⟨Z2144,Z6528,Z2144,Z2144⟩,⟨(R u113 Z2955 113),(R Z7255 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4274 u100 100),Z7839,(R Z4274 u100 100),(R Z4274 u100 100)⟩⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4692 u126 126),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u76 Z1430 76),(R (R Z5549 u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2378,Z6959,Z2378,Z2378⟩,⟨(R u127 Z3258 127),Z7454,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z695,(R Z5201 u84 84),Z695,Z695⟩,⟨(R (R Z1814 u67 67) u100 100),Z5850,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨(R u113 Z2574 113),(R Z7048 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3593,(R Z7588 u98 98),Z3593,Z3593⟩⟩,⟨⟨Z979,(R Z5300 u84 84),Z979,Z979⟩,⟨Z2027,Z6292,Z2027,Z2027⟩,⟨(R u63 Z2826 63),(R Z7183 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3859,(R Z7747 u98 98),Z3859,Z3859⟩⟩,⟨⟨Z1171,Z5404,Z1171,Z1171⟩,⟨Z2181,Z6588,Z2181,Z2181⟩,⟨(R Z3015 u90 90),Z7276,(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4418 u90 90) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1282 u90 90),(R Z5429 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2245,(R Z6684 u108 108),Z2245,Z2245⟩,⟨Z3092,(R Z7319 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z484,(R Z5067 u84 84),Z484,Z484⟩,⟨Z1506,(R (R Z5580 u90 90) u126 126),Z1506,Z1506⟩,⟨Z2476,Z6990,Z2476,Z2476⟩,⟨Z3324,(R Z7511 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5227 u84 84) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1886,Z6092,Z1886,Z1886⟩,⟨Z2666,(R Z7102 u108 108),Z2666,Z2666⟩,⟨Z3680,(R Z7650 u98 98),Z3680,Z3680⟩⟩,⟨⟨Z1075,Z5323,Z1075,Z1075⟩,⟨Z2087,(R Z6400 u88 88),Z2087,Z2087⟩,⟨Z2883,(R Z7212 u88 88),Z2883,Z2883⟩,⟨(R Z4136 u90 90),Z7774,(R Z4136 u90 90),(R Z4136 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4572 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,(R Z5470 u100 100),Z1304,Z1304⟩,⟨Z2327,Z6906,Z2327,Z2327⟩,⟨(R u63 Z3125 63),Z7380,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z5089,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5764 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z7008,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,(R Z7539 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5250 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1932 38),Z6156,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2700,Z7137,Z2700,Z2700⟩,⟨Z3759,Z7697,Z3759,Z3759⟩⟩,⟨⟨Z1091,Z5349,Z1091,Z1091⟩,⟨Z2130,Z6468,Z2130,Z2130⟩,⟨(R u49 Z2917 49),Z7240,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨(R Z4228 u84 84),Z7813,(R Z4228 u84 84),(R Z4228 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z4660,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1381,(R Z5507 u126 126),Z1381,Z1381⟩,⟨(R u38 Z2357 38),Z6943,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3234 63),Z7416,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5154 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R (R Z5782 u100 100) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z7029 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3563,(R Z7562 u88 88),Z3563,Z3563⟩⟩,⟨⟨Z922,(R Z5286 u84 84),Z922,Z922⟩,⟨Z1983,Z6232,Z1983,Z1983⟩,⟨(R u38 Z2773 38),Z7167,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3827,(R Z7734 u98 98),Z3827,Z3827⟩⟩,⟨⟨(R Z1123 u88 88),(R (R Z5381 u100 100) u126 126),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2148,(R Z6544 u98 98),Z2148,Z2148⟩,⟨Z2977,Z7259,Z2977,Z2977⟩,⟨Z4297,(R Z7847 u108 108),Z4297,Z4297⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4710,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1469,(R Z5562 u90 90),Z1469,Z1469⟩,⟨(R Z2396 u102 102),Z6969,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3265 63),Z7472,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z704,(R Z5205 u84 84),Z704,Z704⟩,⟨Z1820,(R Z5872 u126 126),Z1820,Z1820⟩,⟨(R u49 Z2597 49),(R Z7058 u98 98),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3620,Z7597,Z3620,Z3620⟩⟩,⟨⟨Z988,(R Z5304 u84 84),Z988,Z988⟩,⟨(R u38 Z2031 38),Z6316,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2841 127),Z7187,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3866,(R Z7752 u98 98),Z3866,Z3866⟩⟩,⟨⟨(R (R Z1179 u88 88) u95 95),Z5408,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2187 u98 98),Z6608,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u63 Z3025 63),(R Z7285 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4456,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1287,Z5439,Z1287,Z1287⟩,⟨Z2253,Z6712,Z2253,Z2253⟩,⟨Z3097,Z7331,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z5072 u84 84) u126 126),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1510,(R Z5584 u90 90),Z1510,Z1510⟩,⟨Z2494,(R Z6994 u98 98),Z2494,Z2494⟩,⟨Z3413,(R Z7520 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5231 u84 84) u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),Z6108,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2670,Z7112,Z2670,Z2670⟩,⟨Z3686,(R Z7662 u108 108),Z3686,Z3686⟩⟩,⟨⟨Z1079,(R Z5327 u90 90),Z1079,Z1079⟩,⟨Z2095,Z6416,Z2095,Z2095⟩,⟨Z2891,(R Z7217 u98 98),Z2891,Z2891⟩,⟨Z4172,Z7786,Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4580 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1308,Z5485,Z1308,Z1308⟩,⟨Z2343,(R Z6912 u108 108),Z2343,Z2343⟩,⟨(R u63 Z3136 63),(R Z7391 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z5101 u126 126),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R Z5769 u100 100),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2531 113),Z7012,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R Z7544 u88 88),Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z5255 u84 84),Z864,Z864⟩,⟨(R u38 Z1936 38),(R Z6180 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2727 113),Z7150,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3763,(R Z7707 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z1095,Z5356,Z1095,Z1095⟩,⟨Z2135,Z6488,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z7246,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4242 u84 84),(R Z7824 u108 108),(R Z4242 u84 84),(R Z4242 u84 84)⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),(R Z4672 u126 126),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R Z1393 u95 95),(R Z5525 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2361,(R Z6948 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3248 127),Z7433,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,Z5190,Z669,Z669⟩,⟨Z1773,(R Z5786 u100 100),Z1773,Z1773⟩,⟨(R u49 Z2548 49),Z7037,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3572,(R Z7568 u98 98),Z3572,Z3572⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5291 u84 84) u126 126),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2002,(R Z6256 u98 98),Z2002,Z2002⟩,⟨(R Z2801 u126 126),Z7171,(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3831,(R Z7739 u98 98),Z3831,Z3831⟩⟩,⟨⟨(R Z1128 u88 88),Z5395,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2152,(R Z6556 u98 98),Z2152,Z2152⟩,⟨Z2986,Z7264,Z2986,Z2986⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4720 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1479,(R Z5567 u90 90),Z1479,Z1479⟩,⟨(R (R Z2400 u102 102) u126 126),Z6974,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u63 Z3270 63),(R Z7481 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,(R Z5209 u84 84),Z715,Z715⟩,⟨Z1826,Z6040,Z1826,Z1826⟩,⟨(R u113 Z2622 113),(R Z7084 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3639,Z7622,Z3639,Z3639⟩⟩,⟨⟨Z1025,(R Z5308 u84 84),Z1025,Z1025⟩,⟨Z2036,Z6344,Z2036,Z2036⟩,⟨(R u127 Z2850 127),(R Z7197 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3875,(R Z7757 u98 98),Z3875,Z3875⟩⟩,⟨⟨Z1189,Z5413,Z1189,Z1189⟩,⟨Z2192,Z6624,Z2192,Z2192⟩,⟨(R u127 Z3056 127),Z7289,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4384 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4500,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1294,Z5450,Z1294,Z1294⟩,⟨(R Z2264 u12 12),Z6892,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3112,Z7352,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),(R Z5078 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1520,Z5647,Z1520,Z1520⟩,⟨(R u49 Z2510 49),(R Z6998 u98 98),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R (R (R Z7526 u88 88) u98 98) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5237 u84 84) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,Z6124,Z1923,Z1923⟩,⟨Z2678,Z7127,Z2678,Z2678⟩,⟨Z3719,(R Z7680 u108 108),Z3719,Z3719⟩⟩,⟨⟨Z1083,(R Z5336 u90 90),Z1083,Z1083⟩,⟨Z2109,(R Z6432 u108 108),Z2109,Z2109⟩,⟨Z2902,(R Z7222 u108 108),Z2902,Z2902⟩,⟨(R Z4188 u126 126),(R Z7798 u108 108),(R Z4188 u126 126),(R Z4188 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4622,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,Z5495,Z1343,Z1343⟩,⟨Z2348,Z6929,Z2348,Z2348⟩,⟨(R Z3175 u126 126),Z7396,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z630 15),(R Z5111 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5773 u100 100) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),(R Z7017 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3514,(R Z7549 u88 88),Z3514,Z3514⟩⟩,⟨⟨Z886,(R (R Z5270 u84 84) u100 100),Z886,Z886⟩,⟨(R u38 Z1940 38),(R Z6196 u98 98),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2738 113),Z7157,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3773,Z7715,Z3773,Z3773⟩⟩,⟨⟨Z1108,(R Z5362 u126 126),Z1108,Z1108⟩,⟨Z2140,Z6504,Z2140,Z2140⟩,⟨(R u113 Z2946 113),(R Z7251 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z4260 u90 90),Z7832,(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4684,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1403,(R (R Z5545 u90 90) u100 100),Z1403,Z1403⟩,⟨(R u38 Z2366 38),(R (R Z6954 u88 88) u108 108),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3253 127),Z7441,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R Z5195 u84 84),Z689,Z689⟩,⟨Z1789,Z5835,Z1789,Z1789⟩,⟨(R u113 Z2568 113),(R Z7043 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3578,Z7577,Z3578,Z3578⟩⟩,⟨⟨Z972,(R Z5295 u84 84),Z972,Z972⟩,⟨Z2009,(R Z6276 u108 108),Z2009,Z2009⟩,⟨(R (R Z2805 u102 102) u126 126),Z7176,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩,⟨Z3847,(R (R Z7743 u98 98) u108 108),Z3847,Z3847⟩⟩,⟨⟨Z1154,Z5400,Z1154,Z1154⟩,⟨Z2156,Z6572,Z2156,Z2156⟩,⟨Z3005,Z7270,Z3005,Z3005⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z4732 u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1490,(R (R Z5571 u90 90) u126 126),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6981,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7491 u88 88) u98 98),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R Z719 u80 80),(R Z5216 u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1835,Z6056,Z1835,Z1835⟩,⟨(R u113 Z2633 113),(R Z7091 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3649,Z7628,Z3649,Z3649⟩⟩,⟨⟨Z1053,(R (R Z5312 u84 84) u126 126),Z1053,Z1053⟩,⟨(R u38 Z2044 38),(R Z6360 u88 88),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2860,(R Z7202 u88 88),Z2860,Z2860⟩,⟨Z3879,(R (R Z7761 u98 98) u108 108),Z3879,Z3879⟩⟩,⟨⟨Z1235,(R Z5417 u126 126),Z1235,Z1235⟩,⟨Z2229,Z6640,Z2229,Z2229⟩,⟨(R u127 Z3063 127),Z7305,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4400 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4414 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1273,(R Z5424 u90 90),Z1273,Z1273⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,⟨Z3087,(R (R Z7315 u88 88) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z481 u12 12),(R Z5061 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1499 u95 95),(R Z5577 u90 90),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6986,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3318,(R Z7505 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5222 u84 84) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1874 38),Z6080,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2657,Z7098,Z2657,Z2657⟩,⟨Z3670,(R Z7644 u98 98),Z3670,Z3670⟩⟩,⟨⟨Z1071,Z5319,Z1071,Z1071⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z6384 u88 88) u108 108),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2880,(R Z7208 u88 88),Z2880,Z2880⟩,⟨Z3885,(R Z7766 u98 98),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4565 u100 100),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1299,(R Z5466 u100 100),Z1299,Z1299⟩,⟨Z2312,Z6902,Z2312,Z2312⟩,⟨(R Z3122 u108 108),Z7367,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z5086,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5702,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u49 Z2524 49),(R Z7004 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7532 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1929 38),Z6144,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z7133 u98 98),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3739,(R Z7694 u98 98),Z3739,Z3739⟩⟩,⟨⟨Z1088,Z5344,Z1088,Z1088⟩,⟨Z2119,(R Z6456 u98 98),Z2119,Z2119⟩,⟨(R Z2910 u88 88),Z7236,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨(R Z4202 u84 84),(R Z7808 u108 108),(R Z4202 u84 84),(R Z4202 u84 84)⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4652,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨(R u38 Z2353 38),Z6939,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3200,(R Z7407 u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),(R Z5150 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5779 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z7026,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3546,(R (R Z7559 u88 88) u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5275 u84 84) u100 100),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u38 Z1948 38),(R Z6216 u108 108),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u38 Z2767 38),(R Z7164 u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3800,Z7729,Z3800,Z3800⟩⟩,⟨⟨Z1120,(R Z5378 u100 100),Z1120,Z1120⟩,⟨Z2145,Z6532,Z2145,Z2145⟩,⟨(R u113 Z2956 113),(R Z7256 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R Z4276 u100 100),(R Z7843 u108 108),(R Z4276 u100 100),(R Z4276 u100 100)⟩⟩⟩,⟨⟨⟨Z406,Z4696,Z406,Z406⟩,⟨(R u96 (R u76 Z1439 76) 96),(R (R (R Z5550 u90 90) u100 100) u126 126),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2381,Z6960,Z2381,Z2381⟩,⟨(R u127 Z3260 127),(R Z7456 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,(R Z5202 u84 84),Z696,Z696⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5867 u126 126),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u113 Z2576 113),Z7050,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3595,(R Z7591 u98 98),Z3595,Z3595⟩⟩,⟨⟨Z981,(R Z5301 u84 84),Z981,Z981⟩,⟨Z2028,Z6300,Z2028,Z2028⟩,⟨(R u127 Z2834 127),Z7184,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3860,(R (R Z7749 u98 98) u108 108),Z3860,Z3860⟩⟩,⟨⟨Z1174,Z5405,Z1174,Z1174⟩,⟨(R (R Z2183 u98 98) u108 108),Z6596,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R (R Z3016 u90 90) u126 126),Z7277,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩,Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4420 u90 90) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1283 u90 90),(R (R Z5430 u90 90) u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2247,(R Z6688 u108 108),Z2247,Z2247⟩,⟨Z3093,Z7321,Z3093,Z3093⟩⟩,⟨⟨(R Z485 u12 12),(R Z5069 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1507,(R Z5581 u90 90),Z1507,Z1507⟩,⟨Z2477,Z6991,Z2477,Z2477⟩,⟨Z3327,(R (R Z7512 u88 88) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5228 u84 84) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1891,Z6096,Z1891,Z1891⟩,⟨Z2667,Z7104,Z2667,Z2667⟩,⟨Z3682,Z7652,Z3682,Z3682⟩⟩,⟨⟨Z1076,Z5324,Z1076,Z1076⟩,⟨Z2089,Z6404,Z2089,Z2089⟩,⟨Z2885,(R Z7213 u88 88),Z2885,Z2885⟩,⟨(R Z4152 u100 100),Z7775,(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4574 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1305,(R Z5471 u100 100),Z1305,Z1305⟩,⟨Z2328,Z6908,Z2328,Z2328⟩,⟨(R u63 Z3126 63),Z7382,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z5092 u100 100),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u96 Z1645 96),(R Z5765 u100 100),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2528 113),Z7009,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,(R (R Z7541 u88 88) u108 108),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5251 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1933 38),Z6164,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2706 49),Z7144,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3760,(R Z7700 u108 108),Z3760,Z3760⟩⟩,⟨⟨Z1092,Z5350,Z1092,Z1092⟩,⟨Z2131,Z6472,Z2131,Z2131⟩,⟨(R u49 Z2920 49),Z7241,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z4232 u84 84),Z7815,(R Z4232 u84 84),(R Z4232 u84 84)⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4664,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1388 u95 95),(R Z5508 u126 126),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2358,Z6944,Z2358,Z2358⟩,⟨(R u63 Z3237 63),(R Z7418 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5155 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1770,(R Z5783 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2544 49),Z7032,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3564,(R Z7563 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z939,(R Z5288 u84 84),Z939,Z939⟩,⟨Z1989,Z6244,Z1989,Z1989⟩,⟨Z2783,Z7168,Z2783,Z2783⟩,⟨Z3828,(R Z7735 u98 98),Z3828,Z3828⟩⟩,⟨⟨(R Z1124 u88 88),Z5391,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2149,(R Z6545 u98 98),Z2149,Z2149⟩,⟨Z2978,(R Z7260 u108 108),Z2978,Z2978⟩,⟨Z4298,Z7850,Z4298,Z4298⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4712,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,(R Z5563 u90 90),Z1470,Z1470⟩,⟨(R Z2397 u126 126),Z6971,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨(R u63 Z3266 63),Z7473,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z705,(R Z5206 u84 84),Z705,Z705⟩,⟨Z1821,Z5890,Z1821,Z1821⟩,⟨(R u49 Z2598 49),(R Z7063 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3632,Z7604,Z3632,Z3632⟩⟩,⟨⟨(R Z994 u4 4),(R Z5305 u84 84),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨(R u38 Z2032 38),Z6320,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2846 127),(R Z7188 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3868,(R Z7753 u98 98),Z3868,Z3868⟩⟩,⟨⟨(R (R Z1180 u88 88) u95 95),Z5409,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6612 u108 108),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u63 Z3037 63),(R Z7286 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4366 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4458,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1290,Z5441,Z1290,Z1290⟩,⟨Z2254,(R Z6887 u88 88),Z2254,Z2254⟩,⟨Z3101,(R Z7338 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z5073,(R (R Z510 u66 66) u90 90),(R (R Z510 u66 66) u90 90)⟩,⟨Z1517,(R (R Z5586 u90 90) u126 126),Z1517,Z1517⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6995 u98 98),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3417,(R (R Z7522 u88 88) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5232 u84 84) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),Z6112,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2671,(R Z7113 u108 108),Z2671,Z2671⟩,⟨Z3697,Z7665,Z3697,Z3697⟩⟩,⟨⟨Z1080,(R (R Z5330 u90 90) u100 100),Z1080,Z1080⟩,⟨Z2105,Z6420,Z2105,Z2105⟩,⟨Z2896,Z7218,Z2896,Z2896⟩,⟨Z4175,(R Z7787 u108 108),Z4175,Z4175⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4582 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1310,Z5486,Z1310,Z1310⟩,⟨Z2344,Z6914,Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z7392,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5105 u90 90) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R Z5770 u100 100),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2532 113),Z7013,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R Z7545 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z875,(R Z5256 u84 84),Z875,Z875⟩,⟨(R u38 Z1937 38),Z6184,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2731 113),(R Z7153 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3764,Z7710,Z3764,Z3764⟩⟩,⟨⟨Z1096,Z5359,Z1096,Z1096⟩,⟨Z2136,Z6492,Z2136,Z2136⟩,⟨Z2935,Z7247,Z2935,Z2935⟩,⟨(R Z4246 u84 84),(R Z7825 u108 108),(R Z4246 u84 84),(R Z4246 u84 84)⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z4676,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1394,(R Z5530 u90 90),Z1394,Z1394⟩,⟨(R u38 Z2362 38),(R (R Z6949 u88 88) u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3249 127),Z7435,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R Z5191 u126 126),Z671,Z671⟩,⟨Z1774,(R (R Z5787 u100 100) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2549 49),(R Z7039 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3574,Z7569,Z3574,Z3574⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5292 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2004,Z6260,Z2004,Z2004⟩,⟨(R Z2802 u102 102),Z7173,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3832,(R Z7740 u98 98),Z3832,Z3832⟩⟩,⟨⟨Z1129,(R Z5396 u126 126),Z1129,Z1129⟩,⟨Z2153,(R Z6560 u98 98),Z2153,Z2153⟩,⟨Z2989,Z7266,Z2989,Z2989⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4722,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,(R Z5568 u90 90),Z1480,Z1480⟩,⟨Z2401,Z6976,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7482 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z716,(R Z5210 u84 84),Z716,Z716⟩,⟨Z1829,Z6044,Z1829,Z1829⟩,⟨(R u113 Z2623 113),(R (R Z7085 u88 88) u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3641,(R Z7624 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z1048,(R (R Z5309 u84 84) u126 126),Z1048,Z1048⟩,⟨Z2038,Z6348,Z2038,Z2038⟩,⟨(R u127 Z2852 127),Z7199,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3876,(R Z7758 u98 98),Z3876,Z3876⟩⟩,⟨⟨Z1195,(R Z5414 u126 126),Z1195,Z1195⟩,⟨Z2197,Z6628,Z2197,Z2197⟩,⟨(R u127 Z3057 127),Z7290,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4392 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4510 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1295,Z5451,Z1295,Z1295⟩,⟨(R Z2266 u12 12),Z6893,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3115,(R (R Z7357 u98 98) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5081,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u96 Z1528 96),(R Z5668 u100 100),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u49 Z2511 49),(R Z6999 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3454,(R (R Z7527 u88 88) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z755 79),(R Z5239 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1925 38),Z6128,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2684,(R Z7128 u98 98),Z2684,Z2684⟩,⟨Z3722,(R Z7688 u98 98),Z3722,Z3722⟩⟩,⟨⟨Z1084,(R Z5337 u90 90),Z1084,Z1084⟩,⟨Z2110,Z6436,Z2110,Z2110⟩,⟨Z2906,Z7224,Z2906,Z2906⟩,⟨(R Z4190 u84 84),Z7799,(R Z4190 u84 84),(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4624,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1363,Z5497,Z1363,Z1363⟩,⟨Z2349,Z6930,Z2349,Z2349⟩,⟨Z3184,(R Z7400 u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z632 15),(R Z5113 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5774 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z7018,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3515,(R Z7550 u88 88),Z3515,Z3515⟩⟩,⟨⟨Z887,(R (R Z5271 u84 84) u100 100),Z887,Z887⟩,⟨(R u38 Z1941 38),Z6200,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2739 113),(R Z7158 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3774,Z7716,Z3774,Z3774⟩⟩,⟨⟨Z1110,(R Z5374 u100 100),Z1110,Z1110⟩,⟨Z2141,Z6512,Z2141,Z2141⟩,⟨(R u113 Z2947 113),(R (R Z7252 u98 98) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z4262,(R Z7834 u108 108),Z4262,Z4262⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z4685,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1409,(R (R Z5546 u90 90) u100 100),Z1409,Z1409⟩,⟨Z2367,(R Z6955 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3254 127),Z7442,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z5196 u84 84),Z690,Z690⟩,⟨Z1791,Z5839,Z1791,Z1791⟩,⟨(R u113 Z2569 113),Z7044,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3579,(R Z7583 u108 108),Z3579,Z3579⟩⟩,⟨⟨Z974,(R Z5296 u84 84),Z974,Z974⟩,⟨Z2013,Z6280,Z2013,Z2013⟩,⟨Z2806,(R Z7178 u98 98),Z2806,Z2806⟩,⟨Z3848,(R Z7744 u98 98),Z3848,Z3848⟩⟩,⟨⟨Z1155,Z5401,Z1155,Z1155⟩,⟨Z2168,Z6576,Z2168,Z2168⟩,⟨(R Z3012 u126 126),Z7271,(R Z3012 u126 126),(R Z3012 u126 126)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z452 65),(R Z5057 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1494 u95 95),(R Z5572 u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6982 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3298 127),(R Z7495 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z720 u80 80),(R Z5218 u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1843 u4 4),Z6060,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2634 113),(R Z7092 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3656,Z7631,Z3656,Z3656⟩⟩,⟨⟨Z1057,(R Z5313 u90 90),Z1057,Z1057⟩,⟨Z2047,(R (R Z6364 u88 88) u98 98),Z2047,Z2047⟩,⟨Z2871,(R Z7203 u88 88),Z2871,Z2871⟩,⟨Z3880,(R (R Z7762 u98 98) u108 108),Z3880,Z3880⟩⟩,⟨⟨Z1236,(R Z5418 u90 90),Z1236,Z1236⟩,⟨(R Z2236 u108 108),Z6644,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3068,(R Z7307 u88 88),Z3068,Z3068⟩,(R Z4404 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4415 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1274,(R Z5427 u90 90),Z1274,Z1274⟩,⟨Z2243,Z6672,Z2243,Z2243⟩,⟨Z3088,(R Z7316 u88 88),Z3088,Z3088⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5063 u84 84) u100 100),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1500,(R Z5578 u90 90),Z1500,Z1500⟩,⟨Z2454,(R Z6987 u108 108),Z2454,Z2454⟩,⟨Z3319,(R (R Z7507 u88 88) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z5223 u84 84) u90 90),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u38 Z1879 38),(R Z6084 u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2664,Z7100,Z2664,Z2664⟩,⟨Z3672,(R Z7646 u98 98),Z3672,Z3672⟩⟩,⟨⟨Z1072,Z5320,Z1072,Z1072⟩,⟨Z2083,(R Z6388 u88 88),Z2083,Z2083⟩,⟨Z2881,(R (R Z7210 u88 88) u108 108),Z2881,Z2881⟩,⟨Z3886,(R Z7768 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4566 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1302,(R Z5467 u100 100),Z1302,Z1302⟩,⟨Z2318,(R Z6903 u88 88),Z2318,Z2318⟩,⟨(R Z3123 u108 108),Z7374,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5087 u126 126),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5705,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z7006,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R (R Z7534 u88 88) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5246 u84 84) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1930 38),Z6148,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z7135 u98 98),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3756,(R Z7695 u98 98),Z3756,Z3756⟩⟩,⟨⟨Z1089,Z5345,Z1089,Z1089⟩,⟨Z2125,Z6460,Z2125,Z2125⟩,⟨(R Z2911 u88 88),Z7237,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨(R (R Z4214 u84 84) u100 100),(R Z7809 u108 108),(R (R Z4214 u84 84) u100 100),(R (R Z4214 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4656,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1375,(R Z5505 u126 126),Z1375,Z1375⟩,⟨Z2354,Z6940,Z2354,Z2354⟩,⟨Z3201,(R Z7408 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),(R Z5152 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1723 38),(R Z5780 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2541,(R Z7027 u108 108),Z2541,Z2541⟩,⟨Z3547,(R (R Z7560 u88 88) u108 108),Z3547,Z3547⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R (R Z5276 u84 84) u100 100) u126 126),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u38 Z1950 38),Z6220,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2768,(R Z7165 u108 108),Z2768,Z2768⟩,⟨Z3823,Z7730,Z3823,Z3823⟩⟩,⟨⟨Z1121,(R Z5379 u100 100),Z1121,Z1121⟩,⟨Z2146,(R Z6536 u98 98),Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z7257,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4292,(R Z7844 u108 108),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4704,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,(R Z5560 u90 90),Z1447,Z1447⟩,⟨Z2387,Z6962,Z2387,Z2387⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7469 u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z697,(R Z5203 u84 84),Z697,Z697⟩,⟨(R Z1817 u67 67),Z5869,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2594,Z7052,Z2594,Z2594⟩,⟨Z3596,(R (R Z7592 u98 98) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z983,(R (R Z5302 u84 84) u126 126),Z983,Z983⟩,⟨Z2029,Z6308,Z2029,Z2029⟩,⟨(R u127 Z2837 127),Z7185,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3861,(R Z7750 u98 98),Z3861,Z3861⟩⟩,⟨⟨(R (R Z1176 u88 88) u95 95),Z5406,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6600,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z7283 u108 108),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4432 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1285 u90 90),(R Z5433 u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2248,Z6696,Z2248,Z2248⟩,⟨Z3094,Z7325,Z3094,Z3094⟩⟩,⟨⟨(R u76 Z486 76),(R Z5070 u84 84),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1508,(R Z5582 u90 90),Z1508,Z1508⟩,⟨Z2478,(R Z6992 u98 98),Z2478,Z2478⟩,⟨Z3345,(R Z7518 u88 88),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5229 u84 84) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1897,Z6100,Z1897,Z1897⟩,⟨Z2668,Z7106,Z2668,Z2668⟩,⟨Z3683,(R Z7655 u108 108),Z3683,Z3683⟩⟩,⟨⟨Z1077,Z5325,Z1077,Z1077⟩,⟨Z2090,Z6408,Z2090,Z2090⟩,⟨Z2886,(R Z7214 u88 88),Z2886,Z2886⟩,⟨Z4164,(R Z7777 u108 108),Z4164,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4576 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1306,(R (R Z5472 u100 100) u126 126),Z1306,Z1306⟩,⟨Z2330,Z6910,Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z7388 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z5099,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R Z5766 u100 100),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨(R u113 Z2529 113),Z7010,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,(R Z7542 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5253 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1934 38),Z6168,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2707 49),Z7146,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3761,Z7703,Z3761,Z3761⟩⟩,⟨⟨Z1093,(R Z5351 u126 126),Z1093,Z1093⟩,⟨Z2133,(R Z6476 u108 108),Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z7243 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z4236 u84 84),Z7817,(R Z4236 u84 84),(R Z4236 u84 84)⟩⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4666,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1390 u95 95),(R Z5519 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2359 38),Z6945,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3238 63),Z7421,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5156 u100 100) u126 126),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1771,(R Z5784 u100 100),Z1771,Z1771⟩,⟨(R u49 Z2545 49),Z7034,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3566,(R Z7564 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z940,(R Z5289 u84 84),Z940,Z940⟩,⟨Z1990,Z6248,Z1990,Z1990⟩,⟨Z2792,Z7169,Z2792,Z2792⟩,⟨Z3829,(R (R Z7736 u98 98) u108 108),Z3829,Z3829⟩⟩,⟨⟨(R Z1125 u88 88),Z5393,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2150,(R Z6548 u98 98),Z2150,Z2150⟩,⟨Z2981,Z7262,Z2981,Z2981⟩,Z4299⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4714,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,(R Z5564 u90 90),Z1471,Z1471⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6972 u98 98),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3267 63),(R Z7479 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z707,(R (R Z5207 u84 84) u126 126),Z707,Z707⟩,⟨Z1823,Z6032,Z1823,Z1823⟩,⟨(R u49 Z2610 49),(R Z7082 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3633,Z7606,Z3633,Z3633⟩⟩,⟨⟨(R Z996 u4 4),(R (R Z5306 u84 84) u126 126),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨(R u38 Z2033 38),(R Z6332 u108 108),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2847 127),Z7191,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3873,(R (R Z7754 u98 98) u108 108),Z3873,Z3873⟩⟩,⟨⟨Z1183,Z5410,Z1183,Z1183⟩,⟨Z2189,Z6616,Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z7287,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4374 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4476 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1291,(R Z5442 u126 126),Z1291,Z1291⟩,⟨Z2256,Z6890,Z2256,Z2256⟩,⟨Z3106,Z7340,Z3106,Z3106⟩⟩,⟨⟨Z512,(R Z5074 u90 90),Z512,Z512⟩,⟨Z1518,(R Z5613 u100 100),Z1518,Z1518⟩,⟨(R (R Z2505 u80 80) u108 108),(R (R Z6996 u98 98) u108 108),(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3418,(R (R Z7523 u88 88) u98 98),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5233 u84 84) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),(R Z6116 u88 88),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2672,(R Z7123 u108 108),Z2672,Z2672⟩,⟨Z3703,(R Z7668 u108 108),Z3703,Z3703⟩⟩,⟨⟨Z1081,(R Z5332 u90 90),Z1081,Z1081⟩,⟨Z2107,Z6424,Z2107,Z2107⟩,⟨Z2897,Z7220,Z2897,Z2897⟩,⟨Z4176,(R Z7788 u108 108),Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4584 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1311,(R Z5487 u126 126),Z1311,Z1311⟩,⟨Z2345,Z6915,Z2345,Z2345⟩,⟨(R u127 Z3163 127),Z7394,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z5108 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1659,(R Z5771 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z7014,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3501,(R (R Z7547 u88 88) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z876,(R (R Z5257 u84 84) u126 126),Z876,Z876⟩,⟨(R u38 Z1938 38),Z6188,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2732 113),Z7155,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3765,Z7711,Z3765,Z3765⟩⟩,⟨⟨Z1100,Z5360,Z1100,Z1100⟩,⟨Z2138,(R Z6496 u98 98),Z2138,Z2138⟩,⟨(R u113 Z2940 113),(R Z7248 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z4254,(R Z7826 u108 108),Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z4678,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1396,(R (R Z5543 u90 90) u100 100),Z1396,Z1396⟩,⟨(R u38 Z2363 38),(R Z6951 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3250 127),Z7436,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z679,(R Z5193 u84 84),Z679,Z679⟩,⟨Z1775,(R (R Z5788 u100 100) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2550 49),Z7040,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3575,Z7570,Z3575,Z3575⟩⟩,⟨⟨(R Z969 u67 67),(R Z5293 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2006,Z6264,Z2006,Z2006⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z7174 u88 88),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩,⟨Z3841,(R Z7741 u98 98),Z3841,Z3841⟩⟩,⟨⟨Z1130,Z5397,Z1130,Z1130⟩,⟨Z2154,(R Z6564 u98 98),Z2154,Z2154⟩,⟨Z2991,(R Z7267 u108 108),Z2991,Z2991⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4724,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,(R Z5569 u90 90),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6977 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3295 127),Z7486,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z717,(R (R Z5212 u84 84) u100 100),Z717,Z717⟩,⟨Z1830,(R Z6048 u88 88),Z1830,Z1830⟩,⟨(R u113 Z2624 113),(R Z7088 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3642,(R Z7626 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z1051,(R Z5310 u84 84),Z1051,Z1051⟩,⟨(R u38 Z2041 38),(R Z6352 u88 88),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2855,Z7200,Z2855,Z2855⟩,⟨Z3877,(R (R Z7759 u98 98) u108 108),Z3877,Z3877⟩⟩,⟨⟨(R (R Z1203 u8 8) u32 32),Z5415,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨Z2198,Z6632,Z2198,Z2198⟩,⟨(R u127 Z3061 127),Z7291,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4394 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4560 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1296,Z5452,Z1296,Z1296⟩,⟨(R Z2268 u12 12),Z6895,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3118 u108 108),(R Z7358 u98 98),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5082,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u96 Z1529 96),(R Z5669 u100 100),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u49 Z2514 49),(R Z7000 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R (R Z7528 u88 88) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z5240 u84 84),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u38 Z1926 38),(R Z6132 u98 98),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2694 u100 100),(R Z7129 u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3726,(R Z7689 u98 98),Z3726,Z3726⟩⟩,⟨⟨Z1085,(R Z5338 u90 90),Z1085,Z1085⟩,⟨Z2112,Z6444,Z2112,Z2112⟩,⟨(R Z2907 u88 88),Z7226,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨(R Z4192 u84 84),Z7801,(R Z4192 u84 84),(R Z4192 u84 84)⟩⟩⟩,⟨⟨⟨Z244,Z4628,Z244,Z244⟩,⟨Z1364,Z5499,Z1364,Z1364⟩,⟨(R u38 Z2350 38),(R Z6932 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3194,(R Z7403 u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),(R Z5117 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5775 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z7020,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3525,(R Z7556 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z888,(R (R Z5272 u84 84) u100 100),Z888,Z888⟩,⟨(R u38 Z1942 38),Z6204,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2744 113),Z7159,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3793,Z7721,Z3793,Z3793⟩⟩,⟨⟨Z1111,(R Z5375 u100 100),Z1111,Z1111⟩,⟨Z2142,(R Z6516 u108 108),Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R Z7253 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z4264,(R Z7835 u108 108),Z4264,Z4264⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z4686,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R (R Z5547 u90 90) u100 100),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R u38 Z2368 38),(R Z6956 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3255 127),(R Z7446 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,(R (R Z5198 u84 84) u100 100),Z691,Z691⟩,⟨(R Z1812 u100 100),Z5841,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2571 113),Z7046,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3589,Z7586,Z3589,Z3589⟩⟩,⟨⟨Z975,(R (R Z5297 u84 84) u126 126),Z975,Z975⟩,⟨Z2024,Z6284,Z2024,Z2024⟩,⟨(R u63 Z2814 63),Z7180,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3854,(R Z7745 u98 98),Z3854,Z3854⟩⟩,⟨⟨Z1167,(R Z5402 u126 126),Z1167,Z1167⟩,⟨Z2169,Z6580,Z2169,Z2169⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z7273 u108 108),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,Z4322⟩⟩,⟨⟨⟨Z455,(R Z5058 u84 84),Z455,Z455⟩,⟨(R Z1495 u95 95),(R Z5573 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6983,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7496 u88 88) u108 108),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R Z721 u80 80),(R Z5219 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1844 u4 4),(R Z6064 u98 98),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2635 113),(R Z7094 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3658,(R Z7638 u108 108),Z3658,Z3658⟩⟩,⟨⟨Z1063,Z5314,Z1063,Z1063⟩,⟨(R u72 Z2065 72),(R Z6368 u88 88),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2872,(R Z7204 u88 88),Z2872,Z2872⟩,⟨Z3881,(R Z7763 u98 98),Z3881,Z3881⟩⟩,⟨⟨Z1248,(R Z5419 u90 90),Z1248,Z1248⟩,⟨(R Z2237 u108 108),Z6652,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,(R Z7308 u88 88),Z3071,Z3071⟩,(R Z4408 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23999 ok23999)
