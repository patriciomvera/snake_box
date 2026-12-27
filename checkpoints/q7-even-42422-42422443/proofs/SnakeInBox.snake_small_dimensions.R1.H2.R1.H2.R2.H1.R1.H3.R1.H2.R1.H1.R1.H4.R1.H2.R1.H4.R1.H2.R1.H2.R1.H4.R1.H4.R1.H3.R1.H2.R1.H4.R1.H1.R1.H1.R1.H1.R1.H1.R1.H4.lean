import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34960 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 111057922768916) (lf 57349)) (node (lf 1826971) (lf 810731500105793560) (lf 1826971) (lf 1826971)) (node (lf 127007486189767) (lf 1135007169977516086) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 1044957722384859206) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110510650499205) (lf 3293511) (lf 882798992701292586) (lf 110510650499205)) (node (lf 1053944579064422538) (lf 109961632120860) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 113813078204559) (lf 1117015866312949856) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 8117197971152999383048) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512728588) (lf 3408249) (lf 101160975990840) (lf 10035389081661512728588)) (node (lf 101717107957927) (lf 1135006070465789992) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 76972189450252) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 1044909887320621064) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101165338640520) (lf 8855247882485865283600) (lf 9003056050843736145988) (lf 101165338640520)) (node (lf 35738222026797) (lf 102258876825644) (lf 35738222026797) (lf 35738222026797)) (node (lf 140752589668512) (lf 1099000916034355242) (lf 140752589668512) (lf 140752589668512)) (node (lf 974959) (lf 8117450174931155845132) (lf 974959) (lf 974959)))) (node (node (node (lf 1204363) (lf 3195179) (lf 765703203366191142) (lf 1204363)) (node (lf 6509830161) (lf 109961363849240) (lf 6509830161) (lf 6509830161)) (node (lf 110514207752328) (lf 1008916280176803898) (lf 110514207752328) (lf 110514207752328)) (node (lf 15772246187) (lf 115455096930384) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 3408215) (lf 7453331380370105925682) (lf 9597722763)) (node (lf 11745419407) (lf 8264979100320919928860) (lf 11745419407) (lf 11745419407)) (node (lf 12396716473473078771728) (lf 9150666037728258162766) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13724936103172250681444) (lf 6789167505832317108232) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013723795) (lf 3506559) (lf 8560172059089269456956) (lf 12013723795)) (node (lf 66524279136309) (lf 123151745286184) (lf 66524279136309) (lf 66524279136309)) (node (lf 8191345281055680184474) (lf 1004423672578670604) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 909804095509004300) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 8855364976076177129488) (lf 1098989367538319434) (lf 14698373275)) (node (lf 68723570810925) (lf 119860189937708) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990891) (lf 1004413779926663224) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 1098955282677628940) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1105927) (lf 3309875) (lf 7453367402570055188518) (lf 1105927)) (node (lf 15302295684) (lf 8043708241229526974488) (lf 15302295684) (lf 15302295684)) (node (lf 1053955576127045770) (lf 138551887888448) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960495) (lf 1004423677276291154) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720907) (lf 3490145) (lf 990889780731052082) (lf 86321394720907)) (node (lf 100617462112403) (lf 8043708243428550230044) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400389) (lf 122606687084582) (lf 16443400389) (lf 16443400389)) (node (lf 136905641205941) (lf 9002812823478508863496) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691192343) (lf 131954818023491) (lf 945859281747066940) (lf 3691192343)) (node (lf 66524279021593) (lf 1080981565829988392) (lf 66524279021593) (lf 66524279021593)) (node (lf 139103322218715) (lf 6375997460) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 9002776796880513089548) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736230924) (lf 8264843990133075312664) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 1117015860944044076) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 122608163684412) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 909820588183601172) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7305658333200028598407) (lf 3375425) (lf 828755797172748330) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 9298275989428408090648) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628113) (lf 963883583377424462) (lf 7315628113) (lf 7315628113)) (node (lf 111225898279995991999184976) (lf 120953527591004) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956871) (lf 3211631) (lf 8560136028093227171896) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 102258474057768) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116164807) (lf 1004410478170505224) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 8560136001704948105224) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143619751945) (lf 9150287701274697891856) (lf 8117477227315245695044) (lf 18143619751945)) (node (lf 94905178124558541550665754) (lf 1116988373152940076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 882810541465698342) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 828739304498331660) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270351) (lf 783709901133545496) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 1135006070465888308) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 1004423676336767044) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 101162317971476) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 134148203872276) (lf 155655)) (node (lf 1564815) (lf 8264952076524132401176) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 8043708257722201391158) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117020816129425608) (lf 111057050402890) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7379382255801213173892) (lf 3408207) (lf 891806191956049962) (lf 7379382255801213173892)) (node (lf 59927477723149) (lf 1008892084880769052) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071978770998050958) (lf 1135043458961997944) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 801715503818244104) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 3539321) (lf 1098979471933440056) (lf 9731956873)) (node (lf 135802102669479) (lf 1080963973643681832) (lf 135802102669479) (lf 135802102669479)) (node (lf 104575551798932480008470554) (lf 1004403881369075724) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775554745) (lf 9002956938666584981512) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959660571) (lf 927820693310537744) (lf 1044943972449714246) (lf 3959660571)) (node (lf 33539064504349) (lf 1116994970222805036) (lf 33539064504349) (lf 33539064504349)) (node (lf 843843) (lf 1004410480989077554) (lf 843843) (lf 843843)) (node (lf 2105595) (lf 891789697402585100) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3391789) (lf 7231952430489609371686) (lf 872488965)) (node (lf 15100813469) (lf 1008889885857677336) (lf 15100813469) (lf 15100813469)) (node (lf 127556839309448) (lf 8265069188806141919290) (lf 127556839309448) (lf 127556839309448)) (node (lf 7315742765) (lf 120952655151184) (lf 7315742765) (lf 7315742765))) (node (node (lf 11476787339) (lf 3211609) (lf 8560136024794692288562) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 109961632284700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512451469747699730) (lf 9298140915524447191126) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13724936101522781798452) (lf 7453250292487068925960) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161436819) (lf 85764591607836) (lf 891816086218522684) (lf 14161436819)) (node (lf 31339772715033) (lf 113263120072744) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810525) (lf 1098955282677751820) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 76973061865484) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 8855401004873196158992) (lf 7248478288) (lf 51129237069845)) (node (lf 95509714816837451367415836) (lf 138551887888428) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315726437) (lf 1004418177973239864) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 1098955282677694476) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 909818391442309158) (lf 4764852231)) (node (lf 88859811084653856798556166) (lf 8043744270026546003992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241787979) (lf 1080977167783411776) (lf 6241787979) (lf 6241787979)) (node (lf 16175194343) (lf 122609640243282) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174300680324) (lf 3195235) (lf 945853784188928050) (lf 79174300680324)) (node (lf 837769598330101906) (lf 8265105201110486532124) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16376365266) (lf 122609640030271) (lf 16376365266) (lf 16376365266)) (node (lf 16980549813) (lf 7453313342881852227592) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 684626310882066448) (lf 1044938474623008828) (lf 10268893331)) (node (lf 136901614297241) (lf 1080983764853276712) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103053766813) (lf 6376062996) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558125) (lf 801717704855011340) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914654638221) (lf 810731499300388888) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 1135043453861691436) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 122608163848252) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 1044928579017981972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666164741) (lf 3506497) (lf 7453331375972059414570) (lf 22541666164741)) (node (lf 1400875) (lf 109961632088092) (lf 1400875) (lf 1400875)) (node (lf 6241689613) (lf 1117005970708299854) (lf 6241689613) (lf 6241689613)) (node (lf 13577380161132323209296) (lf 127558314983528) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892706443) (lf 3441009) (lf 882806687403638840) (lf 13892706443)) (node (lf 12685058227) (lf 117653515894824) (lf 12685058227) (lf 12685058227)) (node (lf 999917328870719638) (lf 74773166686216) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 882780299124572168) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48932092846101) (lf 963849490866176016) (lf 945863679390908484) (lf 48932092846101)) (node (lf 103916399648923) (lf 98960341893164) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555800657) (lf 1004413778718703654) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153060609606975708) (lf 7453331359479384997900) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778267) (lf 83567179038744) (lf 778267) (lf 778267)) (node (lf 15369576645) (lf 1080973873812209716) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642341) (lf 122608700719172) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 909830483788398612) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 134148204101652) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 819738699360550936) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 8855446061760190873654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 122609103208522) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803498022609028) (lf 3211601) (lf 1098971775352111146) (lf 900803498022609028)) (node (lf 1351139265865949196) (lf 900815593455075356) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 5436465169) (lf 9150548944137946316878) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 74772159561736) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 3391869) (lf 1044936275868319800) (lf 720655664502898824)) (node (lf 9076653869361651925158) (lf 1008908577555300392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 1004410478438940684) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 1044909887589253128) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537361555) (lf 981894679593959440) (lf 111057922818122) (lf 10537361555)) (node (lf 68723570860061) (lf 117653516058668) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 1004418177570586674) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 8117477196528920117260) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 828753598149492774) (lf 4630618117)) (node (lf 1008894837687255184) (lf 927851484602286104) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 50033081278475) (lf 9298167921729048674362) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389500973) (lf 7248412735) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624500363) (lf 3391835) (lf 8117450195821876772914) (lf 13624500363)) (node (lf 16107552912) (lf 1134992876326354972) (lf 16107552912) (lf 16107552912)) (node (lf 14430134419) (lf 9150666042126304673878) (lf 14430134419) (lf 14430134419)) (node (lf 136905641320629) (lf 765686710691774472) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29138736029701) (lf 4496654376) (lf 8560199080687033729084) (lf 29138736029701)) (node (lf 35737953542169) (lf 131954818023464) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369947) (lf 122607894986772) (lf 8389369947) (lf 8389369947)) (node (lf 16980599019) (lf 747674509326467084) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537050976269) (lf 9150593946049359642640) (lf 127550597431376) (lf 33537050976269)) (node (lf 139100905971869) (lf 1135020364117164076) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693637) (lf 122607895412792) (lf 7315693637) (lf 7315693637)) (node (lf 8658034785) (lf 765703198936973332) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 6789203553321033809962) (lf 10134560903)) (node (lf 100067236438150) (lf 8265123213309972791320) (lf 100067236438150) (lf 100067236438150)) (node (lf 7315480645) (lf 1117010363385823296) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 122610311200856) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3178857) (lf 990889781804892210) (lf 1171471)) (node (lf 1089973376620322962) (lf 8855446047466539712540) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 1004379691844468744) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8560117987306438590472) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 900803498021683216) (lf 990895279363031100) (lf 12282159251)) (node (lf 1116994424628740248) (lf 1117015860944044072) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16980353181) (lf 7248535572) (lf 16980353181) (lf 16980353181)) (node (lf 68727329235005) (lf 6936804511016068513804) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 846764701413228684) (lf 109961363652632) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664705601568) (lf 8265123225404600696878) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375)) (node (lf 3260675) (lf 909824986230177812) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740061023700435124228) (lf 3195205) (lf 8117414162626811232298) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 1080949679992406044) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535523139655) (lf 1080981571735781462) (lf 44535523139655) (lf 44535523139655)) (node (lf 140753663541480) (lf 630578715964833800) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600842263877932630150) (lf 3539313) (lf 882806689282687032) (lf 7600842263877932630150)) (node (lf 134702859493557) (lf 138546786959400) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526963769431) (lf 122604674023432) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122649) (lf 9002893888271801679880) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 84628054252196339615170568) (lf 1134986279256391696) (lf 107759387934788) (lf 84628054252196339615170568)) (node (lf 138001260109979) (lf 1080962874132037676) (lf 138001260109979) (lf 138001260109979)) (node (lf 106389051217826615441096736) (lf 1004423674323501094) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1139548161054572732) (lf 8117414146134136815628) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319067) (lf 1008889885857513496) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 8855364995867386429492) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 108858027147334) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277077) (lf 103361341259796) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7305676356389798494246) (lf 1597573)) (node (lf 2214797329) (lf 9150404799263056248856) (lf 2214797329) (lf 2214797329)) (node (lf 110514274869385) (lf 1080966172667019322) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 111057922941002) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3277139) (lf 828760195219259442) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 9297969746852769595420) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7584096337) (lf 9298140911126400680014) (lf 7584096337) (lf 7584096337)) (node (lf 68727597867123) (lf 6789149491433807593480) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 3539325) (lf 7453367414664683094076) (lf 3422724115)) (node (lf 1515577) (lf 13422297128) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 1004418175020449804) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284664) (lf 801717702841499660) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 1135017066924834832) (lf 8560280153176907939914) (lf 12550627475)) (node (lf 35738221912093) (lf 136347495432236) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876163) (lf 1004406083345154104) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 76971720179724) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 846767995316830246) (lf 13221568645)) (node (lf 1474692) (lf 1080973871933161496) (lf 1474692) (lf 1474692)) (node (lf 120410416439435) (lf 119860189937728) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211047) (lf 134155384815696) (lf 7584211047) (lf 7584211047))) (node (node (lf 24740957921293) (lf 3375457) (lf 891810588123512882) (lf 24740957921293)) (node (lf 32439284441139) (lf 1008916278163537948) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 9298240000213807661152) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028069) (lf 7231925392399170682888) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10182836929063844724740) (lf 4496818220) (lf 990895278289190972) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 1008919572671741992) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321693) (lf 107758515421204) (lf 6510321693) (lf 6510321693)) (node (lf 16846315707) (lf 6936741460621285212172) (lf 16846315707) (lf 16846315707))) (node (node (lf 85835946946058649289785356) (lf 702645109048705048) (lf 127550597431384) (lf 85835946946058649289785356)) (node (lf 138551150198940) (lf 1135024762163740716) (lf 138551150198940) (lf 138551150198940)) (node (lf 1908965) (lf 1004411581171810364) (lf 1908965) (lf 1908965)) (node (lf 8657838145) (lf 91264834125844) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 7305739408983605051434) (lf 13355835527)) (node (lf 1035927981531652230) (lf 9150593950447406153752) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315480589) (lf 1135030259721961536) (lf 7315480589) (lf 7315480589)) (node (lf 1974385) (lf 14966161496) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 3342697) (lf 7305757431078695960632) (lf 5301723147)) (node (lf 64325524299827) (lf 9298275991627431346204) (lf 64325524299827) (lf 64325524299827)) (node (lf 47834326425623) (lf 1004403881100640264) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 7305757404690416893960) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 702640709391581200) (lf 1098981670956924988) (lf 14429905047)) (node (lf 33539064487979) (lf 1135043453861691432) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 1004396186532397094) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 828739302619283468) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282651873420) (lf 1008889885857480728) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 614467) (lf 9297996781644673400884) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1004418178778546244) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 846777889042399252) (lf 3350935) (lf 3350935)))) (node (node (node (lf 84122371432583) (lf 3342661) (lf 882798990822244394) (lf 84122371432583)) (node (lf 102266259726474) (lf 810733698323677212) (lf 102266259726474) (lf 102266259726474)) (node (lf 100948774286038799349235726) (lf 1080983770759037018) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7852679251) (lf 7231754255613330292744) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143082815497) (lf 3277173) (lf 8560181064089500958776) (lf 18143082815497)) (node (lf 1499191) (lf 98960341893160) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297302) (lf 74774039224328) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 70926621024345) (lf 909801897425715208) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 101715631349897) (lf 1080943082922672144) (lf 107759388000324) (lf 101715631349897)) (node (lf 9224227824150619963546) (lf 1008906378532012076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668572) (lf 122606687453222) (lf 140752589668572) (lf 140752589668572)) (node (lf 1056863) (lf 7453367388276404027404) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 783709902341521432) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 109963377115190) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915977) (lf 108858027212870) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424537) (lf 1044942872669356052) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 120952453726228) (lf 155653)) (node (lf 1237135) (lf 900818891721572376) (lf 1237135) (lf 1237135)) (node (lf 113812943986823) (lf 963880283634581558) (lf 113812943986823) (lf 113812943986823)) (node (lf 9150666052579048063176) (lf 108858899685446) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 110511187370117) (lf 3342663) (lf 9002893906963499352106) (lf 110511187370117)) (node (lf 33538124898317) (lf 927827290380140572) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717199) (lf 1135030264822464608) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577896691) (lf 630578721870413832) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512728584) (lf 3424633) (lf 990893079265935416) (lf 10035389081661512728584)) (node (lf 101717107957911) (lf 100059853537320) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 122604941901836) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 74774039101448) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 828750302635278472) (lf 819734301314039824) (lf 1098986069003436100) (lf 828750302635278472)) (node (lf 35738222026781) (lf 109963645501484) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 1004403883919212594) (lf 843877) (lf 843877)) (node (lf 974943) (lf 8560172032700990390284) (lf 974943) (lf 974943)))) (node (node (node (lf 1597579) (lf 3244331) (lf 9002776811174164250662) (lf 1597579)) (node (lf 6510092321) (lf 927825091357048856) (lf 6510092321) (lf 6510092321)) (node (lf 1044945627757707400) (lf 1080973874214862906) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1126030764498567338) (lf 122609640030288) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10403029131) (lf 3424599) (lf 846774591849726002) (lf 10403029131)) (node (lf 16040452263) (lf 8855274910680699322396) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8265123247394833252438) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 6936741458422261956616) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 3539327) (lf 882808888305942588) (lf 14161207443)) (node (lf 35737953558569) (lf 131948912050216) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 1044957718492545036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615731) (lf 76971182817292) (lf 8389615731) (lf 8389615731))) (node (node (lf 8043618171440365453450) (lf 9150512881256066826256) (lf 1044950569250865232) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 123158724870188) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 105015709139000) (lf 1990851) (lf 1990851)) (node (lf 9445859000902036996286) (lf 990868890010189836) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 882796791798988838) (lf 1006706695)) (node (lf 1368103) (lf 8265069170114444247064) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 963883575726948416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1044950569250971730) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720901) (lf 3514795) (lf 1044932977064804402) (lf 86321394720901)) (node (lf 133602945179827) (lf 8265069172313467502620) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443482309) (lf 105015709261880) (lf 16443482309) (lf 16443482309)) (node (lf 16712114357) (lf 6936804508817045258248) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838675991) (lf 1008919579315667022) (lf 8560235109484052758588) (lf 5838675991)) (node (lf 94300641436780481642561560) (lf 1117010363385823272) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 123709890977949) (lf 14965932052) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 6789203536828359393292) (lf 2072701) (lf 2072701))) (node (node (lf 103914386186381) (lf 9150287705672744402968) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 1135030259721961516) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 990895278490615868) (lf 7449944167) (lf 7449944167)) (node (lf 17249018081) (lf 93463857414164) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1122313) (lf 3408193) (lf 9002839863767970807850) (lf 1122313)) (node (lf 1333122667058085896) (lf 85764860084252) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6241787917) (lf 981897981886939214) (lf 6241787917) (lf 6241787917)) (node (lf 13577380161132323242088) (lf 122610311331932) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745239183) (lf 3285391) (lf 846777892263657528) (lf 11745239183)) (node (lf 103916265447603) (lf 4295327784) (lf 103916265447603) (lf 103916265447603)) (node (lf 118211661586583) (lf 1004411577682149384) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 846751503984590856) (lf 16577781975) (lf 16577781975))) (node (node (lf 48930482233365) (lf 79169132494864) (lf 8560199085085080240196) (lf 48930482233365)) (node (lf 94905178124558541550600218) (lf 1135002771930857516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 882796792805621798) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 9002839847275296391180) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778273) (lf 810731499300421656) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 927851486481334324) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 1044942872669577284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326217) (lf 1098979471933243412) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 155659) (lf 3473695) (lf 7248478228) (lf 155659)) (node (lf 1826959) (lf 8855247886883911794712) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 8265069186607118663734) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465800) (lf 122609103142986) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 900799099506311300) (lf 3457359) (lf 1044928579018293290) (lf 900799099506311300)) (node (lf 1351112876580225036) (lf 1080949679992438812) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1071978770998018190) (lf 8043744299713359953998) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 828737101985120264) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 3187075) (lf 1044936275599753272) (lf 9731940489)) (node (lf 100617327796375) (lf 1116992771199516712) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 1004406080392364044) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775456441) (lf 74774039166984) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107144219) (lf 1008885487811166224) (lf 111056580640842) (lf 6107144219)) (node (lf 68723570860085) (lf 1135009369000722476) (lf 68723570860085) (lf 68723570860085)) (node (lf 843811) (lf 1004411580500721714) (lf 843811) (lf 843811)) (node (lf 2105591) (lf 8560181039900245147660) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3440941) (lf 7305739406784581795878) (lf 1409359877)) (node (lf 10805780625) (lf 1080947480969347096) (lf 10805780625) (lf 10805780625)) (node (lf 1663051) (lf 8855419042361449857082) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 122610311200848) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3277145) (lf 846774593728774194) (lf 13624270987)) (node (lf 16174669969) (lf 1008892084880932892) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 8855446079352376918102) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250566708) (lf 765686708812726280) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 945853788618670227) (lf 85766403588124) (lf 891816087560699964) (lf 945853788618670227)) (node (lf 66524279136297) (lf 117661166649384) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321755) (lf 1099000914021089292) (lf 6510321755) (lf 6510321755)) (node (lf 8255332443) (lf 6789149493632830849036) (lf 8255332443) (lf 8255332443))) (node (node (lf 51131384569883) (lf 9150548910053085855760) (lf 134148203937872) (lf 51131384569883)) (node (lf 103916399665309) (lf 1008919572671741996) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852597349) (lf 105015709204536) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 990868891083964428) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764917767) (lf 3473719) (lf 1044926379995037734) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 8265105198911463276568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315529803) (lf 1117005965339246656) (lf 7315529803) (lf 7315529803)) (node (lf 16175194319) (lf 1098993765584724050) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771571798154) (lf 3260771) (lf 8560235103986494619698) (lf 85771571798154)) (node (lf 1089973376620331187) (lf 9150548916650155622428) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16376283332) (lf 14965997631) (lf 16376283332) (lf 16376283332)) (node (lf 16443547829) (lf 828737103596027912) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893319) (lf 6641512492847125954576) (lf 103361341489212) (lf 10268893319)) (node (lf 136901614280857) (lf 1117012562409111592) (lf 136901614280857) (lf 136901614280857)) (node (lf 16980386013) (lf 14965997588) (lf 16980386013) (lf 16980386013)) (node (lf 70926889558077) (lf 7748434228663000907788) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 121506840682637) (lf 819738698689347608) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 963880283097710638) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449927751) (lf 1099000917242314812) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 93465736462356) (lf 3187075) (lf 3187075)))) (node (node (node (lf 22541666230281) (lf 3522881) (lf 846770193803214890) (lf 22541666230281)) (node (lf 32438747504683) (lf 963856087935942684) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315431437) (lf 1135020369217814606) (lf 7315431437) (lf 7315431437)) (node (lf 13577380161132188991568) (lf 1099005860212703327) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745222791) (lf 3457393) (lf 882806687940509752) (lf 11745222791)) (node (lf 134702859460787) (lf 123151745122344) (lf 134702859460787) (lf 134702859460787)) (node (lf 1108007568553951382) (lf 945830694914506760) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 7748515291257270468616) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846089) (lf 1008885487810969616) (lf 107758045757508) (lf 48932092846089)) (node (lf 103916399583387) (lf 109963242799148) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313305) (lf 122606687223846) (lf 70925010313305) (lf 70925010313305)) (node (lf 1153060609606975676) (lf 846753701128798220) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 188431) (lf 109961363685400) (lf 188431) (lf 188431)) (node (lf 13490495621) (lf 1117002670831239220) (lf 13490495621) (lf 13490495621)) (node (lf 66527500738601) (lf 1098986069003329604) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522833) (lf 103359462211604) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 6567806593440074252326) (lf 1106053)) (node (lf 2214830097) (lf 900819991233216536) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 9150593966940080570422) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 1004423676739420234) (lf 7315742795) (lf 7315742795))) (node (node (lf 1138699) (lf 3162451) (lf 7231952437086679138354) (lf 1138699)) (node (lf 1433647) (lf 8264925057125391384604) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 8265123242996786741326) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 1044909887320129544) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 3416479) (lf 9003056044246666379320) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1080966172666970152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 1004411577950584844) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956185273) (lf 1098953083654602760) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361547) (lf 1008916277358231568) (lf 8560235117180634153034) (lf 10537361547)) (node (lf 35738221977645) (lf 119852807749676) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892581) (lf 97863783407666) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 8560199054298754662412) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 7231970444888118886438) (lf 4630683653)) (node (lf 319523) (lf 963880281621315608) (lf 319523) (lf 319523)) (node (lf 58829174300683) (lf 9298276008120105762874) (lf 58829174300683) (lf 58829174300683)) (node (lf 110016824881924623630630956) (lf 7248535632) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 8560172053591711318066) (lf 7453250302387237781643)) (node (lf 16107552912) (lf 927851484870721564) (lf 16107552912) (lf 16107552912)) (node (lf 16309248211) (lf 9150593986731289870426) (lf 16309248211) (lf 16309248211)) (node (lf 16980549875) (lf 9002776794681489833992) (lf 16980549875) (lf 16980549875))) (node (node (lf 83417800140907063963435012) (lf 98960543219752) (lf 909830486070214716) (lf 83417800140907063963435012)) (node (lf 66524816023605) (lf 136352864600104) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869853) (lf 103358321360916) (lf 6241869853) (lf 6241869853)) (node (lf 16980599003) (lf 747674511205515276) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129237020685) (lf 702645107438092312) (lf 1099005860212703312) (lf 51129237020685)) (node (lf 103916332548252) (lf 1008923970718318636) (lf 103916332548252) (lf 103916332548252)) (node (lf 7852564549) (lf 1099000916973879352) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 801731996492808212) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208302727) (lf 3359035) (lf 801734197529428010) (lf 11208302727)) (node (lf 126456052433063) (lf 9150566928849641881624) (lf 126456052433063) (lf 126456052433063)) (node (lf 5033730061) (lf 1117012562409111616) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 127550328922200) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973575) (lf 3211625) (lf 1044932977333436466) (lf 1140973575)) (node (lf 1482805) (lf 9150593952646429409308) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 122604673466376) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 828737105475076104) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 7895891089861657165840) (lf 9003002003250161090620) (lf 14429642899)) (node (lf 136351858475160) (lf 1135030259721961512) (lf 136351858475160) (lf 136351858475160)) (node (lf 1135030266232520860) (lf 14966161428) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658419804) (lf 7231952416195958210572) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084556) (lf 927825091356852248) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 819754092523339828) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 107758515519556) (lf 15638257863) (lf 15638257863)) (node (lf 3285391) (lf 97861903990804) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061028098481635332) (lf 3227973) (lf 8560136020396645777450) (lf 9740061028098481635332)) (node (lf 102816082649227) (lf 1116978477548240924) (lf 102816082649227) (lf 102816082649227)) (node (lf 61028331806791) (lf 1117010368754810966) (lf 61028331806791) (lf 61028331806791)) (node (lf 1990771) (lf 6567671468958578475016) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3178869) (lf 9002893914660080746552) (lf 1187857)) (node (lf 16443187381) (lf 1008901980485435432) (lf 16443187381) (lf 16443187381)) (node (lf 53332287348761) (lf 1004423672310235144) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077785) (lf 891787498379329544) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210760) (lf 109960826814480) (lf 1098986069003206724) (lf 84628054252200188107210760)) (node (lf 7010609527555859234970) (lf 1135006070465789996) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537184) (lf 1044926379995160614) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609204125884) (lf 8560136003903971360780) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319063) (lf 1080947480969183256) (lf 1319063) (lf 1319063)) (node (lf 56630687948871) (lf 8043744285419708792884) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757368004648) (lf 122608834707526) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293461) (lf 909834881834975252) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 7453250308979743342630) (lf 1138823)) (node (lf 4362346521) (lf 837753097870065688) (lf 4362346521) (lf 4362346521)) (node (lf 128106595147913) (lf 1116994970222854202) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 122609103372362) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3293523) (lf 9002839868166017318962) (lf 2885804043)) (node (lf 11745452199) (lf 9150404801462079504412) (lf 11745452199) (lf 11745452199)) (node (lf 6510223377) (lf 8855446074954330406990) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867109) (lf 6936723444023752441864) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 3359103) (lf 882808886426894396) (lf 5570207763)) (node (lf 35737953558581) (lf 113254932676648) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 76972190007308) (lf 138003407855819) (lf 138003407855819)) (node (lf 1121531563521933496) (lf 828739301008375820) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698111123) (lf 7896134284241535614992) (lf 990902975944425546) (lf 14698111123)) (node (lf 68723839311917) (lf 138546787123244) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925351) (lf 882806688410271800) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 990868890010124300) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1155205) (lf 3195187) (lf 8560136018197622521894) (lf 1155205)) (node (lf 1867956) (lf 1117002668952191000) (lf 1867956) (lf 1867956)) (node (lf 129207314768011) (lf 123158724870208) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211023) (lf 115455096979538) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946296333) (lf 3408225) (lf 909824986633027634) (lf 1946296333)) (node (lf 92487031301390908245950482) (lf 1080973872201596956) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 9298276029010826690656) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 801715505831755784) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182836931262867980292) (lf 138546787147820) (lf 1044938474622943292) (lf 10182836931262867980292)) (node (lf 35737953443865) (lf 1080977167783411752) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 122608700391444) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 7231889365801174908940) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 900805697581842456) (lf 134148204101720) (lf 85837127663781805736280084)) (node (lf 138551150149788) (lf 1080983764853276716) (lf 138551150149788) (lf 138551150149788)) (node (lf 16443547845) (lf 103360469008444) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 828755793682972692) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208417415) (lf 3178813) (lf 828755795293700138) (lf 11208417415)) (node (lf 31338833174537) (lf 9298167903037351002136) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241787973) (lf 1117024657037197376) (lf 6241787973) (lf 6241787973)) (node (lf 62129856946281) (lf 134148203995224) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301723143) (lf 3178861) (lf 846777890384609336) (lf 5301723143)) (node (lf 64324987412501) (lf 95660598984744) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 846751503112175624) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 846751502105542664) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026202252887867526) (lf 702640709660016656) (lf 891820483728162884) (lf 7896026202252887867526)) (node (lf 67624059232307) (lf 95661806960684) (lf 67624059232307) (lf 67624059232307)) (node (lf 778327) (lf 1004400584578973734) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 828739303156154380) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990895282853224588) (lf 1080947480969150488) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 680003) (lf 109963242897460) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 107758515585092) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 882806686598234132) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110510650499207) (lf 3162439) (lf 7748515309948968140842) (lf 110510650499207)) (node (lf 128655344124075) (lf 819740897712635932) (lf 128655344124075) (lf 128655344124075)) (node (lf 100949364644900102929465358) (lf 1117012567778066522) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7852679219) (lf 7453115184498247565320) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 3309941) (lf 891813888537444408) (lf 44531361882121)) (node (lf 31339772796967) (lf 109963242799144) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549291054346977304) (lf 122604674187272) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 66527500640313) (lf 8560199052099731406856) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 828750302635278472) (lf 1116971880478507024) (lf 1098986069003272260) (lf 828750302635278472)) (node (lf 9224227823600260169882) (lf 1080963973643681836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709958095008) (lf 1099000915765919782) (lf 123709958095008) (lf 123709958095008)) (node (lf 1007735) (lf 882782498147827724) (lf 1007735) (lf 1007735))) (node (node (lf 1269911) (lf 900815593186639896) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 927841584031465526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 122608834773062) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490073) (lf 107759387836436) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 286725) (lf 3359007) (lf 127550328799252) (lf 286725)) (node (lf 1564823) (lf 7600869289869380583448) (lf 1564823) (lf 1564823)) (node (lf 127008023060679) (lf 1008916279908368438) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465828) (lf 1098987168514957382) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 110511187435657) (lf 3244363) (lf 891806190077001770) (lf 110511187435657)) (node (lf 59927477723179) (lf 963856087935975452) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071978770998051014) (lf 1117024662405972080) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 9002641686692668473352) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512712200) (lf 3449251) (lf 1044936275599687736) (lf 10035389081661512712200)) (node (lf 135802102669491) (lf 109963377033256) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 860278797688422412) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955257345633878072) (lf 1098953083654373384) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101165808427144) (lf 9150404794865009737744) (lf 8560199086184591867974) (lf 101165808427144)) (node (lf 68723839311931) (lf 1008908577555300396) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 860290894866645042) (lf 942181) (lf 942181)) (node (lf 909407) (lf 882782500026875916) (lf 909407) (lf 909407)))) (node (node (node (lf 873778601320824964) (lf 3326251) (lf 6936777503711955402790) (lf 873778601320824964)) (node (lf 10805813401) (lf 963853888912883736) (lf 10805813401) (lf 10805813401)) (node (lf 1044945627757707400) (lf 1117002671233892410) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 6376063056) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3490135) (lf 7748479285549995622450) (lf 11476770955)) (node (lf 16040452239) (lf 9150422815860589019164) (lf 16040452239) (lf 16040452239)) (node (lf 12470512453668972421186) (lf 8855419057754612645974) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250681396) (lf 7231889363602151653384) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12013756563) (lf 109961363611672) (lf 9002893916859104002108) (lf 12013756563)) (node (lf 35737953558553) (lf 136347495432232) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 76973062479884) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615723) (lf 76971719688204) (lf 8389615723) (lf 8389615723))) (node (node (lf 1286173) (lf 8043744265628499492880) (lf 120952453791824) (lf 1286173)) (node (lf 68723570745373) (lf 131954818023468) (lf 68723570745373) (lf 68723570745373)) (node (lf 1089999768121016514) (lf 101161445752888) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105473) (lf 1044912086343942156) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 882796793678037030) (lf 2617319431)) (node (lf 30239724216359) (lf 8855364980474223640600) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 981897974504865856) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110620845065368920025317422) (lf 1044957723190165586) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 702640716170477700) (lf 3539297) (lf 97863783284786) (lf 702640716170477700)) (node (lf 133602810945683) (lf 9150512887853136592924) (lf 133602810945683) (lf 133602810945683)) (node (lf 134155184259268) (lf 122608700391487) (lf 134155184259268) (lf 134155184259268)) (node (lf 16980549861) (lf 7231952413996934955016) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691175955) (lf 1008923977362178134) (lf 945859283089244220) (lf 3691175955)) (node (lf 101717107974297) (lf 1135024762163740712) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980353243) (lf 115455096930324) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084845) (lf 6936777489418304241676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230797) (lf 9297861658262689251352) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 1117024657037197356) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 103361341284412) (lf 7986815079) (lf 7986815079)) (node (lf 17248952545) (lf 945849385739436052) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 22541666164743) (lf 3440961) (lf 7231970447087142141994) (lf 22541666164743)) (node (lf 10920940896786378440712) (lf 810733698323644444) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315529741) (lf 1008919579651211342) (lf 7315529741) (lf 7315529741)) (node (lf 13577312605488510992464) (lf 1098999263142862940) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892722831) (lf 3375473) (lf 7305793459875714990136) (lf 13892722831)) (node (lf 12416622771) (lf 13422133288) (lf 12416622771) (lf 12416622771)) (node (lf 135804116066455) (lf 909801897895477256) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 9002857859474782650376) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 109960826781712) (lf 909834884116725828) (lf 31337759285257)) (node (lf 94905178124557991190806554) (lf 819754091852234796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827023) (lf 1004410480183771174) (lf 1827023) (lf 1827023)) (node (lf 141304224522429) (lf 7231970430594467725324) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 221207) (lf 819738698689380376) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 963880283500363828) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 1044957722250641476) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375377) (lf 882808885621522452) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 548875) (lf 3490079) (lf 120953527566356) (lf 548875)) (node (lf 8191210140627507527822) (lf 9150395792063801491480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 9150512902146787754038) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1117024664621449416) (lf 1004418179181199434) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 900803497552822404) (lf 3490127) (lf 93465736773674) (lf 900803497552822404)) (node (lf 1351139265865949226) (lf 1116978477548273692) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 6510223439) (lf 8265105228598277226574) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 846751500763037704) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 3219847) (lf 101162318233656) (lf 10805715085)) (node (lf 135801968320663) (lf 102258876825640) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 882782497342480396) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141303956283625) (lf 990866692060708872) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959644179) (lf 1116971880478670864) (lf 990902974870585418) (lf 3959644179)) (node (lf 33539064438813) (lf 13422297132) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 97862910869554) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 891789699281633292) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 828753596270444582) (lf 4630585349)) (node (lf 15100813465) (lf 1116976278525181976) (lf 15100813465) (lf 15100813465)) (node (lf 6107553867) (lf 9150566947541339553850) (lf 6107553867) (lf 6107553867)) (node (lf 68727060930605) (lf 127550328922192) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 3293529) (lf 882803388868755506) (lf 11476885643)) (node (lf 1425552) (lf 1080949679992602652) (lf 1425552) (lf 1425552)) (node (lf 14698602707) (lf 9150593984532266614870) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028083) (lf 8117333079141820743688) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29139004465171) (lf 85764860043292) (lf 9002902924058358759484) (lf 29139004465171)) (node (lf 66524279136281) (lf 119860189937704) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 122606686879764) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 6936723446222775697420) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143888187405) (lf 9298122862643030704144) (lf 1044956066809086032) (lf 18143888187405)) (node (lf 139100906021045) (lf 1080977167783411756) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047258181) (lf 122607895248952) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 1044912086612508684) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 91266713518118) (lf 4765048839)) (node (lf 100617059360903) (lf 8855401009271242670104) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436432397) (lf 981902372551442496) (lf 5436432397) (lf 5436432397)) (node (lf 16175194287) (lf 1099000918718709842) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771370446980) (lf 3309923) (lf 945853785531105330) (lf 85771370446980)) (node (lf 1089971177462849682) (lf 9150566931048665137180) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134155184259268) (lf 12818677855) (lf 134155184259268) (lf 134155184259268)) (node (lf 9298276040563618513076) (lf 7748461248061741924360) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282175639) (lf 6715299469142098378768) (lf 1098981670956761148) (lf 12282175639)) (node (lf 101717040857240) (lf 1135026961187029032) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101304989) (lf 127550328922132) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366109) (lf 801717705391882252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719763613) (lf 837753097467265048) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806492703664705601592) (lf 1008916279371497518) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 846774590507466772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 7748479281151949111338) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 981870486713860124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315628045) (lf 981902379933450326) (lf 7315628045) (lf 7315628045)) (node (lf 16175194345) (lf 134148204101727) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 3482023) (lf 8117450199120411656248) (lf 13892706439)) (node (lf 16443154611) (lf 131948911886376) (lf 16443154611) (lf 16443154611)) (node (lf 1108007568553853078) (lf 1004418174752014344) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393833) (lf 8560172030501967134728) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84626873552489231146975240) (lf 1080943082922639376) (lf 990899676335702084) (lf 84626873552489231146975240)) (node (lf 138001394393259) (lf 981883680853491756) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555800609) (lf 1004418176765280294) (lf 53332555800609) (lf 53332555800609)) (node (lf 9445872513900345000124) (lf 7748479264659274694668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778263) (lf 927825091356885016) (lf 778263) (lf 778263)) (node (lf 15369543813) (lf 7896134304032744914996) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642281) (lf 1099000917779185732) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178773) (lf 990895278289027092) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 6789167522324991524902) (lf 1138821)) (node (lf 4362346525) (lf 7600878297068635340824) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 109963645550650) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1044946171204460618) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3195219) (lf 828760193340211250) (lf 1812045835)) (node (lf 61026049777679) (lf 6862999529118679597084) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412305) (lf 8855419053356566134862) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 74774038609928) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 3441021) (lf 1098979471933669432) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 1116994970222805032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 76972189941772) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284712) (lf 747674506507747340) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550643867) (lf 1080973871396290576) (lf 1044946171204403274) (lf 12550643867)) (node (lf 35738221977629) (lf 123151745286188) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 122607492759602) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 909804097791148044) (lf 2056431) (lf 2056431)))) (node (node (node (lf 9463472261) (lf 3506479) (lf 7305757421183091310630) (lf 9463472261)) (node (lf 352291) (lf 981894680130830360) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 113263120072768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 14966161488) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3539291) (lf 882803390747803698) (lf 1155085)) (node (lf 1966224) (lf 963880281889751068) (lf 1966224) (lf 1966224)) (node (lf 14698569875) (lf 9298276025712291807322) (lf 14698569875) (lf 14698569875)) (node (lf 139104664576181) (lf 6789203534629336137736) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182728842672787832836) (lf 123151745310760) (lf 9002920938456868274236) (lf 10182728842672787832836)) (node (lf 31339638497305) (lf 138551887888424) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718605853) (lf 105015977410580) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 6567806579146423091212) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569877) (lf 702645107706527768) (lf 134148204101712) (lf 51131384569877)) (node (lf 138551150198964) (lf 1080981565829988396) (lf 138551150198964) (lf 138551150198964)) (node (lf 16443580645) (lf 882808887433527356) (lf 16443580645) (lf 16443580645)) (node (lf 8657969249) (lf 846767993437601812) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355786375) (lf 3391803) (lf 6936804527508742930474) (lf 13355786375)) (node (lf 126455515504774) (lf 9298140881439586730008) (lf 126455515504774) (lf 126455515504774)) (node (lf 7315628107) (lf 1080987063388209216) (lf 7315628107) (lf 7315628107)) (node (lf 16040911023) (lf 127558314950744) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154255887) (lf 3260777) (lf 1098976173398786098) (lf 3154255887)) (node (lf 31339638579221) (lf 9298167905236374257692) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426915254343) (lf 1004393985495842824) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986667575) (lf 9002839845076273135624) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 8264825971336519286800) (lf 1044938474891575356) (lf 12282159239)) (node (lf 136351858458776) (lf 1117024657037197352) (lf 136351858458776) (lf 136351858458776)) (node (lf 1826911) (lf 134148203995156) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 7305739392490930634764) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282853224602) (lf 963853888912687128) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 565315) (lf 9150404814656219037748) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 122608700489796) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 1044932977064558612) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740061028098951421958) (lf 3260741) (lf 7305793452179133595690) (lf 9740061028098951421958)) (node (lf 129205167055019) (lf 1134992876326158364) (lf 129205167055019) (lf 129205167055019)) (node (lf 61028197556295) (lf 1135024767264325718) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 6789032397843495747592) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361898509) (lf 3195253) (lf 891813886658396216) (lf 44531361898509)) (node (lf 16443220149) (lf 1116988373152940072) (lf 16443220149) (lf 16443220149)) (node (lf 66526426882073) (lf 1044909887320743944) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077753) (lf 891787500258377736) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107194376) (lf 927820693310373904) (lf 945863681135755332) (lf 84628054252200188107194376)) (node (lf 9224227824150620029098) (lf 100059853537324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 105014501408806) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056887) (lf 846753703007846412) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 1116976278525018136) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 8265105214304626065460) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 945864779774967878) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 107757508788244) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 765703201487142950) (lf 1204359)) (node (lf 6509830169) (lf 8264979098121896673304) (lf 6509830169) (lf 6509830169)) (node (lf 128106595131529) (lf 1135009369000771642) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250187) (lf 1098989367538212938) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3342675) (lf 7231970451485188653106) (lf 2885902347)) (node (lf 11745452175) (lf 837755296893321244) (lf 11745452175) (lf 11745452175)) (node (lf 7583965201) (lf 9150593980134220103758) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 7231871349203642138632) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422773267) (lf 3383707) (lf 882808886963765308) (lf 3422773267)) (node (lf 31339772813353) (lf 117653516058664) (lf 31339772813353) (lf 31339772813353)) (node (lf 120410684874907) (lf 122604942458892) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315186360) (lf 846753699786293260) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 8043708236831480463376) (lf 1044946171472969802) (lf 12550627467)) (node (lf 68723839311901) (lf 113263120072748) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 1004410481391730744) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 1044912086343876620) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221601413) (lf 3227955) (lf 846767996659007526) (lf 13221601413)) (node (lf 1867908) (lf 1135017067461705752) (lf 1867908) (lf 1867908)) (node (lf 1053962173398212802) (lf 131954818023488) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584210991) (lf 122609640079442) (lf 7584210991) (lf 7584210991))) (node (node (lf 3020038157) (lf 3440993) (lf 945853783786258482) (lf 3020038157)) (node (lf 92487031319405306755432466) (lf 1117002669220626460) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832787653) (lf 9298276037806919712880) (lf 14832787653) (lf 14832787653)) (node (lf 139104933028021) (lf 7748434226463977652232) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182836931263069331460) (lf 117661166649379) (lf 103361341423676) (lf 10182836931263069331460)) (node (lf 66524816023593) (lf 1117005965339246632) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389369885) (lf 122608834625556) (lf 8389369885) (lf 8389369885)) (node (lf 16846250171) (lf 7305676342096147333132) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 7895909108658213191704) (lf 1044956067077619804) (lf 85837127663781805736280076)) (node (lf 532543) (lf 1135026961187029036) (lf 532543) (lf 532543)) (node (lf 2007269) (lf 1004418178241675324) (lf 2007269) (lf 2007269)) (node (lf 17249050865) (lf 846770192460890132) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355901063) (lf 3326269) (lf 828755795830571050) (lf 13355901063)) (node (lf 57728185999399) (lf 9150666008041444212760) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315529797) (lf 1135039055815114816) (lf 7315529797) (lf 7315529797)) (node (lf 70926084186217) (lf 134155384815704) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301985295) (lf 3244397) (lf 7748479288848530505784) (lf 5301985295)) (node (lf 64325255864341) (lf 98959536521256) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 1004406080123928584) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 7748479262460251439112) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 900805697044971536) (lf 891820485607211076) (lf 1253401)) (node (lf 33539064422427) (lf 109962840096812) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 1004403883113906214) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 8117396131735627300876) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 1116976278524985368) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 1008905279020466228) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 122608700555332) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 101160438923284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110511187370119) (lf 3211591) (lf 8117450191423830261802) (lf 110511187370119)) (node (lf 128654538793098) (lf 837755296490553372) (lf 128654538793098) (lf 128654538793098)) (node (lf 100949364644900102929432590) (lf 1135026966287581274) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896979) (lf 630578719991365640) (lf 7986896979) (lf 7986896979))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 909828285167910968) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 1008905279020367912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248486510616) (lf 1098953083654496264) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 113643749955258445950943288) (lf 909801898767892488) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87971199107208) (lf 810727102059282448) (lf 990899677409542212) (lf 87971199107208)) (node (lf 1548349) (lf 1116992771199516716) (lf 1548349) (lf 1548349)) (node (lf 1153045214564941984) (lf 1004410480452206634) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007727) (lf 7748515293456293724172) (lf 1007727) (lf 1007727))) (node (node (lf 1269903) (lf 9150368770466037219352) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 1008906378532094006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388489) (lf 1004423676470984774) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375389) (lf 1098986069003108372) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 548869) (lf 3408159) (lf 7248412692) (lf 548869)) (node (lf 1826967) (lf 7896017195049270280216) (lf 1826967) (lf 1826967)) (node (lf 118210990497927) (lf 1117002670965456950) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110461640) (lf 1099000917913403462) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 684626317392527492) (lf 3359055) (lf 8560181056392919564330) (lf 684626317392527492)) (node (lf 59926403964941) (lf 981870486713892892) (lf 59926403964941) (lf 59926403964941)) (node (lf 999912930287337614) (lf 1135039060915486832) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 747672307484491784) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956877) (lf 3506553) (lf 101162318168120) (lf 9731956877)) (node (lf 101717107859607) (lf 1008906378532012072) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 1004393985764278284) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775554793) (lf 945830695786921992) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 109960826978320) (lf 1044943972181082182) (lf 1269787)) (node (lf 33539064504365) (lf 1080966172666970156) (lf 33539064504365) (lf 33539064504365)) (node (lf 942183) (lf 882803389875388466) (lf 942183) (lf 942183)) (node (lf 115457138689183988937637950) (lf 9002893890470824935436) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3375405) (lf 6936804525309719674918) (lf 1089541)) (node (lf 10805813393) (lf 981868287690801176) (lf 10805813393) (lf 10805813393)) (node (lf 127556839325832) (lf 1135017069743407162) (lf 127556839325832) (lf 127556839325832)) (node (lf 7584194667) (lf 14965997648) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624254603) (lf 3178841) (lf 846774592386596914) (lf 13624254603)) (node (lf 131403384971407) (lf 9297996768450533867548) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470404365078690807826) (lf 9150566962934502342742) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724918087124272316468) (lf 7305676339897124077576) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 891816085681651772) (lf 14161240211)) (node (lf 66524816023607) (lf 138546787123240) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 122604942622732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 1044912086343385100) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537051025429) (lf 8265105194513416765456) (lf 127550328864848) (lf 33537051025429)) (node (lf 95509714830349899919687708) (lf 136352864600108) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1876069) (lf 122607895183416) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 76973062422540) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4764803079) (lf 3359031) (lf 891803992932794406) (lf 4764803079)) (node (lf 56628540153895) (lf 9150512885654113337368) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436432453) (lf 1008919572671742016) (lf 5436432453) (lf 5436432453)) (node (lf 16175194347) (lf 115455969452114) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 3162467) (lf 1098976173398556722) (lf 702640716170477700)) (node (lf 133603213631667) (lf 8043744272225569259548) (lf 133603213631667) (lf 133603213631667)) (node (lf 14765670596) (lf 107764958093380) (lf 14765670596) (lf 14765670596)) (node (lf 139104664461493) (lf 7305739390291907379208) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838921751) (lf 1008926176385433690) (lf 990895278289256508) (lf 5838921751)) (node (lf 136901614297269) (lf 1008926169741606952) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 122609640030228) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084797) (lf 7231925394598193938444) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121508719730843) (lf 83565836828696) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 1135039055815114796) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 103361341546556) (lf 7047274567) (lf 7047274567)) (node (lf 1157563659344281824) (lf 990885382684229652) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 13745036271621) (lf 3473729) (lf 7305757423382114566186) (lf 13745036271621)) (node (lf 1333122668064743432) (lf 85766202261532) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 7315628101) (lf 1080977173689270350) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132323242064) (lf 127550597431391) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745222795) (lf 3408241) (lf 7453367412465659838520) (lf 11745222795)) (node (lf 134702591025331) (lf 113254932512808) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951430) (lf 1004413776705437704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 7453367386077380771848) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 927820693310341136) (lf 9002920942854914785348) (lf 48929945329673)) (node (lf 103916399648939) (lf 837768490630152236) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843297) (lf 1004411579695415334) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 7305757406889440149516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 221199) (lf 837753097467297816) (lf 221199) (lf 221199)) (node (lf 1459221259480481796) (lf 1008916279774150708) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500754985) (lf 107759388057668) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457297) (lf 891816085010481172) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 286739) (lf 3522847) (lf 127550597431316) (lf 286739)) (node (lf 1318945) (lf 9297969744653746339864) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 8265123229802647207990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 111057050468426) (lf 1925227) (lf 1925227))) (node (node (lf 900803498022609030) (lf 3539279) (lf 1044928579018358826) (lf 900803498022609030)) (node (lf 11068532865973856059404) (lf 1134992876326191132) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7583965263) (lf 8855401038958056620110) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 882780298318872584) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 3375485) (lf 990893080339775544) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 109963645501480) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 882782499154460684) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956283577) (lf 9003001974662858768392) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107389979) (lf 927851484065415184) (lf 1044946171204337738) (lf 6107389979)) (node (lf 68723570860077) (lf 113254932676652) (lf 68723570860077) (lf 68723570860077)) (node (lf 942115) (lf 122607492530226) (lf 942115) (lf 942115)) (node (lf 2105567) (lf 909804095912099852) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 828753596807315494) (lf 1409392645)) (node (lf 15100813457) (lf 1134990677303099416) (lf 15100813457) (lf 15100813457)) (node (lf 58829979639883) (lf 8855446063959214129210) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194605) (lf 127558314950736) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 3342681) (lf 882803389405626418) (lf 13624369291)) (node (lf 1966254) (lf 1116978477548437532) (lf 1966254) (lf 1966254)) (node (lf 16309215443) (lf 9298167937122211463254) (lf 16309215443) (lf 16309215443)) (node (lf 16712114419) (lf 8560054936911655288840) (lf 16712114419) (lf 16712114419))) (node (node (lf 29139004497941) (lf 85766403620892) (lf 8117477222917199183932) (lf 29139004497941)) (node (lf 35737953542185) (lf 123158724870184) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555816989) (lf 122607492284436) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 7231871351402665394188) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537319477269) (lf 8855446040869469945872) (lf 120953527566416) (lf 33537319477269)) (node (lf 139100906021021) (lf 1117005965339246636) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852630117) (lf 101162318291000) (lf 7852630117) (lf 7852630117)) (node (lf 8658034801) (lf 1098955282677858316) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597689991) (lf 3522871) (lf 1098969576328790054) (lf 9597689991)) (node (lf 127005875364007) (lf 9150548914451132366872) (lf 127005875364007) (lf 127005875364007)) (node (lf 6241738821) (lf 1080981565829988416) (lf 6241738821) (lf 6241738821)) (node (lf 16040943823) (lf 120952655151192) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771571798148) (lf 3342691) (lf 97863783350322) (lf 85771571798148)) (node (lf 1089973376486105234) (lf 9298140883638609985564) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16376365252) (lf 630578720997998600) (lf 16376365252) (lf 16376365252)) (node (lf 2023543) (lf 828737104132898824) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 684626312492679184) (lf 8560280145480326545468) (lf 14429659287)) (node (lf 136351858475188) (lf 1080987063388209192) (lf 136351858475188) (lf 136351858475188)) (node (lf 139103322218653) (lf 127558314950676) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366077) (lf 801717706734059532) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121508719730829) (lf 83567179005976) (lf 121508719730829) (lf 121508719730829)) (node (lf 96718788228421268288241696) (lf 1080973873409556526) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 882803388063301652) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 3178821) (lf 846770194340085802) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 1008892084880736284) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 1008923977697722454) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 134155384815724) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892968591) (lf 3506545) (lf 8560172056890246201400) (lf 13892968591)) (node (lf 12685090997) (lf 136347495268392) (lf 12685090997) (lf 12685090997)) (node (lf 9076798001593970114710) (lf 74773166751752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 882780301003620360) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84628054252200188107210772) (lf 1116971880478474256) (lf 1044942872669454404) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 1008905279020367916) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537232) (lf 122606687289382) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1153060609606779068) (lf 846753701665669132) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614215221262) (lf 963853888912719896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 8265069185507607035956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860044900) (lf 1004413780866187334) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195157) (lf 1044938474622779412) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3260711) (lf 7231889380094826070054) (lf 1204357)) (node (lf 6509830173) (lf 8264961083723387158552) (lf 6509830173) (lf 6509830173)) (node (lf 128106595147973) (lf 1008908577555349562) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 1044957722653294666) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3227987) (lf 8560118010396182773810) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 810733699129049116) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434513) (lf 9150566958536455831630) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 6272640657369000624136) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 3506557) (lf 7305793462074738245692) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 1135009369000722472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 122604942393356) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812360888) (lf 765688905285664780) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698127515) (lf 1117002668415320080) (lf 1098989367538155594) (lf 14698127515)) (node (lf 68723839311925) (lf 131948912050220) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 1099000916571226162) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 9002920912068589207564) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1122437) (lf 3522863) (lf 846767994779959334) (lf 1122437)) (node (lf 417827) (lf 1008916277895102488) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 117661166649408) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211051) (lf 134148203995216) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944059559947) (lf 3318163) (lf 9002893911361545863218) (lf 15944059559947)) (node (lf 1466419) (lf 981894680399265820) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 9150666047623862812768) (lf 16309182611) (lf 16309182611)) (node (lf 16443662517) (lf 6936777487219280986120) (lf 16443662517) (lf 16443662517))) (node (node (lf 10182836931263069331474) (lf 4295327779) (lf 103359999246396) (lf 10182836931263069331474)) (node (lf 66524279119913) (lf 963883575726948392) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389402717) (lf 103360468844564) (lf 8389402717) (lf 8389402717)) (node (lf 16846315739) (lf 6789167508031340363788) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569869) (lf 6641530511643681980440) (lf 120953527566424) (lf 51131384569869)) (node (lf 1135011022429913244) (lf 1117010363385823276) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 15638241477) (lf 1004410481660166204) (lf 15638241477) (lf 15638241477)) (node (lf 8657969217) (lf 882796790993436692) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 7231952432688632627242) (lf 11208351879)) (node (lf 126456052375686) (lf 8855446045267516456984) (lf 126456052375686) (lf 126456052375686)) (node (lf 6241738765) (lf 1117015860944044096) (lf 6241738765) (lf 6241738765)) (node (lf 16040714415) (lf 7248535640) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301739535) (lf 3309929) (lf 7231970454783723536440) (lf 5301739535)) (node (lf 33538661834773) (lf 9150666010240467468316) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106488855) (lf 1004400582565707784) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130803) (lf 7231970428395444469768) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 9150269686876188377104) (lf 9003056046445689634876) (lf 14429642887)) (node (lf 1531963) (lf 1135039055815114792) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 134155384815636) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 7453313345080875483148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 981868287690604568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 837768491032854580) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 945863680263340100) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 97863783038996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740061028098951421956) (lf 3293509) (lf 7453367404769078444074) (lf 9740061028098951421956)) (node (lf 129205167022219) (lf 783712100156801052) (lf 129205167022219) (lf 129205167022219)) (node (lf 43435743043599) (lf 1008926176720978010) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 6936606350433440595976) (lf 8255348851) (lf 8255348851))) (node (node (lf 44531361898505) (lf 3228021) (lf 891813887195267128) (lf 44531361898505)) (node (lf 1098981675520925874) (lf 819754091852234792) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526963769369) (lf 1044957718224109576) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528305946681) (lf 909801896888844296) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 101715094462601) (lf 1008885487811002384) (lf 990899676335767620) (lf 101715094462601)) (node (lf 9224227824150620029082) (lf 109963377033260) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471083827036192) (lf 91266713640998) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056879) (lf 9002857861673805905932) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 1134990677302935576) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 8855446060660679245876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404873) (lf 1004418178912763974) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375385) (lf 990899676335603732) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 8117333095634495160358) (lf 1597575)) (node (lf 4362346513) (lf 9150422813661565763608) (lf 4362346513) (lf 4362346513)) (node (lf 127556839325892) (lf 981894682412531770) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846250155) (lf 1099000918181838922) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3359063) (lf 7305757427780161077298) (lf 5033517067)) (node (lf 16040452267) (lf 900822190524940316) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192721) (lf 9298167932724164952142) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528306044981) (lf 747672310303211528) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5570453523) (lf 3408255) (lf 8117450201319434911804) (lf 5570453523)) (node (lf 31339772813337) (lf 119852807749672) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675210) (lf 990868890211549196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410180968632) (lf 882782497342128140) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698111115) (lf 8265069165716397735952) (lf 9003056054142271029322) (lf 14698111115)) (node (lf 33538661785629) (lf 117661166649388) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892547) (lf 1004411580903374904) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 76973062357004) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1613957) (lf 3277107) (lf 9002857875967457067046) (lf 1613957)) (node (lf 15302295684) (lf 7896134288639582126104) (lf 15302295684) (lf 15302295684)) (node (lf 981897982089117834) (lf 136352864600128) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960527) (lf 990907373118521426) (lf 7449960527) (lf 7449960527))) (node (node (lf 3020136461) (lf 3473761) (lf 97862441107506) (lf 3020136461)) (node (lf 102816619602099) (lf 1135017067730141212) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482323) (lf 122604673818632) (lf 16443482323) (lf 16443482323)) (node (lf 16712114405) (lf 801715507710803976) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 131954818023459) (lf 1098981670956695612) (lf 1237015)) (node (lf 66524816023577) (lf 1008923970718318632) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305051) (lf 122609103093780) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 765688907835981836) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663780156267462668) (lf 8043483061248158040088) (lf 1099005860212736104) (lf 85837127663780156267462668)) (node (lf 516155) (lf 1080987063388209196) (lf 516155) (lf 516155)) (node (lf 1876165) (lf 103360469073980) (lf 1876165) (lf 1876165)) (node (lf 17249050849) (lf 882798990016725012) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 8560118005998136262698) (lf 13356032135)) (node (lf 57727112241161) (lf 9298239960631389061144) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436383245) (lf 1135043453861691456) (lf 5436383245) (lf 5436383245)) (node (lf 62129722695761) (lf 1044957723861254236) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731956875) (lf 3260781) (lf 846777890921480248) (lf 9731956875)) (node (lf 64325524299797) (lf 100059182366760) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038389123694614) (lf 882780300131205128) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880279) (lf 8117414143935113560072) (lf 16577880279) (lf 16577880279))) (node (node (lf 13745439023113) (lf 7895909104260166680592) (lf 909834882237677636) (lf 13745439023113)) (node (lf 67623924949035) (lf 1008901980485435436) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843423) (lf 1004406082137194534) (lf 1843423) (lf 1843423)) (node (lf 139105067049149) (lf 8560117989505461846028) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270359) (lf 1134990677302902808) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1116991671687970868) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 990899676537126980) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 1044936275599491092) (lf 3260681) (lf 3260681)))) (node (node (node (lf 84122371432581) (lf 3260743) (lf 8560172049193664806954) (lf 84122371432581)) (node (lf 128655344099466) (lf 85766202294300) (lf 128655344099466) (lf 128655344099466)) (node (lf 131405532717255) (lf 1080987069293920352) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 630578720528236552) (lf 8255332435) (lf 8255332435))) (node (node (lf 82209907356971112272592904) (lf 3375481) (lf 909828287046959160) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 1080962874132037672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248956297240) (lf 1099000913752653832) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 113643749955258445950812216) (lf 9002920909869565952008) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 101165808427158) (lf 7600869285471334072336) (lf 1044942872938086468) (lf 101165808427158)) (node (lf 35738222026805) (lf 1135007169977434156) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 93464864358442) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1007711) (lf 882782498684698636) (lf 1007711) (lf 1007711))) (node (node (lf 1564827) (lf 6715425574329711493144) (lf 1564827) (lf 1564827)) (node (lf 118211393167559) (lf 1116992771199598646) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899593) (lf 1044943972181205062) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391773) (lf 1044946171204288532) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p34960 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c3dc85728afb152c2be5305a5ea19c2964d305259227441928b04a5930cec964530594422fe41948b18a607053c9735301806e4b4c2c9823ca5ff17548f6801304ad4bf60cf80df0419200e4368802a5bf088c96f52fb8e6a0dd297cc27506e915de2ab8576a5ef175430452f58c92191c2d252f3917a240e4828902a5e34bc497989cf064e272a979c33f065a2c0a978c34106560cf450852ef8baa1812976c2a30cda0aba7cbc45108d63e5a949c5bf25254bae41c886ea5d31e2c3c98768a5b70f540198139252e0f9a585cb0b25b52e265c48aaf154a0e0454652e78ac61b8c20284eca5cb08b40bf52e3947601ac4cb52e1945a287c1c089f4a5bf155c3dc857324a24752966c3e10c4216925c4d2cd17320e0c5c44377878a0dda96ec03700a6021a5ffc22d0af9209642f882496172ffc19d832516152ffe592832917fd4b6e50c89dd064628b296cc01d010d4b5e168802504e606741bc52d58f1a1dba969c05304ad4b462ee85d90f450aee11b82baa59f08940bd52cd871a0e6460d52cb8e6a0dda920c7bd24814b26509832314414b1e2e380470be601cc46bc8d70fc322dc3f052c58456060a961c315029a055404652c18baa094a95fc0d505310de61e28378a57b0f1439a8378a5771884058827ea5731e9c34e8756a56f16f41768240a56b16b42f952b38c2a185c8b252b18caa19442d252af89a613f27c8c235012e09ba2c0c7c50b013d6e27a84f319013c96792816b02ce3c6a792cf5b02ca3c925efcbdf1f223e042288faa9f232f7c7c8844f1f0941762d683e69f2311545efcf951f22119c7bc4bd59d423eec0b3905c941b47445068bdf17a60cfc5ea4bdf864a0cb45ef4a0da3a228344ff832714014ab63c987890e394aae0a784eaa553115c229917ca54f07c40fd817ca54b08d404f826e90ef22dc43b52a383e207ec0c152a18b7e08fe01f823ea53f16f436647f3916e1fca94ec66f0cda1e8a94dc03b04714a6601d8240a52f21e43fac85f0fe94a563ca87890b7219c2949c03f047947662ef91d88913157c0728488a52318f41e180d5052d0f463d583bd04460e6c1e8528f8f5a0f3a946c5570f6a127c2ba528b8cf6046409c82bb251320e43f6528787be15942b18414a50b05ac0b38fda8e271c2c38987a2a507059c09c51f78cf6046435491f7057920e64858838a50318bc3158bc2a4ff039408841858b5e16c48b94181830207cc0c2527d825212ea17ec3c105f949ee3ee8870a4930ef49245279846a08dc82952778602476293ad16b08ce4692939d16b08d63e62938c0a7087d49be0cb8193087d49b62b18157004a0644106526b90c220c648e8830a4d307dc1048110a4cf22ec3ffc9130ffd47e60a781828e5f47e444340cf8e621cbc2d240cb819600540675191814e11027c7cf8f22e2496c8af4f8f9f1e114c2288f9e9f1f46442358f8ea4cb187421e87370b493bde7748f0308a23bda931c5b50e221812930c1e70201497e39985490edd49760c5850ca4b711642288f7aa4b318f433447738aca03bc3b95257814e110a92ac7370966148a8d7d1af22e211a47cf51af88ce11b47bd516d9f3646bc235916ca4a7155c11192490aea494643488c191862302927c5b9249b00ec11e524b87820c8c924c22307a5491e115817ca48b1cb40c78360a4870f1439e92418c8e1e8a91fc55f0a9a15f291ec5f90e2948ee35d876c83b71a4c09482cc83b307640f881daa4730b6c08c813aa46f173402683fc8fbb24343ee523581e60ac238fc7350f451c6e38f878b0e3548ce0e780cca4631ef43b4522f9eb644342329100a44f00d4913522d844a05fa915c36b0419487e2df90eb243e4432439c87311bb23f446e522982160312913c10b019148962ca827ca4471d3c354522188d63d6a90fc45d22011f4e3e988f90d51487637381590625486e08d813aa4331b9c0ac84eaa42f0f6c33c811b09551fc647187f0900f07bc4588913100d4856383870d0f45484e01e83eea423050c36881730e06483e3fd88c3120d48363998522a41716e411d4091814a0312047c0910026023a904c55f0b0147fe1f091fea40f0c1c902c05b04ad47fe31080b108810016002800323fd480e052829b04f947de41c890b11e520468fb88108ee7195c24447718ee21e243b9520180ba00928ffc67b057547f60a6834502f5206e2b284888fb31f6440d4881916e22028fdc7870cd2246c8fcc91d11c921ee2de82408f971f2c43d51ef800a000c16c91eea3ef242c46851f5805a00a47bd481f9216207a8f9c14f041947c630a861320ed22663e9889891a7171c1fd47cf8f9e234a8f7c3590cf60af241fc7d3107d21f63e7887ca3db16e411e4813921a204a8f5c5b90b7e45fa410c813121a20828f4c7af0dfd479e4858810a3cb20f4411c8fd1045478e2e485f2820b04148f0c8bf0fcf23b43f3415782a6055c01251df82aa054401251dd8296052401251db8e66065c29151d980be095a8ebc853123a243a8eac3bd07a1474e8e9833306360cbc58551d3a3a62ffc18e8b24a3a70c8419b8b02a3a347448e98339064228428e9d1d117fe0c7c51651d186660c6c1988a18a39f05340c151cd8326065c22151cba39643fc23590e6a397116422990f0a39311ac88c51c788d245428e2cc7f093626528e1c499091e31928e0c223079d) (ReplayFast.packedGroup 6 0x4d3433353bd8aee4c940b953bb83ce4e9a9dcd1e10aed4ede396842d0a194ed61e793b38ff605ca9d8d1df06294eae10a853b27554ebe39f8526a75b12b429353ab893e4d8a9d4c14d06254e9e8ea936f020124663ac8803900624629d2c18f0e5a0d8a9d1c6b30ed14e860c7850ca73f07d4101817ca73b053418a539b8baa4e5a9ccc4010b494e5e0298254a72b1eac29b8631266215d2930d26103794d3e3e2934ea727193433853918baa09529c7c14302e54e363d691d4a717065c29253898bbe104a9c3c2290af54e160fe8110a707062c29a87270a194e06294857aa6ff08a42a6857aa6fb217c48b537b844a074a9bcc3ff090d19ae1ff848b0f3213b2332c66b0eee19929bbc2170ae94dd610a93738f6e47529b8c22f24114dbe3f488688517088c3dc91d510c620a4145828d08da11949b1536d8ac612b48ed536b8a9e4d2a9b4d1d5052220b443353678f7247529b2c0370481499e93381bca6c71ee49ae91d4a6c30214923935f830205341a7535da4a215d29adc8eb0cd14d660c481bca6af029c066535590d623c29a9c7c910dd4d46117857ea5f300dc97c534f845e15f29a6d3410aed4d2e114857e8ff71fec4345349839e15fa9a3c05101154d1631d8668a68715d49a0c8c111dd4cfe3218298a67b1754969533b82061fae3f58668a673226443a53378e4e142a99ac65905694cce1018182a6631d64997c8e311754c5e1169208a5e305340bf4beba5e22faa97ec87710192096412880ea5f316e412052f1a542482c961c239006e10a2082c221093602f4082857480a3013c028820ca57f1f5440652a983de23323f5c7eb11e14a3e325848aa517006c04352838b664c5a932c22502f949763258670a4b70ffc276525381ae040a925c037047149063d5923d8a7615ca91dc85306c148e60948693059d4846471875aa3ef0f1c96151c1846e47da8d7c237251545b627a9210a0bb00ac9414b0b877a494a491d1af22d915f62af857c9243158497e491f87924be248ec4592551246e016905c92271cc4920491187864afa486d2f11615242e1de928e920b156492e48d387ae234a47ec7b9249523e6225925a91db0f8493248c3806648e245bc6d9247922ce3dd923a87a70ef41e9429787860a5a137c23504dd09c611a827084db08d4136443587b210d22bac5570ae90fde1eb83f687fb0f5c1fe42ff87820bfa125c23304950926119824885330f0c14c42bd846e0af2436c3bd23810f3e1de83ce879b0ef41e643cb877a0f2a254c3db09510fe61eb83f887f70f5c1fd44a587b61292253c3db094d14262ac85088a1b1564286447b8aba11ea404c86d101121ae436886a909f21b4427483790da20da417c86d105d1fae43687ea83df230c0f7480191862002446c8c31119217e46188b28fd3230c3f447fb91861fea008c85f0021217642f885c8fc7217c3f1484390be210a3eac8b70fa922b645b88ac913722dc44d48eb91da23aa445c8ed111520ce4768832905b23b44164845920a2112451c9051145238e48989109163244c458485592262152414c9131051232e48e88ca8faf24743eb489f923a227a443c91d110d214e48e8852908f247442348e191c623e2455c8e3115521464718850910b23f44424645921a1912454c90d115122464868890918f242c46347c992161f22449c90b11251e1e4918786919f247c3c348cd92421e1a465c91b0f0d191647086448b23232c2c848c991921642463c8c70b21203e4678590901b23342c841ef901a07ba405c80b03dd202640781ee900b20240f747d7900a07ba008c7d700211f563ea80108fa31f4400847cd8f9a00423e4c7c900210d961df836486c30efc1b04363877e0d8a287c5590a1d142e2ac850a89b7156c26d44df8ab6137a26ec55b09b911e62ae847888fb157423e44ab87b612aa2b9c5570ae515be2ab856e8ae3155c2b8530784464c1a97dc3c525f548362b0920c8b03157c2c04bff8abe2ffa96ac79525a94aae2b192aaa5970f1496552778bbe49da946c221251949263dc9248a54b185c952526f87c249ba938c3e124e149f6349927ca4af0f8492b532d845248fa922c3bf248946461f09190a46f0f5c91b521387ba484a92ac56124a9476e2a491da85530f2415443ef87ba0fba28fc5610a3d11161f08444887f0f8421f443d87c210f2243c565090d12162b28484891715942454311878e0c4218ac3c706290c5e1e3831686f70f141bd4375878a0dd21b9c3c506e512ee1f184ba88270f7c20944ef8ac613ba276c56309d913ae2b184ea861f0f1c1874313878e0c4a20ac3df082910461ef8410881b0f7c206440f87be103a220c3e10881110e1f0844289cf158c27344e98ac613a2293c5610a4d148e2b085228a43158429045258ac214928e6c3e1239915ee2af857a8af3157c2bc457f8abe15fa2cfc3df0b3d4c261a49308a433158c90c521d878e4872995c11905764ca6944813aa64f05bc992c8bd0ff324143fc532380660f9a990c13b263f4a5c1f3531d82364b6a98dc59d0d992076482881c909b2134452c8c3114921264828848a63300cc98bc6a7262b0f9c989c87711f54c4608c92daa61f0a74986c0a904f94c2e3f988fa8b3f017c2ef841481d703ac073802487cf0f541f345998032166411e401f8b3e007c12a5309878e1b740a68312a60f)) (q (ReplayFast.packedGroup 6 0xaf4421880eaa6b20e442d55338f661bfc484886b07a554c63d983d28fb31f6443c552f834a0332a96c7c90fd954ae0b292daaa53005c01080c8aa4f006c0645525802e0084063406d808a059403652238cf2488aa5cc6f50d4d34163d087911a0a52e2a91c0712a43235c2f8551f8b7e4932a8ec5c70be1546e34385a4aa3303cc063527ba4f60f9aa8bc02d07ce49ec038551591022032a89c7cb2a2321bc1f3550f8fa621fa412c617104a4a9295ac261005a21e443887e30f9e01cc19692b4aa1b1f8c039550b865a0cfc5ba5509802608f2a5bd4b715ed541e0238072aa0b1bd45f554c582ba5312a81c04702ca01caa75c615118d3416a758d04aa03046416d94ffa9da53f6985905ca9f713dc65154ed8b560b6ca7654f987fa161c25454f7913221faa7aca530a562962a79c4f3196553c63dc852b161526c627a84f7134d26ae4d5895709e626c2963c5ab0de64b1aa77c55d01ba07ba4a6c94d064e253aa76c67b29b5263e4c78c650922264aa75c3c707924b02a74c6010e29539e00d80c6a9cb05ac03954e38b8e0fdaa70c51124ad537e02a8412a9bb0f5c2e388c6a9b71bcc35354d3834a534aa5cc3c9297153661e283c702521a4c16854d7883a535601c83eea9a71d0c1dc54d18b7a08f213cc27b04f235d62ca8015047935865cc832516f93416a688d051aea4a4c6b04d7588d635d2a68c7a10f220f2492794b8a99f4c2c09c54cd82724c2c35354cb8b7e4a62a64c3590c2a3e42a63c6f317d553163758350a987171ca60c04707f952fe340811f095152f60b48138a97719ec35354b98ce20aba426c84d09b952dea5b832306522802a5bc9c9064a2be2a5ac03710f552ce10281f702f90b2616582c90b2e52c600b8240a95f0d2c0bf548589ea52129d3c3bf0e52232a348c21f274d1a36348868c8eb31ca43ac54ad8176084c0de54ab8b76484aa54c7c526a1529e35986c5256152962b992f30e09528e0fd8526a7bb03749ee54a191321642a4fc085293b053c0be54398a5a1c9c3d58217279e0e8ca1c54438442035ca218576a40308340919200a937068439f8522a9331eec35d8718a8771eaca1d54978f861c62a4ac0df01c200929a5c54d0f864d2aa49c1930322524603f807900494dbe9b783d2a91f06243948360a91b1eac2968574a31b14ac216848d2319522e3e19208a7eb088424a93f4a9131b540a382fea90f14ec0de548582861b4426d491987222462a41d1df004a0b0418954818da60cb437e52819da6059c7f04cb999724a045df547f89262aeaa3ec4f709e2139c519547b842e062c2979267a4ce15caa3cc32d02821b4c17f4cb9a50218c465c5477a8ee444437b91bea8ef1bcc37d9114a8eb28dca39cf5b18dd2ef6a398bbd0a5e2a3aa39c52d0a762a1a9a2c5ed26891d6e316875aa77b08749de49c58a5a2712a38c21d02e551bea368c7309ee28caa36c4f109e628eaa35c21d271d466e36886fea2c32f7c48e916108d6466a091c12702460832a34c4b50aa5519e317862b17912b3e29b85390a562b3aa32c9f70c5627ca52fc62f14bd518e25684e6a8c314dc29c89c4a8bf1ec410e84f7277930ae3948727185551760ca83ab03a1268ea2e89b1091a268aa2ec49b09223272a2dc7ad0e4e14c49e35459878a0654106540181da192ca005457832a0de2a0ac27d0c9e5052a2ac65701de122aa19c1472865514e1c0826b27494d9e111826b07021cb40c7936728a30d8c413c85510c50a5e31e838104d60a3c413882d1062219c14b81e126e54af61d792bca89f088c9b353a18e5a4e824c7c48d0936263a9f3c1952595183646593e68c17182c2c9860ca4c3084c3f4880124c151368f081009017202c08040c5806a0312a25c4ad09d55126022824aa88f187c13f54458e4e1d62569c5370a7a2b4aa21c47b1117222c45f54418322074aa1fc15909d950f60a784eca87715cca1cd32f0ead213e4278786a86f12b43c98522a86b07ac08154338daa0bf2a18c8b90ae950be0cd820ca85b20040dd542b8f121e34a14c525284f07f440d4803900606f248cc1890e5224640de54258e4e24149be8758a57f01142e492bea847053c92d542183fa1492a0fc4ad243150763be8758a79708a49e553b3a7660f4aa0dc051010d50661cc93f8a82f1fe443283d2a82b188440d5413845e1602a08c4a30995503e3e28578a81b02fc7ba540b845e4f4aa04c5bd0475501e11c823b002a4892a02c22f0af5500e45188bca803100c24553ff8f7a1dba9fec8b1117548fe11487c5247d4fee42f850ca7f347540de93f7900221a29fac0d702014fce0d98feaa7e3227c45c8576a7df06540ea526d818649b29e6c18927994fb60c8819300494f361c893cca7d705040b953e9841a0c2c154480b8fce202a397c72f08f522264588888a7cf239433352bd832a4af29f2c19103a94f8e3c587930edd4f063d6839b27814f86443847aa7bf10b49eec64308f51a3634687a2a7b7190c14b53d990d223042bb53d78e7a0de29eac4ad0a461e4c27553d38f7e15f29e8c189070606f29c6c39d27194f3e29d87ab0ae9496645f88eb0fce22e441880d50c7a4964488825f02054eae1ce93aaa79b1ca41b153cb8f8a15fa8f9c56323e54f263d693c7a3aa4f163ac93c391c6218a9e0c21f017a4e9a9b5c7bf26d54d8e1119362a77f) (q (ReplayFast.packedGroup 6 0x49f426086872772141c25d8033022600741f392db250e21bc0b38d6719c6362c41c95ae847f57b42f285bb047d57be3ee87eeabdb0bcc49355afab064b4a2f2c9270b06161c28393b9023600cc96d83e710de224c25484f305e61e7c3c7855f0bc257b42f295aeabdb157c57e55af8ce22fda493cd030b92171caf28dfb0df61e6c2f0878f0e3a081c2b181f90ac215940b4817f124e56bc08d81191bee49f4af5cd8b0b3e356aad7c20703f205fc2e385c91bf657940b4879b0bc21e3c38e86fb0abe29642b18a4f0ac2294c2c185870aca4b6c28395af0a5615b471792710986344c72a802f299f533ca6d4df78ac615946b6859f1bed57a6943804100e5579e2b1856519c6167c66a54c78d2e171c2e4878f0f36178438a94c71bf557962b185651b3e167c6ae4d138ac6159468955e3a3ce1f6aaf0c0a504f9577e0858086abbb157c2b19587abba561c50455dd89e213dc50355db80aa107a69fc5610aca49c2681cd030ac215949388d3f1aa64a4c2288d3a9a07573468154eb846a16a4a7555d98662575e0b787fb079d57561778238aba700eca684cb58a5632d2312c6250bdd57462e485c71bf557366a984651a8538067008870ab47179446355a18b92011412f8248ab1b11c42698a3ea9e7088c3dc83d324a24c1a9dcc5630aca17242e38d2d0b3e34f296ccabd0a5e32026f7cdef0dea1bcc6d64def9cba1bec6d9456d8ac615942e485c71ad2167c6f7456b892a035c11093b90205141e2b185650b92171c282cd650b3e373223ac55f0ac615542b0856518d2320463d8c7308ee11d42b6856b0a0e141426b84d5255137ee2b185651ade167c6fd4e5f80a6023272ac5630aca35ec2cf8e069c8b158c2b08565194e10b46484e2f8ac615942e485c71c2f35c42cf8dfc9c031f3c2f74de5802e4b626a7c55f0ac631bc2498c709a471f2c44984a9094e161c21683f6948b29146f24cf786262432522ce170982391472a8a451a9e059c67b95c31c02134c2618e5f1c5e15a4ac684631a4539a602685cd07f5385e70b8de59bca5684ad14e179c5e385c69184651cd1385e522878f0ac61e6c2b0856524e2385c2248e5f097a573472a871529e6391467b842d2b863804269958d2b9f13dc64855cd948a39540b38d4eab971ec4ae4c5732b8f4bcc38154f3948a1e3c2af85630f36158472a871529f653cc65354fb8abe158c2b084f529f556ee0a1821d09e61eac9938572ab47568c70b55b18b2a09faac7c055250d29167348a451bca56c4add4a45ab8e3914522958f040e07e472a817d09a6570c70055c79cd256c470b84bd08aa397aae1c5630aca570aae2c7d310e9570e02a8419081d56c6ad88e452b83158c2b08565087e10f401095bf8b4212eaad8c5610aca56c49388d22ab7b15842b280b10c421112adcc689059d56c67348a452b1e081c0fc8e5502fa134c70095b1083211ac6f255af8abe1584adc842d2b5d56e62af85652b7129165228e2eab77114470b4a458f3e1e3c2af8671148a12342478a56948b157c2b28a4301b7126452240d981b2036c3e455b9948613c452355b7a7861d52adac5bd253156ce2b185612b0956c62b185610aca1034207859b00361112ad7ca5109e2294aad6c1392b374c2c3544a558ede0bc43b449bf937e566c528853b14a9566e297853514b54f6e06e93daab1b158c2b0855f1946159464692712b1956563648768a56f00dc95b55938ac61594aca9593191e566c24a89a8ab57565c2ba55a985de0eeaad3d2970269569627d959d915221c2ac7d58f2b39568e2238e2eab4315842b292711a4611ac734559f8abe158c2b2959f134e12344cd559f8936157c2b1856509223232aced59d0abe158c2b2959f191a123c717559fab3a1264717559d8abe158c2b28cab191e1234717559b8ac6082c0fc8111010a31c2accc7b5093e4a34acbd3410cd1564e105856303f21594249849f18c2564c4cd55958416157c2b181f90aca3234655849718de269cac9c085022156463db83ccab1f1e7c3c78670a6b74d6c433558d885a385aa39c6eb0abe158c27b9472ab17107c046558991c22352ac3c4f517e9551633d811907ce21bc43c887510721fd4aa2558587c649f2ac1c2f905755606177823a9a27344c2cf8d06aaff015420753bb8a7a4eea9fcc08505694eee24e80bb04261ea41ce93bb27f155f639f81a106f100162d988f311f620e443b800507cd4f1e3d68727278d55ee27b85370dfe4bcc2b9538980be4e22a3fc3ad25952716a3f8ab2937f26fc4e289c0aaf31f0438e471f8f7a1c7aabbc1190cf60b6c09c9289a5120af29c2c5ad0df609742f949b183e24e124d5c9b1135555d62d594daaae708bca455571853609527c8c2bd23ca3e42ab7c5d3082155b62d0827eaad7226c42055698f82559e38a95658f3219c2ab1c6f309f1558616f81b12435557e350862b0bdd557637985eeaab718842215559909e0bfaaabc5c7008e0feaaaac2df244606c447d87f324353e4630a82871f21554e1808256aaa31724a24554f8b8e17ca3e6c8130f99553618082ccaa97059c77d55498d8e1daaaa3c40d082a0154214554591c2550e15e88c307221aa2aa0c7b3079e237c37f553f842a4fe2a9ec11f0d0212aaa9dd4ef119954e60b380728017002c15e5537870a2da246fc86b1211210e47088de901f) (ReplayFast.packedGroup 6 0x2ad46b684d30952129c49e8c6118de0ff433e872b01b2012c6ac8135255e1be40c5821703de1f5c46688b908e615d255ac5630ac20f8c93e84bf1569356e2b18561023604646b695851ab535664df856d0306157c2b185650bc251cc2f78d5918c231bc2498d6a9ab31e3c2af879b09a63d6c6b68d07897e1c5266ac9bf0abe158c2b08cd518da14ac6374cd58a52344c2b685ad07ce21e43fa83e5137e157c2b1856109a635b41f1927d1ab6133c08c86870976005c00e8d0719aa356496d82d32b6935662798f5b025e1b0c5f34cd5823204d40ae8167011a3352683c5290abe07e41008d0703a606cc55c84f3026926fe2b683f10bc226fc20f4d138066340a671c00107cd2ad66ad94ed1af526fe55a8d690ada1e3c3cd85e119c626fc6b84ce3956a338c6b449bf89861c544df84bd1a26391255ac56d07ae0fc40c185e12b7a356411a8d3f1a0e573455a8d790b52185420f84c3097a35ec6b6811b09a619e46afd4a109512ad66b88d3f1a0e118c6b544758f1e157c2b181f904021e6c2b085e11abe35c423a8d691a7e341c0e981b3156a2ae455b84f10a5a4b6455f86bb0e29357e2b6878f0ac61e6c2f084c30e2a26fc63984bd1a27134c6b644758ada33042b181f9040235c423a8d7b1a26130468381d31ada06cc2698ab488eb1e3c3cd85e10d2e1bcc38a84749a2734fc6b484c31ae2338e2248d6a937f35ec3798d6e924f123c59c487b8b7a1622426c02b2a0515b642685ab1caa16b428285a71a0615b4af382070ac607e42b284c302fa385c6fd8167098600fc4df8240909b37ec42683dd19c6395443d8d03124e15b4af3802b02ce4a8416994ce99c721342b695e71a06081c2b181f90aca130c6fd817d02ce338c2cf8dfd254226fe2af81f9040215844df4ce38ada579c681884d1bf6059c0fc820702fa130c2af82010ac235c495089bf85ea1b240ea89be909b15b4af38d030056158c2b2850507aa246c43c87f51abe167c4268df719c616f425f8dfb1ae2059c6894ce3909a37dc28283d50ada579c48d887511c2359c72a484d8a0a0f542b695e7123621d44708d03124e36e46718e2f1caa53b44264e2f8a0a15b4af38d03124e37ec0b392db05a650226dcd41105da50226afc50507aa15b4af3891b10ea23846af8e551ace132a426c3d5123621bc449883905b654ac96d815f1099359e68185630ac20f8c93e8ce329da37ea689c92725b604d416981b32532344a6afc6970a0a0f542b695e7123621c43e788790fea178468189270056060c103855f0ac607e42b085651bf605f42128167146628c451b8a3525b604d4a3684f10d7617bc51e8493287114162b185650a09213634082bb0952522436a884c924f046c08c89271bee1a4c67149278ac61584089811b097637da43dc5630ac219e433d8df724fa338a2b6c56d0b26162601b823c8adb563c2c48ce32b6615b46fb95e51a064adc72a82dd0dea21ec9498dcc90f719e42d693188bcb046ca5e4589ab1e359c02982070f360adc2c4831304ad1626ac78d6725a6340c2c58e5505b6162c72a85ab0b11162e17994b48b13359c33d85e5107223cca6d8dfa847f00d4085808a830717042e485c70306579cac7823f1a0515b6ac79582847f17242e381832bce08fc16985c126ca52d42cb8e5505ba0b6caf295af19c5060e11f82d30b8e17242e08797040e07e410085e100c657440c182610bce579468192a102ce05f42b692872772359c6c5842504aa0b6c16b8a3b053639546dc86bb06f60ed22b6d2a10ac61584009801d0482165c2de84bb0995060e11f82d30b8e17242e0818319c615b46b392870026340c16d887b1ca915b6ae8823f05a617842b285630b3e018c10381f91a06059c950817d084a27420c1d5d100c608fc16985c70b921704103878f0abe158c0fc879b0ac215942f0856d2bca060c38e816b124e1bec51d8e550d1216242cf8425098653d47174589840e1e6c6b38315250e0074166456daba2018c2e385c9040e1e3c0fc879b0bc2340c0b3817d0ada395438a86f313b915b6ae8806303f2081c681817d0b92171c0b3823f05a61a242b695b506fa07e41008d1303a206c44d9456d8b92171cad98df71a06046cae88167005608fc16985890b1617042b185652b5e167c94395e90ada357c020801d0fb6344c3e482cf012e0d9c6ac55af9ace531e18082cd003a554a2b6c5c90b8e56cc6fb811b2ba2059c015823f05a616242c585c10ac615942cf92872bd2357c020801d0fb61f2416783671ab2027c69f856ca7734a1caa98d6699c7158c2b295ea924f08fc16e8d02847f171c2e4823f1bf5179617c83011b16046415d450780660f9c437883902320aeca3c92da847f171c2e4823f1caa249c28385e51a05249e6818ce30b8e172411f8e550de6531c3cd85e10f1e1c5449385c1277256bc25e856114a6157c52c852b1c5d56be10381f902fa0d14ae192d31acd4ee667185c70b9208fc72a86f30b06161c35388fb0fe637dc08d8139005e16fc9268d1299c708fc49385c70b9217049dc8d0302ce338c26595e72b86560e6b380532aa54ee62b1856107c649f46818ce38b8e172411f8e550de6160c2c386a711e620e42e081672bce179428395c31ace362c96981192b05179637985830b0e4c6211fc5c70b92160c2c385c10ac6158411f8df707c6)))) (q (q (ReplayFast.packedGroup 6 0x539e00994e6abe70cc457149ef93e213c44f74bb789ee13d45d9488193ea2f042798bb6903320644409236abe3116423d538f89ea4e3aad7c2232b5d57b605181c3019957ae1b5827eabc7086caf155e9839e133a993d3270aed579e0b781e50371578e27b95aeabbf073c06555d18aa2032aae3d30724a221b2ad7c7b927b221b2ac5c8d700e1560e2a58768aae31bd48dd556f824612eaab0d5c70aed555657589c709e62ba2aa8c6d30e05553620d80552add54b624a8bacaa574bcc2bb4b8b917e23ac330438b87160e5c1bf8b8a87172e041c58b9a9ed33da42288f64aa07114c7ba54fb814a0322a77d52d027546868c191a108a63ebaa6dc37928ae067406654d7805a0114a67d5a12bc601c2a64c035019152f653194b9844e0742a5acaed0c622d5aa50c033291f19ec941548d80aa1042a43c839057951f65ab839b164551ee33d8119057951ce59383a514cd135e08c84d6a8db2bc4531839d15c5510e056827ca87f165c2c983012aa600741684ccb8f5a332a412c3d9104950e62d594b880db096c036522385be488aa18c5af2aa950be24a94428eb71ea43ad5419842e521aa08c34525e14d261149348a3830b6c8e051af85b646ba6f0c1251bc135c610b8d70924b14bc492447589e211d29fdc5ad26451c7e1e2871ea70b17249c253f1805e55829efc3c329dd4f4614294c8a79f03749ef53b7831e4eda136c28704d94f2e1cc9374a773097caa8538d8722523a98cc21527194b6610b93ce923f1cf448f491b87aa246a436c7b910d94ade01b91eca533039494751db8ac2476a943c03d26ad09b604b861504d949f62d983e6a25f1444221511f8dce50fa7adc5cf0ba21e8a72ac5d52ae139462db94d69c8b16dc9094e418a8e390217ec6d305f9222e2a193ca88fb15d4445847c9c8312b4717c1970a45385e0fd81f303a538362eb84109bfb0164106447981ae125423c40e1844e03841064dfb8b9209226f0c20103fe36e634682ce9b231594072820c9af3086c0b74d718a5e15ca33fc4f10cfd35be111821b14b135b66b6846708a244ba6b6d11f08aa44626b4c64f0b49359e3ca881a9ab7085c3dc941896171ee45854d5981ae125c31d847c9a4302bc28c84429a27029413f4cf38f1a1e543b44ce78f761c5266ac561285d332e2988727288a516c48b81dd27f53326361871a924b062c4924cbf84421254a464925842e06f2405c21527a1201e193832514b119fe3d8919a8cfb231443592488a13387cade8d8089af19ec15d44758f6208749f894848093012423a84d71a3a130c728846d1cb1135e024847509ae130c26ccd211cc6119471544d78ada11d42af856303f208042b0852909ae134c0e984d90a7214cc65144d98abe158c2b08ac70a562b2226bc4750092130468c84631c4511d602484c10ada178469f84c308ea52ac26c84d71c1a112471144d78982130ca5584d91a0634fc269850909ae382c22a8e348a13081c2af856303f215840be850919ce059c524852b149514262af85630ac2140c6518a490a6e53ec65486bb1c89136672084d307e2109c71584d78216567a23ac0490986394469f8e110892389a024c0491a0510c626994be82c7134c711404988624adc024404b85ce0b32024c049086233542d684750226012c0b14475a5b60b4ca5a4163823604646c8404b8ac6158434384ba8093012c218856d07e2158c2b085e102ba012434384bb002e014cac54049886233542d6803307ce21c43e7804902c6060c2f785f10682162c6d641638092389c32f8e58809305742188cd50ada012c02484d308ea346422f8e228093135c66a856d07e2157c2b185e10092107c63740498b5a00cc1f388710f9e058c43787cb03060fdc1fe80490ac615842f084f70bde18ec24987b50aea22e4443847b09b210b463644d987e2107a26bc529098d10c621884d70a52131c2b185610d0e12ec00b84d919e2059449e8dac89b3158434385630976005c0b48167127a336226bc43109ae12fc728816719e5135e21881f9040e05f42b683f10bc2109466a85ad00660f9c43887cf10de224c3e5855f0ac613640b38ced09a6046c26b8c6e89b333c40b289bf1b59135e10e83f1030615543cd947d02ce13cc2f78ced197e0fdc254863b09261ed433e867f119650c2218c1f9040e05f42b683f10bc2109466a85ad00660f9c43c87e30fea21bc025878f0abe158c3cd85610aca28cc51a8a31146e24941fa8d131ab210c4089811b023238f46c8946d0d121c74361954c88630fd41eb8555026a03643e48217031610c426b8ccb19e238f403784d9092a02dc40544d78aaa135c2698cc9100e14226acc1f9040e05f42af8a370aca28c42b08a350ac628cc01983e710f21f8c3fa8697097e1a1c25d8e5119e6044ca36806f25b604d435d8495287228f2689c5630ac214a429784c7026a1a1c08984ba99ab15b41f882070abe158c0fc85610bc23774681887b19c210940be8167146628d451b84d328da376435d84bf147a14b46f04cc18b7a0bd411d4ab5a336227c47f49bf8b7a0bcc11d4475806a11d249ec5bd05e60902395c7b128f51be6178835488eb014caef404b9ade26fc0258d6508ea340a025cd031a2616b44df856d19820f5c0c1855f0ac615542b283e710de21e443a88710f96224c3fa88e111561f3c66a8d711ab6) (ReplayFast.packedGroup 6 0x2a6c609944f073235844fa4ad787960f4c3db8ad6ad7302fc5d95453984231dca298bcc95232adc54f8a9128a62a029dbcba309ee27aa56bcad707322f12618d6a9043608544e04ad595aa0e141ce8aa095ab30c41c18ad4985b04a42654acd8e4e062c29a850a95372a6c19289c2958b086c10a89c2954b217c4008c2d158a2a949db8acc985b30b40de5673a896154a609c807182554ae2ba8c338932328256ccad9070a0e745524ad995b20e0c6195211845a1e349045161872e4844b39467f8f6213c4a95867e97e307ec10180b323b90a063d0879f0c360a045f880a904192f7e2a28768923b2f7c8b0891d08da11a48b252118a7a4842380c8df0e015a0605d8918809b0134125523d8f4e13dc91e55d789ea575ab01c33909ee05ba9e6d681279923663fa88d890971eccb0148339066212ab5bc77528dd070609781c0ad6b124464d51aba20a1bcc8845101a20246ac37a91a6aac3088c2bb54a58d2e14a4a5240ff81fe15d24bec7b10da213c4ab0494b929625f44c68339129d25f6198833312ad252e5f5897d067e252ab47d3f71975261615f968f06ed260e36983272c0925364c2894d067e0cb44c14985931a255c1928984abcf084409795e6aa071e64a818d68935705744d553a38f2a1e349d156418f2a1e64b20563dac7a28da559c48d1565580e3d38c58aa931e843cf8799062e0834b0187a10f3e0484aa456a7a2223d7c23590ee97e302b4b534ad397e22b4a65dc7b3079d32d65558c1707223162569cad319752fc65698cb4949b2fc4b5a8a4d14ad5ad627b84f5195529362788a4cad67175c20a56b188a63feab57c68905995ab60728486ac0b1eccb024ef988963be2b03c7b32c0d5aae61e8c85067e28e2b54c223042e08744dc56a78c360a02b52d11f28dd5a8e01082cea8eb175c206546fa8de51d23bad50b0ee95a8651482111555575e0a195d6ad171a24b45569f89e22f2a0e0c3952ce64fdc0e04c49989212642478c46985b062c0c48c2c8b471b1467944b78f2a1e642d18695096e0092b4ec61908814a7e344929ead37028c050820c92cf126c2468966a4571e843cf827b261a48aab4cc61b04f95a5e15c9432ad2b32142788c70ad270ba41bd5691857e51fcb47c1fb062513161f183dd09895a36009801b01995a2e34984ca8ae32aa461d8571187158eeb1d8c3aad1305643498316ad0f005413e56858f4e13dc29b8572ad071534a54454f8a9e52a2b40d1d70eb109ee30d827aacff2294434409180760242910c547244157fe0a086d32bfd59f6364876aaa8f551c20f567ba57a2b82b3cc37f15c159de3c6879929d14f3e9e7888d10d159d62e78606ace708541ca83ceace30cc45f5566f83e613aab36c54524a91db6364876caa6b54d41d4566bacd629e41c18b66acd70e541bf8a7cacd30c4c188815504a9510ea2183769963067413e416f8f5604bc29d816e900b32c440256678f2a1e641639661acc20c5ab32c4af09d5598e0fd920ca64b4c942b9566183f60deab2fc1950756597615f8376ab071b24ac148bb8c3657820ddc7950f1a1daa0b7c2110ae622f445d87f90ffe06ec0b7565b8f2a1e341d8876a916322c4467565985d21daab2bc5cf0c09540e1ff964a9ad3194c6b4513395160e745e34023a266540c89140198032008c0665655874629fa910c4b31c5d44360ca947ea1d7443491090eaabaf086caeb565385e61daab28c7950f3212bc35b8694abaf04bc1ca95d6aa170f8c1ef84e69ac3542c6b0469387c61a4c2d2564f864e5542b26c05d062d1dd60ab84ec8e0b12bc95547018e0a1dd4380564b895e139ab24c4af2431591e11685808adf1eac2b75645817e202a2b7c5370add590e0a7944a8ae3085c2b888bb017e1ffc4924889a76e22249e756418a4e07ec277563f82864ed2b1ec48d146158ee2468c34abc70cfcaf15639873a2a22b1bcba3091a2e72a1dc7a70a6e13dc10e943b0ef655eab1ac5bf0b7a460a9c5c549271558ce3d88576ac6302ec540562f857e4872b16c159062d051e0a384daac571e343cc8714ac531ec45aa562789e62d0ab12cf9d0dea3e82427c3c10daa213ca44562383e2148ab00d60118fd36461138d90ac4314ec1ce95c68edb15443b6535d857e51fa17ec14105f94d6610b838d26b121b63dc935d10d93286650848d196d587e36884dcac3b1ed42bb561b92164f0ca22558b808e562ca8e561989ee30fab0bc6d3065a1c0aaa4c125041948469088862a397472c7b08f5308a23d5a907c4f70f6205cc90786fea3c3056418a40ffa3c203fa5dbcbb711014cbe10a839d12154b6645888629007062c4019444837f06fc0ee81c082eb1e543c6954882e305d40ef8170837707940dd475b8a764b64997875a9963212417e4bf7935e017c32b8e0c97e332dc52e84f3196126065f88981092a2fdab0ac1cf0775584e3d993b4ac230d045154b0993b62c8c1928b08a76b086c9da560fa4720c5ab06c2ef2495312662a848d1891582e2798c70ac1306841bd49af80be0952408c5c92b4220442f849a1934212344d75607843658161e788df0e05560e3ca878d2b05580e1b482ceac0313dc64255ff8ff2212448182fd02de0b6c37f55fd8fb601c2395c4f70e5557ee3d3869d0dfd57e627b8bbeabef005400d808ca5531b4c0a092a8abeb1ec410e84f70aed)) (q (ReplayFast.packedGroup 6 0x1136226845d11f15b3eb7a96a1ad4211742328f52ad433d6423590e8ad130a1c82d56578f6215ca873c44b21cd58ee234845b1eb1565600b801d0119560eac1946e91f323e42328f789f2b2074432444d9f2a113422f91649f2b3e142238f94a9af2cc424c8b2ea8ff5a2490c53158de6249a80ac0551c19307e0bb820c982f2d4459f84f513b12fde1ff911e952713d464e47fb82e61fec1e54a5580a62aca28ec1fb0a45068e057851d0345249e2d98033262a1aaa2e7d6f304f71264493401f8216006600c85cf15ae007c96294130f3219b4b72864d0c9619244d88a5515260c54486859925265964aca8c1f28fe14a41be827b0f325b94b7a96ff17ee5b9cb769657202a0a1cb1b4bf78f325b94b71970895271e642ec96592cd12956a6b85ce8ae34a4c214401f80322b5c92387990032173c33696e506a65c043268c1714aa14a418c94130c9619243d087950f3e18d456b89b12da65b3c1218bf71566007c60f911f01c20df4a378c310a8a2a4cb50963b0ae15a86a7996a12db92a4e5498aa8ae031e6400c85cf0cda5b94326864915ae109c4d796d3ada60d4ab61c33d14b12a4e96f83cb15862a4c43080dd2d855b4e1a387950f1a1e64b69831705c61daab7bc2e5062d5bae117927eadc71e64b2c8311121a5baab69d70306a517662ec8252ad775b4cb644c4f89e6313ab46cbfd065228a29a1c7b52686199a582cb1916660c9c582565b96322ccc19f89d0ac4f2e2c4ee84f113a92e2e27b96269653596cb6449c58f6a2e2c2ba45cfab06594c4e285cf2d764a4c00c879916525b8c157829301e65a34b7b97012dfd173e2e7970b8b72181a594d6532b2a14a44e280190f325aecb7182af0cae5a34594570996324b7c5975705a5be2d42594cb2916622cbc2499704ae0f2e345858ba2ae0b2c645858b2eae070b9c18b5701acae11acb53825f2051405680a825f20bd595e795825f1ebd27164e29656adff3b2cb7ec4651ce9595eb7092932cae10a2b7dcae315de0c9c56f56f995c6271c19f8aeeadef3b4c81890f10d8e4442b2bc5b92cad5bd67b0910708be43c2b2cc7950f1a0bb4b2c56538f2a1e341779652982f1e543c6861b04f60eb460b8cb0938b1e543c689c50d7a0bbc3b54bad977e12345d656f3967612345a7567d891e32724e2c0192dc61e644e28ad705c60abc18b80e32cfa0d4a555cec3204e097c8704aa195422aaab77ca712dab0e6457656d3a6aa5afab65cb2114de0e64575568d95ae0abc18a80e3121a59f61158110a6e7596c9b955af95c656bc575565ba6aa5b1aad5caa3172d54ae8ee92c4a9af4a4c3ca87990f421e7c94e8428a6b30cf41958b74a38700b4a4740198032493277bcef7088e117477e5049888e4122559c5d904a92a462ec82a304a91db60169282803300641f48019249e10a2363c25f29ad1ad633c867b1d7905d600492da803302d43d087950f3e1e343cc876d253a0aac32386490c9646449ac817506fa0eb41d8968d0032095435a87690a524a4c17782e90e2e59a48e185452dde58ec5488ab315711ad636386b482eb05d49265359a69e1db2548c21515220cf41918c06a3872ccc58c8a692daa2c3a60fc7950f1a1dac0ba86b58d6a4bd24e2c7952a5524961c196d28edb560c05a87950f1a18d43cc82af0cae1db435e87190696596c3b5876919ce0c64618967d06fa14a42f0854523865b6cb1b83cb10d2200440589c5124a4d6460f51c3ad96470c3da95aaa3872ae48e18c3aad9730f45858c7e8edb0abc32b9583016a1e543c686c90ed61da4b3e837d2de61db254dcb33165e13c4595476d8a521db431a879915362a94b6556f385de0602b78caeb25be2b8ab77cef720975bbc130825b20955bbe882825f20595bb6882902d04be3b2ab56c64f24ae5ab2b75d02f2216097c76756e9891a319ab73cb33165e13dc4e856e58d7a339ab71c2a3055d28561938a14adc31e343cc92faadbf00cc9414c1785ce1daa555cc1715555b764dd8a90ad4302fc5d14a9f953e2aa45c6838d182930c661896a0ab2b1e543c6959494ab1e543c68a54ab2f1ed4acb56db987a4d6e24c8c3aa387470c3db935b26e95b6641893da982f305c1c68b948ae315c45c656d795ae05ea54fca9f07320e0c5c14a9f95020e0454f56d58f665b4e0c4953eacfb1e543c683ad2cf92fee1968bfaada33d8422690fead9f0eb41bc53bf8f6a4efab54c21b067e5b22b50d6a92d415b367cf913d05064232380c7b30e020f4a5c3c78d26e12a8e5c38a8b07022a8a552caa5187d5b2e61f8c3b171a288461e87b1043a4efe24c862f277d54ae3c6967ca4a3470c63f4a9b98622a6c43488c11002202c3dc92df26c654ac27b963c90172ae44058c20982712645854aa5a4a2288254dcc3115361ecc8ea4807900e304c19f8a169377086c10a89ba95230f2c434886110022a9442987b3152254fc405818b183d5b263db83d2ad8f1edc333476d87621e543c6876cad8b4d0433253d9a7b24922b61c83105315b063da93bea4a313dc61d4cb784461ee42bb9251289d2a8665b8aa107022a22b5fc7b70cc55af60b38fd8ad771e343cc96918d7a1c5a97dc6bd0e3135863db866326aa4dca5c3c39907062e1a65bc39907062e12658d2fb19624b2a56bc1f30406044254dcc3115ae0c6454d96911712513c9b98cb69537) (q (ReplayFast.packedGroup 6 0x80c05580ed2eb2009412c83eb168e09146b1845d1aed399624284870f32395e10184ee9c9f121424387952841148628f85210f2a509a70ec1a1275d385629381fd090d383e70a84471bc53816b2084848e6f1cdc39d85a49c07192c40d4ddf9c3a377a6edc9a7093a32aa6ebc0e5091535260238d2929ee0fe268fc55b0aae31ba67cc79908fe13ba46ac0551b69224622f8d248bdf0a6c4d744a1831a33e422e8d1f0bde12842308e048bdf156c2ab8ddb1bae1bcc70184f88943347c67c865f031a15742ab844b0bde38ec7078d491a522254449889111e61284911846501e636fc68d81cf007a029c06345ef831a1bcc67c865f0b56399445588a911aa23d42f785870d4e361e16992a09a3f33e432f8e4f031a1bcc22e85ab1aaa119468f8d0f1cca22ac4548d3911aa23d42f794ed0b0e361c01d943904820b946cd4d1f99f211942308e57097a347a72bcd552499393e67c845d1bb6118425e8e4e9c7f03b40124e059c9e38fc7328e039cd634a26c9c39d279133e672b8e051aaa06342ad85570de613e445387cb29c6380c6c98cf9083253526c9c18d0ab6155c37984f9115223d47028d55115e3544a768d930fc6059cace826125420b946d7559d80ea03ec9268d249c0b379c0c685ab1aa200cc7028e568c2f22a447a44358aba156404f86170869558e2ae85590ab6155c65183ff192550e616e94389aab16fc6aa55198f8219c2a70c7c12e794ce605392269cb7015420c808c9bd700e420c97029aab37ac6aa85b91bc535560c68deb1cb6379c2328d0f0b2a112c6e794e11bae029c694889311e6355444a88910aba155c32f84a100765462736c3ff253139962ad85572ac5396e6f58ddf1c9711846f34e47814e03226f5cdeb08b6387622e8e609c0b156c2ab86f31c3a0f9a6f5c45f031a169c6f58e05006611746a84deb8a52165422e84471bd53876ace84f89c0b0f9c99c8d289bd739846928e1929c2391a6dac037011935560e78d39244636d2694c6790ab2156c2524cfd814e00920c6ccfd031a37aa67ecd551c3a394467e8e051a5239947254e059ca233f42db855d0ab6155c9098e5b082e059c70284fb008e229c3e583f89c3b387467e8d551cda392e7258e5b2453156c2ab816709f65dcc735c893114d399623184bd1cc938767358d551c3a5354bbc8e4b1cdb12f4bb54e1d80721654736846508c2112c6948e651c3a029c92b854724515de620c8e0529c653dcbb957778142029c40d54e38aba156ca715775915613eabb9c5590ab6046c25357718db64aaabb7c7c524b95db602383f8aed739942308e6c831b1174736409d903e0274137818d0f910aee34082baaed301e496252b58b92011443792b523ce5122a01d61d280613725ffc7c317fd5d9e3da8574aecb1d3c2d7863290db127c24b8bee900b088c4364115822e045408c8804aec70f1c36e87a2aab702c4aad5761845a15eabafc3b10ee15d762fd85f50b495d6e36d8716ac6302f4b1857598dc613b2a23c36d288d40362cd85950c11113e8068ffb089e4002babc53d0a622b1a345c68f0d161e8abaac2ef24155d4e2ea8256a3af475c1b157518d0a1a0c3d1574f8e6a0deaba6c39b23a95d2e3008670a67f018c035817d149536b606e933e9b5736b46d5820cae931ffc43183caae8f1b6436b85a4ae8b18ec24b8666ae5f087cb97533b843e035c3db863b092e4ceaba1c6d109ea1c0aba0c34927395cfe2a58578ae7b1b6c38a573b8f761aec30096770ce15ce636d973787fe496cb9ac20309155cce3009578ae63087c035972fa6de040ab0fc14309ea587ab96c5f92e595c9e3da9726ae5b17fc067572b8f761da2b94c3ff28a95c9e110849f0aed5c9619f9248ae474adc08857218c961ef433892b701ca192c3de82270222030c8f68670ae3f1ab467340778db613b203ac077000201d2adac2f52b695c762d988c30cf6566ab8dc3ab28ad5c663e18578ae2f2e3419e8ba6ae2b1034a3a97138bb61e8ab88d2a703a5016602c840eae1f087c8ea570d8c764dcab84c08b009e0154245553796ce54dc5b9570380aa022ab80c4ed13555bfe35d96f38aa21dc2b72c7950f1219c2b71c5f70bfa033ab07c159223e48644d7960eadc31544b6ec6c90ee15b4e35d8ce6accb17ec2fa80ceacb305341aa4cb58092291209ec22b02fd04de09e8003026d1986216863b0f5218ac29887270cc223bc42f888d0a1a079c23d4a1786760c8c50b4ad595aa32d262ec7b50f563172b29c22b29260742b25c14f02fd565e01583e680db00ac03652238b5e488aa18c02f2861212e3d8884aaaf71b7cb32529f85da4a7a17ec32d05f94fa636f964a8afb08b42be53e7805a49f2910c73724414e2e399938a8e0b1b7c38251e18dce47824d7c5df135d48061d793e6976f0f7c900480f846e203a3bac7a72af5007e1e493e880334a4c00c877500f201fc00f96532dc22edc3cc8a9123ee560e58296ce8eeb594cb708bb700321e64afb959700720234029805523ee1dd448696e129aa560c90f559780322edcafb801f1f1e5a7447c4f8f8cae192c1574f57ab2e5872603c60f04fd2c165828bf9980e0cac19e8bf8980f301c1918c3e976f4a4c7c749ef88ca112c7ab488191022edc4f74f8f8032594cb7080851f1e243403d87992cb22a441884f8faca6007cb6748f99f1e) (ReplayFast.packedGroup 6 0x15646518cf51a93526c6a2c4c1191533d660785570ab6156465185450a8e32bc5648cf51a730e945d94cf58156303c2ab855b0ab2328c2a28547159232bc26185290d2e1dfc0f481e30ef21d5c48b880119de06f2607c579181e14fc6bb8784981f33d407985790a52482499681f303ea19ac29f8d77181d33d62bc80ab0ab212fc29f825926e20ffc4c84cef88ca117c6f34ceb8156354422e84c31a7133960d0873f06ed070619881c099bf174ca6f4cc78db6496a654c5b50ce1237e1e986fd91be1bf2647c79309c2251a277c209040615543d184ef07be1024240841d0e6d13be277851b0909322e4d68dde97a315544d68bd10f46145c6ef4bd1998e117466649ad88b6392a4d4c6530812122a4afd7510d0e1a0c10284ea8dbf117432f8de2883b02ac2dd82c58dbe38642238de6831b1e645e88258815702ac0c6841d058913161ff928e883b10740c680ab0f16131236fc44b08ba373a262c53f289607cc2bd44b98f1a1e2cb9b44b78b3a102462644a1845e14fc2bd441d831a02ac2ae855b083a14fc2bc857b0f8a08bc647849d1335107620e818d0156355429f8d77098a15e49c3857b28561f140f881f5045e10dc92a848b0ab6128424e939918e112862ad89ad1352257c315853d1cc110760c680ab0f1a0b1629f8578831b0b140c684ca858b063464580ab1aaa0f8c16284b31ad212141eec511099d0b161f1818d19161b7c05584a11aaa156c2ab83ff080212cc6b485a5086e206c0fa820301ca12e4707841b167e4cfc672844719bd063664586df015635541ee818d058a100c25a84b307d600946b4843901d2206a162c3dd096a12cc1f584bd1ad2393c24584391c7d063664586df094206342ae855b083a33d420b82c519de38ec6a48df8858b156c2ab8c8b0dbe12840c6841d19ea105c2ae82c5112a34a46758df5008e0fe443f88ab09f6059c6a242c58ab6155c64586df1aaa1284055818d083a33d420b8259115213e427d86eb058a194c2e885f7091632ac10180e5093a5c02162c41707ba1cdc70a86eb07d6105c1ee84370872169416294010c090b162ad855707ba00940cd966d195e1a745fa82c5096e5cd4095441d8aba156c20c841d28aa37fc7218d29112a21f41fb92370b824e5c6b944b98ab6155c4d383ff09723132645cca9191615742ab89430ab6323436f80ab0942355425683eb0876105c67ace5319ea390c9148d4c9acf066c0124ca9995202aa6b1c34b0301346e24e8c9a9a031eec667c34b0e3132a62ab855d0ab632a46464c8b8aba155c2ad8c8d0dbe02ac6aa8c8b195312b42654c8b8aba155c4a1855b191a106401c843b895a4fa4a3184e90f261b8c0fd81570b4a10ec29346df8aba155c63280ab0dbe12b468f4c4d9ad21214245843704065d642d246df8ab6155c36f8c6e981307ec1018d670a4d1b7e05582590dbe1e645e8c79508fe528c27546df84b210241ef80ab1aaa1cdc36f80ab1aaa132c2ab814f146e484ca6a8e4115ae2ae44c980bb1a3634040b38cce8dbf096420483df0156355427587930dbe251c40d8ac7886e16924a3c1fd0902149a12cc4e909ce080c3cc848a8157155c2ac82590aba324c2ad8ca3128e02ac6aa8ac72ac6540cb9a84e8958f09644cec5590aae31da3ffc22724fd09666bb82590f0b156c2ac8ca90ffe31349bf97571811180ea4586db2cdd09666bb80ab0efe15742ac81e30ef2096427592ab03e615eca4592090a521f142a68603188a2b045208c971932325419f839d0c560f3e9e283ce8c07096405584eb03e648243e2948b09ce12846aa855907fe10245e886031cce1e1490994d52dd51e16250845d1bc50966055878b241207cc274822d0af214a499693710dc61b6c3cc8d771aaa15643c283ff04b22f423c2c55d0ab207a40f18779188a2b044ce8a41192e326419f839d295a4fdc1e742598c1219c2055c5590ab602ac12c87851aee32a23c2c0ab0ab6156412c8c4d094206343c281e30ffe1f14652937f158e0e74645874d1ac1322e2ad82590ab202ac3ff8c4d1813156c2ac937f158e0e743e28ca50efe078c31593c88fff156c2ac8c4d0af24dc49968529134a2b1c1ce8c090ffe218c98c4c0983d252b212cc2591aaa02ac6048c8b07fe15742ac8d63193235de3df973e9ac7157412c8d550156302464583ff0ab24dfc5608c45073a358c117899d03d21de405d853d2a7d358e2ae83ff0ab24dfc5608c450efe078c2bd858127a614a464a8c990c56364a645cc8b0af61604a4584bd0c0a107a645d37f0aba15640f481e303e607d4117822d09da01dc3c587990af25cfc24585291932311464b8a41158226741ce833f2d1e52b2604cd6324121e34a4585810aba15649e98c8b25ce1014981820302b2122c6048c451932290464a832506a618ac6d74c8b8b3a166c2ae85590ab6322c25d84010042110c2424d638aba15642ad81f303ea4b9c64584010ca6122a12cc0ab04b212846aa855d0ab2156c6b1878d0f861f143df8c6d18c631e463e848b0c5610243018e669ac702ac2bc9371265a5cfc2948c0f8ab207a43bc8c3918fa2adc4c8839d017654fa5e8cbd118f109660fa92090f8a15742ac825918c603945e8c49d132109662ac8c78815715642ab8c770aae15642ae8c930ab6328c1f18d552ac6447ca2a8c0f17a212c4a8184850916))))) (q (q (q (ReplayFast.packedGroup 6 0x101439b847f158602ac0b686db095a1b0ca2592ab17de07ec521812f19d6148a0cfc3b71122379a0b6c3e1031a15742ac85571926250c2ad8c8d09ca0d442028737080e02ac256819f085205b452192ab010a1e2c3cc899f0ce2346a0cfc4c307d6148c0cdc19f1acd05b62ad85570aba063464683510ab2324c25684e5080e11fc561894303c61de4214816d033e06840cd8c29004a020401a84c7133e14a42a28c9f076e5a020b6c55b0aae15740c68c8d06a215646498c9d02da512c3cc878b2af612b490c8c0b096e0f844a184e5080a1cdc23f8ac30156148c2938545259a327c366867109de0bc464d957d0dbe1a0a0b6c5570aba06342ad8c8d06a2156464984ad2432302c25b83e1128613942028737080e11fc56180ab0d2e1dfc0f181ed0ef207ec0a985230a4e14a42618545085247fc64f806309de14841db8753122a1fe4424816d05fa04bc15b8bef06f60bc4341cc290722371a290c03519f913be6cd845d1b5d13962ae8557031a31942ab818d0aba0f844a1855b191a156464984e507d610ea272c557031a15741f089430ab632342ac8c9308421394041843a89cb0f840c6855d0ab2155c6498943083e10842ad8c8d223e302c2f080ab0d2e1dfc3bc8a4309ca1b6c64e94811202238c256843b006a131c2948545193e0edc3a944e58aba155c2ad8c8d0ab2518c64944b786522ce21dbc465076d11fe0c6855d0ab2155c649854708fd12060a7926488ff322c1f0855d0aae06344a1855b191a1564649847f242600f4720843b080a1cda23fc55d0aae06342ac8c93032e0f844a1855b191a074c70b8227131e4b9c39b8e40883b0bb41bb43e1883a02ac2dd8595031a46441f080ab0b7633ba1f0cd25076f11746874351831a15742ab8c64831b0d4405585bb031a1e2c27284b909020edc3c483e1191614449558e410d9611fa1f0c41d06a306343c584e52a160edc25b83510f1a1e242568ac707c113962ad8557090213bc4a283b706a20634290942b086e16946b98cab0f7a063429083b70f1202ac2728d451c5d13960558521076e3524272452189de156c2408557128a0edc1a8818d0f1a1e2405584c3097e0f8421b85a518de12040c6878d0ab6155c200848b083e03942fb8dda89df12041db818d01561dfc0f4855b0aae16ec2da8c6f0852322c4d68761195e1afc3658547195a2fd46758ac907464ae409789171496200404294ad134d13962ab848115aa156c5648d55195d120e19f839d09ca56dc65d4481876e06343c480ab0a7e15ec0f88d450a450f8e1ce8480876f06342ac83b7090613bc3df878506320f8c25c8a35067e30e2277c5570ab2063463b85590aae156c25c8ca2890706342ac855b0aae120c65184b918ed120e241818d0f7e1e12241c18d0f8a156424184b918f1120e05585bd0905139605586970f06078c3bc865f11bd120e0558351031a1efc1db86eb0d9a156425c8c7d0c560bcc6d743e3829e4b921dbc18d076e15642ad855719461f0c65343b7876e06343c685590aae32ccb9c8c76876f06342ac87c3097231ea1a8c18d07c61efc1db83510f0912063ab93c319750d460c683e30f860edc05586870f1a1e2c2759219255607cc101857b1036168405586b709860d4450692572d4236ba1f1c3b701561a1c0c6878d0f1615642ad8557194613bc12c43b781561a1c0c6878907c6526c2918e2f03e207ec2bd80ab0d661adc2ad85572af632bc5648bf50a7a0e8c1db8dc287c7063405585290ec214fc2a386b70d5e0f8c38284b908ff155c6758ab9146e04bc5f343e38efe07a40f1855b0aae32bc5648bf5195a0e8c95c891710025ae40de43e1890a251c40d42599cae122a0c6c0ab181e12040c686870d06096473283ff133a302427542598156063434384810aaa257c23f8258831b0f8420e80ab07c216d492e85950b2614842418481181e15542ab85110a32145c12c818d128e0ffc5e88c7f0f3a13942a386cb093a08346758ab917ce264c115812f146d0f86240852107c2155434243e187c60f841ef8e048d0b35a425b8c4d0e6e169421b881b0412323c3d145218906120460780ab0ab2155c25f84ef04b1120e2408c0f0ab2155c24184ef090202ac6a2825889df0ffc63b44838902120c25685208907120434281fd090650dc2774685886e120405589a9199a1e4c3ca868517a30f8405585a50b762f42666c5550156120466689a9086e0f842d285bb19153336343852303f607fc67c97508903303c05585590ab6155c651894519ea333465786b30e661b146b49429086e16946a885570ab6303c4a280ab199a32bc36286b30ab2328c67a87331ad250a421b85a50aaa07f410484810a463d6c68f84c1083d3336607855b0aae33d42ac8ca30156333429084c10589333660785570ab633d469c8d93195618ac6b989450ab2328c0558555086e11fc6458ccd0b765d442d24d938aae156c655849d134e03943158559194602ac245879519163984260853d1c5e2b226b9c5570ab6194c24e8c6f134e10046eb4d3999ea303c2ab855b128a156465180ab0c9632a469c8ac92442065c6a68d7303a602ac3258ca919ea322c92e85f7242535ce32585570ab607d46a8cd510915353639b85a5086e149269cccf5181e155c2ad8d391a9a3556a69853d1b8535462008c6e9a9b155c2ad80ab181e) (ReplayFast.packedGroup 6 0x37e611281d49beb0afc3654de78c0253826f1c34925e1378624c862b2685377e29b95c69bb70894a2c4dcf86820cf45174dc3868e58ba6d7c3912799366e360871a99270afc1aa416d831214e41c680bf02d9146e1c28758899b146c2664b038c96405218fc331063e2c0a1efc3df080a546c6494d9389ee050419694709b0f0ce457c4d738746580a6b3c6e728fd357e36e94989aab25e4a968bbe989f28ac6278c549aa310fc47c4d49981e04a490c4d4588a243f269cc7990f1a1c72356c6ad0d721692692d5712371347eafc89f281cf0f2407380af0419346e5378a7309ee26ca680c4b10995305eb138c1699fb56d4af445db8bb61b6c20a4cf988ca3cba3c2c7851f5a1e1467c8f9c99eb117467a4cf98f0a11747c14cf58896458a677c5110aa533ae2a98511099533362488c4699870f7c20296490b4932f62488b38995f13dc4ed40df81ca037c2204cab8cf60af2005c359001609ba64fc7c129c2497420a4c998c965aca64bc6db0e3932560728e0299271b6c2754b8783162e1a330c48f0cc10cae1958bd2991f067cb9e4c8b844258ca626c14d2409311698f813698532b944b9806b13d5303e373962c91bf0ffc6eb489da22a237c7b1488385e60bb490e46a182d6541a312c04504b65392008c46b08ca0044856458fac6225ca1fec5fb2e8d04d6058862104f902debba887e801f134c2e383d70de619e444e800f00120ff443f87cb10fa238446888c90c4a1a82008c4651fa6119409a8015002202dc2c783ef0b6e430a2c7d0c3082e42e205bc6850b5211b42328011016e00bc86090b90986106486390bf1d761bcc0b38c8a816f02dc85e401188ca163c25e8883002242f408d90bf113b19e42e385af09a61bcc254889511261f3c479955e802342f485f80112186394475d48838b1e130c23290c68b1f119423690c0826b11942368c0f016f12f4860401182ce046c1ed802f008e134c44e858f0b0e0ff444187f50fc6004409a80b700dd22760b3811b005e011c26984a9188a2272607cc29181e00bc232845908da430485d90bd0986188408d90c7217e414c93c85af0cf2059c04b8685189a42e420b90c30de6322e6c38a4a989b0f6c02384d3002222742544c29981e1654307846508b211b486084c3097a3aec85d90bf217a431c72894d5083218841ed811b0b5e19e486190b924f2134c2e38d5e981f119422c846d1852119423690c10236119422c84c30d0a313475d90bb217e431c72884190886110486190b90a0211bc2e384d3181e07b2626c4c3023600bc2328459217642fc863844302ce14040f6889d0fea361c09c4c0f981e2252622c7f50fc604d405d806e9853430485d912f2179303e43e83f69817080c0fa808302f9302636e974097eb0e0c9ba4bd183120e440de48038a6a200a5c3c2170a5e5d9c9fe850a95ab0c949f54ac7aa5e230a561c59d0b2e1822560c0bf2a7d2976267912f0995292e33c811b2999290615082548913029c5c38488946b18bcb634a0d844e07524d6c3c10282202206dc0db14ae123c52140db891a036a4d3c1fb06ed26763d6818b0a6a54fa4afc52b085a14362ba93fd0a19251e1c19375031251424a2d2930845250e12d825f0e05245605f86310521241e2d695169203127cb62928c91bf0a1c8314891867a4922423c6dd0e391e763ce8faf1f0e11747d0417182e21f3610d94168577118c2308f84823f047c15d479d8f3a117c23591b48f3b460c23291728f0b1e1422f846b23611e168bf846522dd13be22e84ee8f0716c42d685b3237d1dfe939846508ba3dfa3bcc33d2c211d8652e833b18b51d5e19d8a608ea7519c5e2863119791c162cd85950c091b7e88f89af23c11b2e36e831285830b0418746b78b6e174c20b86088d0f4fb40e84685807e16fc1f742498f9a0922104c7a104121e440fb83c9055e19c4927972305591a0e92797228be30bbc97c45438b9217c2277c3e51246117c22d8faa89cb05341e386e723c21e8c18b834506e2378226cc6bd1a0112de11a80970f91120e09c847fabde01ca1f1c49917550f8626c8e2b1a7e384c2258e62876f11c42698c6086a3134ca6142c582160ad2114c4992ecd07b633c84aa83d3065c114854303a9078e36d84e6833f1afc35785a4831b0f2432a87a282db085c93340ab82da02ac0c6819f03c615ec0f884c103d1078e0b6853f033f02ac0c684c303c506360f6818d058a49c40cf41e38aba06342ac816d188a02ac34b877f03c61de4bb093870af2290456087c30f8a1efc64b8c950906326217ec543270d07b60b6853f191507a629187890af105b60c680ab0aba156c2ab8c8d07c211fc56184e506a210140b6954d082e17842ae85590aae324c4a187370ab6323434b877f03d2078c3bc84ad2432302c17e8a4303da1adc35986af2af62fbc64f8c9d03f604bc1d1948124aa241c294942c85fb12b434b92ab0db6327495385230a5215140c08c9f06320f8c62341ed8aae15744a185a50ab632342ac8c93095a486460585e10e6e1a5c3bf8779096e07b464e948111fe240442388e305fa0adc1db81a118520ae45f786c9193e131c1c885290ead0ede4a187370a4e148c96685290a8a0dec64f8c2907221d5a0f6c4ad0aaa1b6c388944b198607ec90a86190a4d05b61f0818d0aba15642ab8c931286156c64684e506a2)) (q (ReplayFast.packedGroup 6 0x15940b3817d01b55afe02280470ad95ae60099526ad5b19e433d96919bb256cc6c44449ad22112423084551c15112670d84491c695a462b0856524e25a4469384631c695a46230846d1a2d5a3e18a8317068a0b3a28bc5371615133628b84cc845314ac11445418a824d42ae7c7990f1a194c327941b8d621c629aac33d0bda4d520a3c6d5028d307e00a801b015a021c0bc8c1e986700d4a0d46c18ace30ca20ec2f508391ac636086b10b49359e6b394f9935e447a453c8a71526180451fd4f9148e13c451f54f989e6573a549cc6109e628c2453cc8d18ca290c3008a9289f7134c0b3811b09f6229c3e5889329f15a2e33d85af0e9e185435488f3103e20e400556858e420deab2cd659062d518e24d9462ad031b6c38c55d982865762b1fc4f52c7d399e1128e6726f559be3158b28acdb14d4997566583ea4822702c2130a7a3812b31c4ad09d153162f994c500e520660a081431031594e8ee817c9bfb01746fe564f8bfe17e42d253778f6a4dda930c0bb24c12f7e35d87bb17bd592629b8228a7c34fb40e953038f121e5435a86708fcb0654981477782021ddc9f087e4a6bf4d7c9325641844a4a8c0e853738c764dcab19c8c510d65c92b18c0ed004915261d881970a9237e2b16c39926c5589e11281fb03a2588606080c323b9586e2a381971bf1584e3d686310736586ab08c4ad28961514b31532f83164cdc96c932eaa2b105c1f740018002002409c43fbaa2a0fea255c11b0955139610084e4906f20dc48456078f5218aca2256038f321e3438b543f85ca50fc12055398a7e15fc0f9944a9bc314dc6f0481990320132356c02b2a71175e2eb97128b33166435643fd8b320ff2647c599191d067e2cc819e8a4316642904d4d8b32353239bc5990e6d10ee2cc843a833716640cd46878b321a1a936c59924d94fb62cc93ecabff1664b3255f98b325d1a9d8c599276157a62cc96e2abaf1664bae552b8b3254aa5f8c59917e1540e2cc95029ad316646b454a78b32529aa48c5992921524e2cc9492a92b1664a4a54838b32520a958c59925614bd62cc92f4a5af166496b40cf8b32033a8efc59923bd47762cc91dc82af16640ab40258b3200922d2c5990b491a3e34785130975571e2cc92150c3e067aadbc4c109cd410622c846b2081569e36d86c30e31567698c8535133a4f1c434885f2b2311649c153f78f824fda6adc52f1ab5203e08c867b101d55ee00c9438aae314d49e347fb84361fea263c553098d558e36184ce9caf180436d957883ff07fc72b555f8b2e557aab0c21f07a550863d69420a56b096c95a4bdf8e662f7aa9dc7b32a7537d61a38df48297052cbb442c182a20b026a0c6d72e3d31763dc8c5c815702ac6a04dd38156374a674c0ab19d138b60558e2c9c5302ac7144da5815636926bfc0ab1afd34560558d149c6702ac7194e0981563822710c0ab1c4138de0558e369be302ac6f84e2581563892075c59901d54aa61e092a8a2c31eb48b040ff844203faaafc59d2d150c8619095fe8eeb08743ba4ef787ca3bdaa9fd6ad1bad54ee19f95d68383086c0e0522b8c3648aaa97c33f2c0d05be1d1816e909f156c427552d867e584a3adc3a50eb5209611a8824a47b084491e551b8f66593aa87cad702f9542e24c93629e8f00447a3550781ca206a6c6c0ab1b1953a629496dca3af513c9358298920b14bc482451b8e521eb428d91d7279136ee0558dbaa9cb065c2a3937a9c27126c70954d388ba40caa66c5810aa54c9610a93c8a41f050c3d583410da2483ca3887512649530e36194e08fd71ed431d87eb27e9528e364975ea6e718bc9b9548181e60ad2a3fc37d03a9519e1cd94638a6e4d8aa28c3b11bf15136ba783b2a8731ef433854378f825d2aa16ce5111f150ae06b972ea6ab5afc9aa9590a84f087cb645421870a5c3aa0bc33b2e614ff61119372a7ef180492e53f389324fbe29c9362a7d71ea43168754a70308bc9c053e98ca20aa29e6c2170a76595a9e2c5992cca4a729e1c6bb0aa25d7a9d7c5991362030c9f653998f6255429a1c5990216594a002c67b000a1a9a99fc5990d761e4cb968ce6a64f0ddc1b9861f2bc14c162cc87c10c024c1285dc4f321754c7e14d82aea6070ebc0ea52fd8066569c1f352fb8072022a760c7b92e5d1ad62cc87390e7a5d72340c6b51d821a0478452e79ed64fcc89c52e581de039415652b98f8253a233ec7b90cf920be41788c4a54b1eecb48528d8f820aca392c6dd06291c8e392872311913eae1e18faaa3431b4c19386fea2cf062c299839915813e5e8d08f9722ce11647c351d783ba475a939c21b2d91222624688888cfb19f4ab05267843a4c9a8fdc4931c1d47962d693fb0b8e4bf28dfc7bf26a135c63d88d70a2c716aca8788d2a177050c6bc50b9866a0d045f55063843a5a12829c33d2c4140561d593ee9f5f17b4ba14fab8c8654ea4cec39d133939ae1a48d5e9ccf07ec0bf4e658bda47ea4e2c4930c762712731c827271939860b492da9caf08043d14e538dba0c42727c359057a47949524e4b832a0dca721c6011991269e15f8311061e1e4c4d34e3f89961d9c2634e3b84361c02715c7930f121c622e6c7bb25f501362e6804c9c331e4c3b548898a56222270ac2210201384ea2685749c1f18ecb604e0581762f422bec7bf0af937fe0fd81f303a9) (q (ReplayFast.packedGroup 6 0x157cb9682010416081c0fc8dab19b215946f78a450906367c0238d311b4e5b1427d848d114d120eb98801323d911fe2d78de882c72554024972d08fe120c2dc8163249a3474713850588ca39620b1c16312aa0124b96847f090616e437b924d1a5638e42328e6e82c75cb43cd89550f1e012438c85e508fe14144ee825b090616e492685630abe5cb43cd89550f1e012438c946f14b215945238a4f08920f8410581f90222255c24a8d6b0b3e10846f984bd02c5179623f972d0f3625543c780490e32141424185b9041607e49268d1d1c4e044407d89568a0b05ac8eb44838f361e3c38c8a451a0609846f7816513b911feb96804912aa1e3c2af85630f36120c522871719e211fca378c170b7e097421283f10ad9120e2dc847f80925cb44aa82070f1e1e6c38c8cf1249a33dc6688183009233fc37b8beb2e5a07e410082e919a6074466e81690362270a024c44907c212fc4aa81830986012466c8cd319c233b4678811b1cc216c467d404988920f8426184bf12aa060c105820703f208040248da91b3a36ac69888b102364b6c2d88db080930124522844907c2130cb9a895503f2081c0bf84bf03061e5c100847f1a8e376471e8165090618946fb884d249e330468c8dbd03a206c44db89b90d861b2420e833d15b1120e22483e1097e1f8c43c8e492b2d11fe22483e109865cd44aa81f9040e05fc0c1847f0a0a011412d85e51a96475c08d84828bcb060c31287df0fc61fc443c85e507ce16c46a9450592aa07e4103844907c205fc2619735009211fc2b18565141605ac35085050fb61f8c69687cb10f2167c1f38d3d0b06134ca604a0b8306352c8eb811b2e5e4b6a350c1f9040e05fc23f81830ac615940b585051a5a167c69e86a109a6236450386c3149d23662b1833d144914160fc820702fe060c2af85630f36159408d85e525b61fb42c28893095614145018a052b0e2faca4c9733141e1984505450583f2081c0bf879b0d860bb467b447f88920f8426181831a7609040b285e50fda1fbc44987dd1152189428292af086257741768d88809311241f084bf12aa060c0248d0311b2130c1208d9d2e6a33846ec81690bca0974b5f847e91b3012422483e1097e082c10381f904022364b5f891b04be21e495a87e30d5a36aa46cc033030633646768cf1270a23642f24cd7885251ba4aaccd705de081c0fc817d12aa342c37583549a17060c3c7879b17d6330438a4cd792aa1e3c3cd8cd7137e1c5266bc9bf19ad3426177929a99af4a4c10381f902fa2554522879f0f2e1e3c2af85630ed610a4338946f1cba370472c8e270e9e197c6434955a49e482c17782f308920f843cb878f0abe07e4100856103a21dac2a9476782ce4b6a0c1c95503061d9cbaa8a448ecf17840c1895505a61e7c105878f03f219c415a929b2c1a0442284c44909860f82120c44907c2130c6ee4183848211241f08d09030612fcad98d96830734244aa824105a614246cb858b19ae5c0c5228cb503064a846c441838f36081c121831704be5afc0c18955048234bc01582d30b5a246c43c88710fc61f3ca62450985a6482c3cb82010a120de468482d31a164a84681802f1aae29143b38e4d1b0233fc6f683db023608d404b96bf26a6246a6abc2d32495342e169924b0f2e080428483791a120b4c9508a450306255416987671c9a34ac6c08cff1bda0f6c01d891b287e39bc4378d7b23ce53ac12f94490ce60be4165476785a616f43b345099a120b4ca048d5704d2142469582d32542114c6f64d099a060b7c6848d0b1aaf0b4c94d4d099a060b7c16992a11b6e11ac6e4495585a608ec6ab8db10b2a16fc6ce85610aca10f42288da08ecf52c4adc424184820b5c68142419aae0b4c22483e11a060b6c1208d991b96162c66e802b2416291465a825f008a5c7c03987e310f2246c2618db68483340c16d82b71aae0b4c105820703f208043cd8955062636cc2de8767148a36ac6848d5d04825d4a684cd5708920f8425f8da91a1253dc6cf4d0985a616f4b988241802609023b3cd5708920f8416d8db3097e36a4105820703f2080402487671b3e53dc6d547679aae56d4684802f0b7a01242f08d5708920f843b382d30416081c3c7856303f208043cd85651b561c7436684c30b3a3674ac784150b5a0f9c66c88b1008221e412f950c92ab340c4aa85bd2b01255616d82b705a64a8494d8ded1a5611ac6ca495392aa254c27889569aaf355cb81c2d32415474600982549aaf0b4c5228d0305ba474465a92a11bda4fec43c87e324960c646ab970319fd474618c879b040e090c18a878f03f205fc38e91d0ae6f0b6c988570384c200ac039884d2e05355e6d98d5702ca33fab9ad735006600b466957359a7600ac67057318ac61594b914e498b623922b97c5b11cb15c8e2e98414a9ef134cb9194f7297d475e105820703f208048eb555d83065572b96c20703f205f2622c03318895c8e269923696db5c8c5b649818abe15944c0572396de14b45b9571d85b65c72b8fccdd02ce3702aecd293099d475e6d58cf102ca352a458c16702d23362287c21b2bb1135606e864323ad11ce269847109aa11cc458850e9ccb1b443d78e64ae27081c0fc817eae0701142b65701821600d4a93808aadc7006c04552678286499a6cacd9505b639bab63c167235d5b16103855f03f2) (ReplayFast.packedGroup 6 0x1262d586a72b1217ca007c00f009211742238e1b001e012422f845d1a7e349a07fc5ad07cd0126713804901fe134c711804901fe003c0c1844907c212fcad98e391b1e350c33d84fb09ea5b7a024cdf302c60124ac78593249a345a0b1c163148a15b400785ad009200c4ae683e710ea21c447087cf270a07e4ac785931b4e4d942c582e51c7253b46c741f9948a15b400785ad00620f9c43887cf270a367c43a88e12b9a01240c1878f0f36162c38a8e070de653b45f582e51b15058e02485652a9a37ca07fc00f02c603fc7058d3f1c6a11ac68b4163830611243c7855f0ac61e6c2b28bed191a31840b186c30e320c645858c4282c7158c2b2855f191a01242248c9102c61ec4042899b166e08842ba88c5188621ac44840ff88ee003c0c182070ac607e42b0845308a210b46368bf301fe329c10094af149108062b185610abe328c0c18bf308921e3c3cd821d0d861c5495c85e1138a329207fc5630ac2157c651804900c611243d884f701fe292404289a482c7157c2b1856504823232007c20b0092570c1008e51148a14141338e391be638d40b18e230b56003a0b1c1630415099e282820b009239443c782010f361c543cf8671148a157c2b282670cbe39bc37986c12cf9099e282820b009239443c782010f361c543cf8671148a570c2af85630aca293465086f31c0e39bc2258e1f1a7e5704ac984d31c99082e6ee820100921e3c2af85630f3615842b282672afe37341f9946f0e321c54047959504160d1c99e8d6508fe11c45198a1313a2134c1228dd908e627ea23fc78f04021e6c2b1855f04ce0fcca37871500921c641058347267a3594aca808f0aca55fc6e6856118de301459784d3048a37645e6847389760aac2ce85970c0d11c61a38319090611242b185e509e62cac601824517960aac6a78b0a8417060c10543f384ce08046f681830abe158c1f986f71b3a11c41a28be709e22f92238c2011bda0fcc02486f3148a099c26585610ac61bac56184bb002e0074045855f1536182c99e8d65055611c46028245179911c6278969f048a300a1f9c20703f205fc100804903061e3c3cd83f317d64be438a43f38402012426584a32d2234ec18c826707e605742b285632afe37346f696ad198a060c10381f90ac252bc6348c7b18e630fc23f87b90232060c224855511e623ec41c87f3057a04dc0c783830e5a11cc40243f383061e3c2af879b1902333c5f34267840237b4b568049030614241f9815d00fa099c6e69731148a16ac37986a70c2e13fa133c26700920fcc0ae8509040237b4b5681830f1e1e6c23884ff115e22a43fa88f50d4e1a9427c85a70e320d2c9b244f982ba060c22482070abe158c0fc8561195a32cc2698d3b02fe0c6409b932f18ad11c61008ded0092060c37b86f31b3a29142658dd5094611c4b488dd12b7a34fc6be8de91a220a1cb4585f11b6d099e02483f3010a14241008ded00c6060c103855f03f215945f7899f167252bc64e86f70de61bc4623821f04cd0fce28482010092018c3c7855f0ac61e6c2b283f3191a290c27a8c9d0e321c5495c83190bc2326c59c8c470f6e086c133c3d310ca207413343f39baa08046f696ad0092060c1f98dcd00aa5cc452285ab0de61a9c47a87cf2aba197c6f443f38a1211c46e895bd1a7e35f46f48d110ac6157c0c182011bda5ab411a85af0c2a0fcc14386eb11010fce1eb86a711e623ec46388ad07e613e2284c2010f1e1e6c2848719257237543f8848d0aca01243c782010f361c54aa68dcd0e321bac6f696ad030621341a3933d1aca39a443f88e108ff11fc353484d8306158c2b28a0509e62fb23f8c0490306157c2b2834b010a12344c0886d12fd1426024855f0aca375428480852b3e13c44d145099baa1234120c5630aca28fa100c8a72e2601242c582410a1236742af85630fe234ec0b48201148a32d412e8c16840314241008d111a7e374422483e1097e376402485630aca55346e6958d1ba91fc636185090402344469f8dd108920f8425f8dd90092060c3c785630f361594aee8beb0e3a55346e684d317da11c46ea420188920f8425f85091bb201240c185630aca090469d884d04021fc4361954d0e2237346ce84d302d2281a100c84d048211241f084bf0a12376402481830aca22c4aa68dcd09a6236410082f12bba2faa100cd3b016a157c2b181f9040207446db81b1137a2b2c27b8ac891b3090422483e1097e14246ec8565009222c4aa68dcd09a6158c2af884d1a7636740b48a4f11b2305a458c241109a142469d8183040e1e6c5228cb50486229c6ce83150df605a45f58a190d920bec94f8d88914f162c024484d8092081c0fc858b02fd1fc6024878f0f36162c38e4797843a1b44ae545059c4e141468e8d3f1c22112c72c46a18842174c302462582ce292a105c20b140517961a58c3709e62882241c1830abe158c2b28be318ca0d2c549420b8306157c2b18be509e62f9a0b1c449097a0f82024c48312aa01240b18db308920f84105820703f20804ad984bd1a62360c6d58d9d116213ee2d99736890725540b18cd92e5a012410582070f1e157c2b181f904021e6c38c8dab182e13ec2f295e51b3e097c2418a448bcb1e6c4aa878f0092058c6d487190402082c10381f91b565cb42b184d3149e22c469844fb92aa01240b18da90ac6)))) (q (q (ReplayFast.packedGroup 6 0x37de95b8dca9be70a246f7c2851e7d37b60238045206937a675182871ced37767b5828720d5376e949890d06a65b3a6ecd0f11ea60a1c82b4dd5a0b63d6414391069ba351bc6a986089b9b1b9c6b382412c1d363e1e385a50dc211dcb34441d855609e433791ed002a09f4120920b256e26c4009861f083a40342cd8135252632542108d8f0829372e115950e9b935b0c51449ef93de5b426e0cdb31ed12c3e1bb827891b32c6459788d9161d36f6056802496572cbc4e884f3165536e65a98cb7164d36de3738159062a0b94607440f881e45626d9c4592391103e8918ff109f642aa206c40d081e164ca844db1a07a3b8c12f91549b5736ac144828320c136ae871828720a936a611d82391b4f165400a84409aeb10f46ba843e8d1727244e7833313b90cae3458beb067a0caa6d0cd0905d259a26cfc2e905de0c4a6ced6672a911a3e34784ca8ba317443744aa787020e6c5534c2787320e941c68c1c982b309c620838f182936663de876a984f0e6c1c08c269b2f0e4c1cf83a115613656a9080749b1f13842654d8b8dc20c4a67bc20303ea05fa676ccf719d936261dc96930775360e05695ea9b034adc0c04d7d815a09fa258c4b109d11cf64e784f3163912ce25985528e731cf439c964e9af72c443948b529ad71ebc3814d6586f61ce467f46cd8b6a157c3664d5d8abe158426548058c5a20126abc7990f1a1c626a9c5d32eb1342e1e2820d0482342a6a7d7770199350e3c98d429a9743a437a91729a9357e438a4d47818249b26a1c6230dc134feb008a38941f04845074d3d8e7e58222b1c563019934ee323819f2ced331600d8cc49a630dec1dc4d2fa49a164cb344d2d801e104a695c05b04a1349e11381d28ecb1d7c3b24d25868e1ac438b4d1dac5634e4358834c988f1eec28247c7847208ec0098c46860f0d1c18387c7045e082a68cc53b2b75345e1a293a887e70fcc12b4d1186120832685c7390b49340e01d94fa99672ff46598c5699ff1cf42d24cd38b36334a619cc331d2a05a47854cfba8ee349267bcf251ce205a473f4cf18c5e336452f47658eca0832676cf251ce93366b58900094bf3c7c79484511e4126ae3188a5e8dc31b9437085a486d70f24139836b23ba082a4a9c9ab12a5195624c8cd88ca319543288ce1833e58aa66ec61d0419336624d89a099a716843744cd18b2a344a667c7090e1e0832662c02102b532d6af08595249932ce1968a28995b033c5f74c199dae4a1488e4aad955a0e3460c4ca7844a0742652d59b0275328e01685ad2b1532861a890e292bb02fc05e895c993b58947ac4c9b8de6417a5f9ce9b206640947da8bf3207d32467568ea508b63aaa639d1ff11f131b65f78793254930de80b8e971f62408c809901f005a30da634c67b23c9135e78e8f651eee3d1426b92eb24f931960ca965c98c31b7438b4c478b26095a61bc1b50e3d30ce0b581652015307e76196bd21bd303616882f686a30d448aa4c038dce05642b1948297e700b438f4bef8d7a2fb63dd876a97cb095c9f691df04152f8e3dc81c097971e4c3c4871695972f2c5658aa897970e6c1cc8abe976f072c0e2820a966f059cacb92fd10f200243f186ac95f32aec1cc8c3c95ef51cc1cc839b14e92b660ad820a959f08948f94acb874a3102564c17902ee158a561c179152705dc1054a4b808a1724a914a498ac60322522d3ed041528fe0868107041528ce067876882c7058c0cf4a19a3ba48b213bc27700490db61e283ad06da1f1c27c49bd82d226f2509cc4b064a30320fcc19f03f1283e23b82cc94174e7460485d10c11281e0e983b8940b19b4b3a49fb8c3a1112132c323048a09924dec2fb235d149639b8524936f0f1435a820c934b2dcc53c8b6916de414c56e499b92aa082a4c0c109041525fe5d38b9f09e22e8a4aac19d12270664012412b82a204aa47ac4f3277d23661c08cb6916307d499948ad878e053410548a9ac6657d2453c22708e121fe3618d6310db4adc38d426584ca3e54924484d868a4b3a402c18b0f520e9429a944526fa4cda3cfc0eb0551016e02d805704151bbe2c591590f3e0b94855867b1fe204641698037256e4a4c11e91552246169cb6f80330e3e13ec37783e7042221bc43a883911c244f415e86a9100a116c48c479f80c61e7a402d2930fe3117c891479fa4963b8a1a8cff122563b8c3cf87e310f20d449fd912286a31e7c3ed87cb04c200ac0b2914b06a24b1c8a284c122b11e7e02382610f3d1e8e2d591e28f3f0594015807287c7123c1f1479b8b664c8a3c7c2db09ad1c7e461929724f91c4e56794f28de303bc94746c18d4e2e943158ba88d4f18bc3188c868d1b1b9c0ac960f1a920094a4a819d04151a2e8e98af717d60c9c57c400f801e37f230bc00f1865175e00785d68be3003c60f45e5801e4f12073c00f01cd15b60078dda831b003c0c64565801e36e22b1c00f2d351586007868a8abf003cba84555801e5c52284c00f268d1416007976281c3003c07044f9801e3d6a241c00f253911fe007871e88ef003c3464473801e2eda238c00f28b1048e0078122803f003c00f4051801e0142224c00f12250fce00792d087c3003c3894267801e4852120c00f2485083600787a28417003c1064207801e1a2cab7420187625b820fcd5f90e31060e0078dfd0821058e007861b2b8d) (ReplayFast.packedGroup 6 0x21ec925803700320da4b01960d05ca39641ba8e3d1cba3d9a1b4c10f1e410d46949836906a210740c28671021e1e54415887b249600dcb01960d05ca135a415c2ab1c910da6949841d05560614338879506a2043c324864710f6492c01b83692c1a0b9472c84d786ea377471e878509ae0a1c6138f6489af119479c4369a4961e640878e4906d23934b3482e91bba11947344369a49621ec6ec8dd506d20a1c1428f5f1d2e3d421b4c45f1e6d0d4620e81850ce200649254185a532107415586590f4a1e2c3c487bd0f821f140c2810b06d20d4426b9293253632d4684842305ca236489544d786a23bd48c480b521f609844a2882a86a332d41a8929309ad20ae58c8b2f166a088c1cd936889af02d4079842304a64a6c9268d0905a60bcc17285a705230dd460a82912246455485591591fe220ac016867b1092292c26b425388464a6c92685930b2a39fc1298d2f1b423282129cb0504a643c477c90309cff46c48bf8447232246721a8d293196a108c1a8929b1a120b9477188d986ea30521a8ced3160a4a6c69782bf05d230541a84369883a061408587c50f821ef43c887890f160aac32c8cb51cfe4a4c94d924d084616f41b488d91a120b941ba8c15222e44b47f3909f09f6059c89448d9a49a169c2c9929308464a6c07988d91d5236844c28c1508ba445a754cb0504a643e4872902b1bd300b452548d9a526108c8c390f51bd22364582436980763bcc75382851db234241b48ec69cff4a4c73f4ea188963aa273fc659083a0aac94c878b0f121e443de87c10f8a06140858255196a108c94d924d1a120bcc172859506ea305460c8f93089646441eb906921423fa489a8e7f223139be22e911898330f5c88d906b22763fac89f92791cde428a12ad293196a03cc0868ea108463ad412a8a3f18323b547578f2588ba435a76ac03b2bd9306692685a725362c1422e8d2f1b3e0afc60a8fe5224200ac7924255a49a164c01d929b01e607ec60c8ed50036030412a8d3106f22a7c87090d7204e3be612f8ca29a630ba46984ed5a3ba5adc90f4c19a49a164c94d8b0508ba34bc0a68da1057e58f460a8c189d6b49342c9929b0846011c75a8ed520b6441487482851946436cb768da104a53b5692685a725362c146978d9f057e305488d913b04c2545a75ac1fb11b22c14695910521d2412c65148d9a53634bc0a696a506160afc82588d89d5f2b2c0ca8c149d433a641be929308463d0274cd2931d310da6582836923be053405396a51df13a6675784231f120f5c94d924d2b6a0ba42c98d2f04a62c1474c8ea11d8a3b5475a8e8b046639ba1b4ca3f0626070c1b483b89d5f3abc768828525264a6c770842305d234bc5824f9388ba44827c5d1df23ba0d4a7c4cedb08ba3b5a7b4c45d1d893d6e8c7845122dd061694981849497097c5254f5588963e4a7a0cc1528ae2b2a79fc9d3167a0cfc58d4f3d80f2524c4aa83b8830b107415592990f161e243de87c1030a3cf46d3c42313622b5c79f88f9026a369cb6694b906f22a7c7084f3f8846560c18983151e6a367c650c2bf182a328279ec10f0b12164c47c81351c16398601b924b2dea583417296cd06ea384471ecaa7182a01ec3434e0ba72e00dc92583191c9a59a49d882bf05d2006cb6686871c35061620e82ab25321e2c3c487bd0f8219647058ad7084623e409a81851c7a37a47308f3d1eaa0a146d38f669cc30a1c14490591b4e419a6f4c319160a0c541898f35253e0afc1748c151db244b47f392c50dea059451d4185936223e409a842315ae03cc0c28de92d9e369c6ee94b906f22a7c7304de986322c1418a83131e6a0afc1748c151bd23dcc7b282611945061609a842315ae03cc0c296cf1b4e11946ee4da7abaa369cac04185850e0c645828313253e11940c24f35847608e42c991d0830b3aac0c2908b23ea3c96130958a9c170aac3de87c10f16043c70585890b263c8647c81351cba3e2479e82851cd23d9cb068f549cbb0a1c83a845d21093966a2182789c17107408782ab0f7a1f043c587891cb223e409a8e5d10f6492c2c485930f0a39a474b8ef705ca0dd47058c2787ae309c11a8615050a3ddc78e8c691e89309e7a08f351e2e3ce40198c270e3d3bde79b82851ea13a5e1eb960d05d23cdc7b18f531e863c6c73fc2351cdf18546344e69a72e00dc92583191c9a59a48fb82e9057e01ec3438aa71cc311747b24e5d85561e2c3e084651cb323e409a8ddd24961624b0682e90b2659a46ea8e4d960a02144864e49826a23e271ecf8b050e421a71cd04d2092411271acef71ddd389e1a0833b155d388e0a692469c3f35742d24df786820cec61f441da49e10726f9c3bb0772376e1718d3c89af141c3b6441d89ae4a4c8f6801305564e446fb841d0c02376c9348ad70cde19b46f987251bfb4b24b6747418c3a1d026f9c3e10c3a3574aeb4ddb883a17ec2c447f1855604d426bd29311f1107633782ab083a4a4c90592b723da0b4c56b89b10026009c9c88df71bb60be46fe975505ca0bcc1b994b9062e1e4c3b58aa709ae37cc3f896cc9be737741438df29bfb4adc4d88ad724164a4c18a830f0f260bb417482bf0ed652e46fe96cd1c372a9c708c7f11ee92a9e6138aa7153a0e3c5584dfd9bba37f422e8e0b9eca381e1428f3a9bfb0a1c1448df388be41926eecdf31bb9)) (q (ReplayFast.packedGroup 6 0x52847f74ad39dca3b5c74694a11d6d16662cc876a8f431aecb9542559366277c4e7899d13ad060e214818282f71074070810d02160aac06f89af04aa4a4c926803b196a53442c9929502f6366463487a115a630546d84ad38f42038420e810b04aa0aac65a924d252a037c086859302f631a401d94d11b32169c949815d135e19640798c1515a51e86070841d0216095494d82ab196a493494a80df021a164c0bd8c69007653446cc929302ba26bc32c87a1184e30562148c14986f324461b825f19ea422a634c03b29b5309e9498b1709ae097c130903f2066409c1728c199f6a13ec8124b17a5263b8474d8ee51dae097476182e51d1a13ec75b47a1a49a169c94d929301e61e8457b971b0fe318c45938381162d1e867c484d70f42534c81b417b807634240bd952b0fe2029c64a4ad39dc6455481e87a18b9236522aad25d0aa91e463c887a10ce120ae0be87f180ba053c20a425581c210744a282ab01be26bc12a835306aa493401d83df1b6e164c02e8f8b082a3264bbb4255883a038408589450556037c4d7865901e64a4c926803b0b26169c415890d04aa1fc2415d1e1062a4ec402e80a7192a105212ac82b15a6095460c8a4b08ba00ac7ed4c1988ba40a2569d10508ba43ba415cf691d951fc681891111da637a487843dfadee0d4a148d0271bd2435a12ad0e91bd240b2070c0df083a0a443e0925d0ce2038458180850821038620e82910f8219c4324864724ba0f7c4a282ab01be2b5c12a9293033e1c5c07084291c19038694989b115ae1e8400980e10472575417280192d9a0dcc70d42558c8e5a6400d96b31c1a10a412a8de68823192432382ab135e043c02a8b032d6602046f387a10d621a3468e4291852208aca87829101be10742c48037010a0d462c9835085230f7c20e89450556037c4d79293052210441a9835505de0b941798db7062e07ec1018ad700ba0544a5c8373006e326401286710166504c3de8aa719d63dd48e3912288230a4494983df083a251415580df135e104448691e1062a0c440fd81f304062b5c02e815110f6492c2c480371932009417482bf0b261a1c33880b3082a504c67d87bd08722e246758ad322a1104694996f485234a4c20e82ab01be04d4148842310563254214841087bf10744a283df0fe21f0446cc6710c8e19240cf871487bf0f7c6e547f187be2b5c20e89450556037c4d788d90fe125163c5956491b30c5418b82e506a91fc63f8929306a624346ec845d1ba920ae009801b244a08f2211c5930b365a1c11e43dfa526037c20e810f0212015443d8589006e164c1ef8c99082a19c464a87910846082c05780250bb3048c2654423883a037c02a83df0b12164c20a8c9510f600dc1a880850b2e0424087842302a2477c21c84bb10f616f694984ca884707ec20e80df193219c43c89293198a11cc26543df883a16242c980df00aa21ec949803706a2327c042924b055626bc6db8353121a5a821a8c0550212043ca4694df011a497464a814f0f161e4410580af2922048c95542918b1216542c9887b01be0154084810f25260aac09a827904fa32541e280ad082a082c27184ca84ab16ec1ef425387720eec15f837a830b0c54649831681bf1074155865901e6061433887950c92037c08588bb04aa094c77a92932536493421180190b4e16f44158f412255094e20e80df021609540c28671055622ec05a86470f2a4a6432c80f325264a6c926842305a600642d385bd06a2094c68482e50521094e3cc960304a50d468c88e3484ab10740c286710556037c086810b0c92191c94c865901e64a4c94d924d084600642d385bd06a209542ec828511b220ac88b845d224d20ae3cc882a91b31e6476c8d091b423b1cb018b048bb349342d3929b252622ec3d087991d4e41d40168a4b203217645598da100b63abc83342558cb210741559299030a19c432380df02160d4492685bd253622ec07988d9128a0a1412a8c192322112c9498e6e98334a4c88d8ca304c2436c1728c1884ab49342de929b003222ec3d087950f323424b01825526923b546984945883a0aac0c2867101be042c324810d249a16f494d80192526108c45d87a1128a309c559805b1d5e419422e906a984f03cc20e82ab030a19c406f88bb2526042c92686592532191c1a888d90b4e309c2259191203637a483b4c27a0f23be480e49458f3234246d09603160a416c22e905691b30f5c92685bd25364a4c45d88d9046a185414289451a120b9476b8eb71d1a31a4772494591761e64b018e9891b33aac8c88ea0905734246d096031d51135e7c9913a86a34a4c8c88cf51eb5037e20e81850ce21924323879925320aac32c80f306a22b5c06f92931c92135c8c48f8d1dea457484480290b5a0a0c525912b208e17646cf8f3489af4a4c72487950f3203cc26b85d91e6a00646928da689af4a4c1b484d71e663e1477c8e8289af4a4c26b882b0b5a16ac840918305063304891482b80524a4c525904d08be411226bd2931e06117c7774369a5261e1206fc351083a0614338864725320aac94984231c9226c43ca88f90c62037cb4e8111002a08bc1138239003234c46358c83091a37721a8d29306a2107415581850ce2043c32487950f3221ec92580191c92398418c87171c150d469498351083a0aac0c28671021e192432387950f32) (q (ReplayFast.packedGroup 6 0xbc4170469f81be3a5c737450f81be0aac7248ada82631ecc198821b0796219448188a30a1e466cb0f97432c7e04c434f958a908b037c27b884485c3037c1708e978c022b92422d41315d50b863e080df15c6271c198821b0796219442287f91cde3a5c6bc813f0282050c56f8ae90d965d6c15b869705c13a5e06f8ae3066204bc531941315d65bc433e848d0a6e2b9cb908af09cdf037ca0995790db65552734c32b05e239a47378e7f84564a6cb6b4e6f8656492a734c0df1a7227d419582f125264a6cb674e61a89a0eea69cc32b241634e272ec21b1b5a49ac1e54e5bac0619c269cc2f119471f045fccd390ce120668e78ade86570bc4651832b17f2206406f85e10cda377c0c089c69bbf037c5778ae30f660cfc1e6886510c2240c4188ddf15c9392612189af1b5a4a645734ddf81be2bbc571833f0f665d0c57482ab15b6504c46f8aeb15ce13dc6d693990486377a40cc0df10322b9271acae91bbf478456f481985564e6c03180df15de2b8c3d99413010a106c57589c7067e13dc9da902f103243da5fcd29317f137569ac8b9906462df25fccddf0656328c1788e351baa39245fc924f2d9d375671a822b19460bc4a08810b1ba938d606f82f119460cac2dc8e349cb3042cb674ddfa526377a724c22b239d377e1958ddf0bfa328c17880df030238d64fa924d2d9d377e65182f101be042c0428e488657037c71a8ae5252638d46ef957b1946037c1958e5913ea39345c68ba70f660f34434885f01be2e344f5821b295214a45d49683150214fc5d087412b224f1a72cd57b029a21344a28c149c9b27d46ce8ba9174614dc476432b9bbe55ec08781091c9a01fc1954e4d8216328c17880df1c9327d4b674e35a52638d2722c9af084d38d621482ab05e2377c042810b1946037ca0986df1c1638d491789f59c8a2e6419d89f49c8b0cf41a089e89c732d846d68bae9c6b2bacb7885370a722bc41d88a629c471ef492e4ddfa52655eca098ca305e2388c214818101be24345d48b8d174e2e8c9db8dde9c47042c65182f11bab3934b674d9da76e2e9a651c2f105561f046ce866d0bea328c28286dd2cd20bac7154d81821623e2651cca31b3a0bc430085cd0db63604a0982ab25823752651d413194537f694c96369bab037c6ea4df795c6271c1928ade9bab2b945ae8ba316ee2e7c4f592c9048a13cc8174265971a2b945ae8ba304ca2dda651c2f11b3a36043618d9d0c021f04178871907fa375494984cf01be14a46518df72c6e4b24b834df7886e32526ead293099e073c6fe4833906636b26cec2f11a831f0437cc6710c8e192435896028d73168c9d192f485e31be406f82f11c6a1ae4177834f07661cd41e294130f7a0c646a0848309f21b9c6fb860912fe16d46ea87689a831be41788e350d720bbc1a7814d076608ac3de82ab0ce248ac0be810914aa367235cc7bd06960ecc70d8d410ce255a435c92f48ebf3504ab486b926091be671a941318620bc43de831901be0aac711835506a61be400c82e3078e38343388e0b0bc238e43c995e90e621d7c3998e45253258dc21e91a9234a11548c54e45935e174cb2684129c731da410685290d9e1e5cb0294f31781388e71182ef069938d617883b11c7238d41aa4e3d96de19f45b44e3985e20ec4711834d1c6b089c670810b292615440e94e23878e1b742f28ce71a821d7435c92f5188d0bc617895a89bab14a44764a93838628fa178c2f104123384115810929262a4a670d2652c422b5a476cb8d29e62e8a3a0cba9171a2a044ce8ba085e30bc4177835485e30bc411388ed2c1a375418c80df19c23914a0989b10ffe074cb1b874091db0bc4684960d24d21ffc670866d0bf617d41f088ed11f133863e086710c8e192467042f18f820eec1dc82f12ace386e3e0866d0e1626da581cb030ce11d062949706899b08342b084cd0e813836a7c8c0e9c17037ca0988809bab0bbc6ea8355069e37de0428e229bd3174439b84828f2f22045ca8b9117321e5c4f44dd58f8218043388d3b8c9234ea6d8cdf714420cf451d4da7a2423fbc8ab84fb215136862d58a4a9b2b3b5c12f90329adb08bc0884a9983f602cc8ef4a979b2e2a5c1cd8a989a6314ac29c8a6c9a5f4ebc0ea4d25871a2a5a662c0c10186331268bc33f0736277a67dc33f2e091fc629b87f0952b0e041cc8a94998b0f1c8ef80250416049418b4ca3a826154a600cb2706523002650c9b11a4d327e0a087fa992702142144c9193b22c841928b0698d32d144ef84f316a52b660288ad8986f09146d64c1587760ee45f9c2bf1a2d22ee5a3853314dd1fc629e8a6e8b4f42e42d3832f066e28b22d3c5a717d512c601c8e5a82a7054c25845a786820cf450044d5ac76440c22f8f5c889f02cc9f6819d0771107612284d486573cf44564183abf226da0bdc3c5041503868e9832a81bf1964079841d0556037c4d7894501c2042c086879102f61bac3e0925d0ce21e5432488bb25264a6c926803b29a2060c16980190b4e1c5c68482e506ea1fc45f98aa724de071471a8e39089e00ac52591b123d6111c8ce4bf39dc6448c60a8de920791fc60fd929b05a600eca68929318d2069493781c50fe22fcc1428c3697e72b4c60a825f17e51fc694987f11ad931a601d8562984f2b4c60a825f20663ed481294a1207d305689091572152) (ReplayFast.packedGroup 6 0x1f0406f825b13d213cc5c8973d05221b6c170425b84b60b9e36d94e105220b8625895b685231f0420f83ff082219c2132c9ed186e279212dc08100f6042c087813106fa037cb9d81e509e62ee41ce8687150907961be89f7073a1a1c4da41318262096c06f82e715de09942f0866d1bbe271c170822b15c60794a098aeb0446260c40c413181be096c572813104560c6406f825b15c60b9c5778c1910ca240c3d982650cde19b42f081e50556504c2fe85f715d60a4438193990d9e1b4456f8d0b15d20d14b07429185222bba098c25b0632037c57182e715de306443088310a1e214c43289030f6609942f08131138e0d4cba18845078e2ba438181590dce303c3bd8185056e2b841b08187031228fca5e42e784ca037c12d8e96852313c4a4e8ae884cb037c12d8ae50ae2079606f825b0522079406f825b15c604c415589c705ce2bbc3e0869f04ca19b49cd85fb0c0217d4afb90df064a2b7c36e85051b1e4ec430e80391b010b9e0f2806301be096c571833f108a1ecc60c963f193e21845748adf1062143c8f0426581be096c57189c703ca1f0434f826506621be456e426580c6327c4238ade83cb037c12d829104ca018c4fd81e484cb037c12d826505230214572426580c609940f2c25b01be2b8c18c89c704360f2c43088310a1e214c0988aef06a60d5442287b32a5a58fc09f81e515d21b9c6078185056e0b9c57083610e421ca46cc8af084cb096c06f8ae504b6037c5718319138e086c1e588611062143c43287f9021e018c155957300f602041488265068e1a32148caeb138e2ba4aaa946a84cb271c18c8ae3069a2b7c64f94c32aa9096e1a8826505221334148822b04ca096c1a880df0bd6473c6ea45eb82620d4413292930522057415580f31d86438486b825f005a409c4d790d9008e01bc3f1887912350a4612d83510262037c4fa90e325263c9486d42658522021412d80df2e2e042c1a8813104c90a46085813106a2037c12d89f504cb3d4486d845f2526435a12dc35104b6099414884cd845622c43414291a526096c30083510262037c26690db21ae1174871426581be0aac031825b0bc21804148941306a24e6c2fd8a0b04c90a4612d8e5105210f7e89e8f6b08d6446a148c25b0c02042c1a880df171a27ac19d96ce84b70a441ef825b06a221fc73f44cd971a0cec4f5425b82620d4406f865901e62e3412d89eb067634e2148c35102620aac32c80f307be391412dd29305221334770825b20751336130825d1d350a4687090d71d8616b414843df86a21f0443d8e5a86a313341ef822b06a2493ca8744cd91b2133418c82ab01be17ac1ef815d06a2133409882ab25262c5c1a7929b047208eca03814d13625b944a280170b2e0de4b4743df91b2133418c82ab01be0f7c2f5c243135e4a6437743df899a23642f5900d06a20d541a9924f0b722b5c37083de8ff7037ca098d9c8bd713341aa82d306a623641a883190262037c69c92931b6e0b941798e0b173e309c5c689eb0da2050c3d983cd2a5e1fec4328d950bd6097c424903f1f6a409433d850691b323641a89293084130663d983cc91b330642fb85fd06a2133409886b7249e49a46e588d928260aac4d780df06a60d54440941f080e359c3738c0f08920b9c2678c95021a041c66294cc992b26c4a5c855298330d442b849a5934a2faa58bc2e505e6369c58b8d9504be306481f4b03855626bc1a983551b6e3254581815515ae10542c9924c96070d5415589af160532561a982ab135e192ca008ba115ae054401d977700492e861aa8b03928a0f7a1a8d2b706a11a361e3868c91b344dc7b7845f22391bbe5d38b8d16ba2e743d98dad24d60f3220ec45d08ca3d921a8c3512532133409880df0556504c377841d223e25fcb1b91368ddf0d44949841e86a3492c3778589006e0d42377c2ab135e042c2668131010a10641a986ef1b6e382c3bf44cd899a0d2c46c822b2536543a46cc4cd28260d2406f82ab00c6021446c85e104c9236615580852826037c46c92990839236604287c1160513ae0cc9490899b1f0418c80df0556236433685fb0c021c2c2fa9413099a0d346e683c70a0a179439b8ba317522e8466f852d11d9133646c94130c020aac06f8347099a10765c68b5d16ee2e8c20e8b9c899b23642fa85fb026232b44fd8e1b0e161c44300866d0f82325494c9293249e47b49348ad70026104c26684ea99bf27ac5d184f3173d27ee2fa86010bf619b43e082ab021657dc71a834d1b9a141466f8737253227eca164e358556037c3008063282617841a382649a730aac06f8243135e4a645ce89eb171a39745ae4d1da4d636b2613c2d325260b94613416f93d62ea45d1816f150123663e0832b0dba2362195c7c1064319c4178c6470c923472098c2f101be0cac7348ae315ba04c469c8aef0f660ccc1e6886510c2240c418850f05c20c842f095510e062b7c367939c86430bc4734813101be34e457782e115c60cac56e83330f660f3443088310a1e0c8456f894527390c8606f8ae306661ecc1e6886512061b4cafd8af10afa2bacb78867d01be123429c8ae72e42298a170c22b01be504c57584f115d22b9404291f88263037c1958e6915ba2b8c178865901e6271c10d83310796219443088310a1e0b8457787b3108a0c840988e3485c339a406f832b15ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6aa0c2c06900ba037c5d1866f0cda04c406f8185035753cc29b8ba8830b337c36d8ba9136e06aa034c05d0cde1784098837d01be18044fa80692bd21dbc6cc85290d2e05bc1e586c906a905bea7989f11c762f02034c16f01be017430089f500d2061414c835104360f4c43488c104ca57d428b8bc8853301742fb85fd0c0219bc336813101be0a645e18353070a1b9c6858b8484cb0d4410d83d310d2230413284f70656595a132c48d175d061606f805d0c0227d40b782e71c1619f419594f280d305bc06f805d0c0227d42fb85fd0cde19b409882ab13e215540348d0b11021b9c132416f81be017430089f50cda04c446f82e71c164924a7988650ff2240c178816f0c86104202ec0df00ba2e34a09805d02620df406f818513ea1fec30e818500ba037c726461d9746133632394f2834f58dc33e406993e21334a79405da8260174098837d0556037c0c289f50c3a2e644f48b5b172a13dc10e868314fe069c5cd86472cae190445c8e6d00d220c46d68b8e8c83037c5c889e9172a08745cc84f705562d6cb2b8641117a2e3c451929907e2587a0d3c4f70556037c5ad81311ae64f341c881a716d222f45c08b91109258bc034947916e91a0e06f861d13d22e5410e818517321ec427b82ab16b60174098837d07f62e6cb908b8f0d0601a46d688351182191c2b9468381be187402e818507f62e6cb908b8f05562d6c098837d0c82191e29486828c8327a45c88143172a08745cc84f713ea595c3cb88bd11721fe4418817304be36b21fdc0df13d22e545cc82ab16b627d46d280651cda2e3c0348dad106a23048314069848609148f08b7480cb037c4f48b95043a2e643d882ab16b60f0c27b8939126e27d4098865901e62e4490786d100ca01a429b90630eea1e5c45e88b911821a6c34c87471b42179c4518831119a36b4b0f864107f5187606f818513ea0174098837d07960a64a79861d0a52191c341c7bd28721e543b7464781be27d492488611062219448187f929e61ee409882ab02de190c2088e6d0dbe07960f2864716c62ec461b8b7e8c8f0e743a891a114f5190e3dc90bb036a2a34547875123350a6606f89f505562f045af89f105ce1ecc10d8e6d07a62eac430864301ba20c414c8243048a47845bc461d81be27d4098837d29e614a40ec82f12af64a6a178d4f30cfa04c41be80df0a52076408582f128020caa266c53713ed0f2e06f89f50556220436f8e6d04ca2f045af89f116f22eac122883328f1099692488611062079427b826513c107965b08b7d048a38e20c2c05d194505c65b783951511017606f8171171a037c0b881e501be05c44f4805d17320d4c1aa8319079629fc30e8b910dce05642f582ab01be2d6c4f48b99026248f41c888b9170220c40c28243135e36b4266461d81be17ac0d3c143043a155c15580df16b60f0c098923d1a3222f446281a711462024b0f80dd07e2133694c8b8e8797037c0b889e900ba0d541a983c7099a2e441e585ebaaf62e6a1e5c0df17321b440a18227043a13dc3d8855705562d6c098837d241e018c1e58d2f202a2834a008b81030e2e3c3948faa8aab27dc1c289e682e301740b882ab0aa916eeb1c8bc28aab0d4c1aa82e51c1913361a98159078e04c41be8227099a0f2c0ec8107018249b42038426899b089c084807b01022912208ca85073a2ee20b8d41302e10f2e1e5840d936207421e5c0c1018607147c58a3e86a31ecc3d68bc882e3017470583550632037c0b882e70cfa53cc1a885291bfa0174098837d055626bc206864b17422b5c6ff803b1a9d0b9e70582ab01be2f045af89f117660b9c3d9821b0da20f4c43288611146240c418961f12860fc46d6929917550d4618c805d06aa05c4213831900ba0d540b8805d16050cae246853717610bc61138d2e82e3382c098837d01be018c08582e729e614a40ec81712af605ba173cbc113e22ecc3d9821b02864eca0b8d24910ca1fe4a7987b902e20d44a3841e5a8262e520d5c385170505be4fb839d136901760b7805d01be504c5d1416f81be01745c681e5063253cc29481ab0db6159c02e87c102620df406f82ab29c21aec35f86c30d5e0d34b0792f51c1a1414a0f837116da28340b742e197520e7454041ab8ace079402e831902620df415580df05c24a645ce88ed171a2d744f58b9f0a524924111814310d24f7c0c381ab141a2a02170c05d04121f04b72855485230e5c1ca8a8e83cb037c02e941319be1f043c881e5223e0c820f2c0df2826337c3e096e50ce2175c3238c8e80bb1f0406f82ab2ae607945af82e100ba379c17382f084b75b943b5405d85220aac02e41e58f820aac0f2825b1bce0bc6213832b0851096e0f282ab041201762138429135e1f04b72894524ba19c4ab485d7082a191c17885bb0b4a0174344831683cb0b9c084810f00c6155c12d831902620df415580df04120f2c94c81e513d22d6c5c88b8f043a0f0c0a180dd28e21fdc41887d71b5a4f6c0c3835d048a09a41058b8116ea0c0c1b943cb80f61f0464c867083cb020403d810b021e018c098837d01be1ee4924822329e6219429487f903b25cec0f2817302e20d460a181b515090cae20285bb06560d1c6e6425b84b60a442b842e1878e34141228b788523020403d810b021e037cab98b9502620df4b9d8bc3073a1a1c544425b8ae2) (ReplayFast.packedGroup 6 0x18ca195c4d50656118c7a943cf900e32ca1e5c12504150e8e2fa87c107fa506a1bfca69166a0e7458c435d8f821c5a1a8cec508d63b4a195c4d521d90c866008a2e85e3085414c42abaca24bd214cc7ad079d0a462d0861f0ba208320f2c53703c909961328e7b08a23a0a132c46b08a63bf2128c68f099d088e29b8539156107963d593310add06ae5b9826516d1069e1c59536830b0a44b2a8b9a82df0cdc3218b98826302bc21f40df8182030c01240698776229c1da406586760c8c4f2405d81be04c41be805d15c60194034818515e205bc1e3837d0532069c56e81952cf101a606f805d15c604c41be89c703562bc40b7805d01be06ac5788ae305562b6c098854f2e422bac573806915ba0dfc1988ae124924af42cc886080d3037c02e8ae303562bc42a78aeb0f72086c03283c702620df403483d32e4a0c645778c6d0dba1792034c05d01be06ac578854f15d62b8c10d806502620df44348861118220c4287806902862ba48f0834715de211419541ab80ca037c02e8ae3055604c41be8397073a0e1456e8a6315c2089c0ca82bf264e0742032c05d01be04c45718065030a2bc41be816f026206ac032418584560df41cb839d070a2b745318ae1078a0654b13864080cb017406f8065030a4d3c578418581be01745718131073a5a0c531417182ae28fa032c05d01be2b7c4e3814115c60c9410d813106fa2bac924886910c220c4032806902df298c1c18ae10e6a0e542088adc80d3037c155805d15b604c4b908ae727b64f7c134835d2cf5019606f805d15d62b7c4e38ae3064a04c4578839d14c62b94178884515de1f04300832080bb504c06f82ab026201740b7817100ca2e545cc87b1030a07943de8b69066e0df4104822300d21784336825114fe085c1c48b810e6a11fc3b786cf0a525722128c1a729264a9a111cb9916d20cdc5ad8b75069e09140a58251205d07965cc8b69066e2d6c115837d17360e2c1d183c514fe06540d38b75069e34ac122902e834f053451f8ca6830b05bc06f806502e22e5402e813106fa07945cd82230bc22e643d8822b030a29fc1a888bd120650440d34351842e0caea749656853305349a1884c8447037c0b785eb03cb037c0b78b9500ca2e643d8817100ba04c41be82ab030a01a453f85e1042e49041c888bd1702240c0d3814d068a269c9cd92c480d3037c0b780691719069e5cc8dd52aa22dd20b8c0df02de2e5402e822b00ca2e642788b8d293e2e42032c0df02de01741208b69171a037c098860100ca29fc1d1875f173505be09880df065607942f0866f02de0a64321835102e257a439a83cb04465c840d343cb96de0dfc5c241718c860df43b7852929e615440b84351853205bc195813101be155414889a4853305bc0f2866f0bc20cac02e822b02620df406f82ab06a240341e582992e424d0c8fe8dd5034e2d7c5e08b790c8e2eaa14cc37d1746088c6ea833d17120afc6584223844653cc2948298879704c406f855505c10d461a8813106fa13340f2435182de07942f0832b00ba08ac09880df06a215542dd861d04460cf41e9870129e621943a894111206546c5bf416f83ca0cac02e813106fa037c1fd936112fe053c6a986090b6a0f2c0b78d990e6a2a7a1fdc1e50656017406f83fb12fe053c6a985b90c110fee0f2813106fa0fec266d5e908231b246cc43fb80ba021406f813106fa0614195822b0b761874278949d08210796195813106fa037c0f283fb0d06190c34684cd02e11a3619586830c860fec0f2813106fa0aac06f84cd16de0dfc5c2940725791a0eabd81e48c8f0914a8d88371b59166613496d887f70cac02e822b01be01a44bf949d00ba0794034832b01be25fcabd822b055601e403f83fb223e26bc34643fb8656079403480df2af6190c1558e2307f50796195813101be16642aa85bb0522269417080df06a204c430e833d04460f4c430883110ca240ca79852900ba08ac155808523fa10a495384270e2607941f49255080310046a64643865e0cf45f54641947e51722ccc13101be166403482e08c3b2a341ce8bc88b330cac02e813106fa037c032897f029e0f2e9a1926480cb019402e432b82620df41e5832b2bfe1aec6cc432b80ba04c406f855505220904195455580ba06ac09843cb82620df41e586bb2da61e4c6cc43fb97462d745bb8b9d2492091468e43cb80ba04c406f806903560b82195cb7304cb0e7453c4241869621fa0d5c37d030b4d0cb13926482df2ea41cb8b6a80d301749498c9280cb0214670405da8260174337813106fa037c0348b9500ca2e6c5c689e9043a178430095e913ea2e643b78d9909ee1ec4a52406581be01a45c680df00d22e542ab82ab16b60174337866d0c0217f42fb806507f639b41a98b8f078e1b9c685848317021cdc4448b9280d3017433785e102620df406f8069030a09940d58c3104821fec14c852929e605bc550869705cf1cd46cc429986fa1dbc3b887350d2e1c045c4424186fa17d4aff8d990b321c1c1208a9e84cb27d419d832f0bf617d465689e283570614b90805d02620df4034866d0bc2037c0d587fb13d6086c0d38bc10e021a5cb7941ababfe366438882672c6e368a0c2c0690262037c170805d02620df406f818513ea0cec19783230aaa278c4f286b518c9061603480df1746037c0c280690ff6)) (q (ReplayFast.packedGroup 6 0x5ac74a41e386a233241a885e103c610ec4e8821d16562cc436d87b50b9a2cd458c88ed873623b221dc1e3165d0fae634820114d509ee4b689490c5e0874279866512d223bc36d88c10b9a59244b841e3a90209ec2ff8975082e2a54500835109e627fc5a083eb14be078c03b843b167612f456b9271231a2d2254ac9ff12d925d613d835112ea28064ff89da92eb1084279897516821b6c1ff85cd0b9e52d488349758932280213dd481169e0d444b5862f12ea105c13d8a5fab9e375a4bacb4f0bfe0d4421089750d8608f49268a5d802a005c16591ca92eb0ffc13d448d891a25d2500cecb02ce3f721a8ca0106a1280e317928094034a4c905842884f709ec88349ff8c5e1264883498d995e2d524a8c27505590c7e18f898c926f0a7cb4c48eda492219c475886311c618b448996bb0ad2507246cc8d911da280419189fe91db0cec1948bd2902335a4a83468b90d22304b24451581c60ab21a8c5150b4e1454476851506a2169c40843518a2a24dc1a88a0300ba254451b868b0a522a9424d8b0a940728ec345860b147217b4949929b2d4d0d4628a868b1406017452e929325360d446764a5da5c601ac27b899294071454345860b2c02280c64085ed1da2059c7ef4a038a2a24dc294868b2c02304c552495faaf20ad228ad4090a291a2e34590b914760cdc50145dda432476427384e90bba481249bd4092bb1244e316866491db5b9c408d21f04751a2e4af8b328a2b482c38d44d58e3210563e082b48243048416743dd926e23b434543758c5e52d2195c32b09aa43a2183cb51093e25ba073c0370b161624949924b055a165c1e483dd06a6039c04795951b6a397c0878db70a2a0142073c3dd06a60ab492582e50b12165401b92932baa2044085810900f6039ca059371280a1e241ba88f90f1a01741e48d2125760c1c154437592260dd2073c0372baa2044087810b00f61a1c94991ed083e04241ee8353055a0f242c485970b26162c20a87710bb2132c2a280250976056407388f8882b01ec15684cb099e33bc2a98773283e1052408d29310210f7692582e5006e47b42c595d5068e58ac1ee810b011e2936a1b82b487bb00dc8f693012c560ab42c485970b2a4a4c1ee808f1b6a042402a89b7908a0aa21eed62b055a0f241ee8109021e01ec4db491386ee09cc48943dd900e58ac15685bb1bca0ad407594e1055209fc28a8376855f0f7426542ad855e0ab2508d2bb0ee5283e61f85ed1879278e24c8537190d0bc61ce82f09247503c29f8d5089df01744f142bb924613bc15d498b893a5ad24c4c98b093612344c4498b999a262a30ec61d12a50aee15d917d08ca3e02505c0eb27d127ee317828e93ef166c96993e8855f017415749b7855217646de89b693eb048496b49b78416176426589b715b127c64f88f81036a3c7a4f8c1b703623fda4f6d55b0ee50a3e05f828e93d31e9c401477583f61dd20e6c1cd038e082a4f3c2cb11f127962438dd70c9e348228ac4cf0a2a132a4f1c0350b7603220e4c1c90386082a4f0c62f1499272e3cc8d42938b164c98d43cb80664c82090c121079526de271841e934f2a8c55695aa934b1b7438a498d93960c6c4e74983832e151c693495f95f60ce44e8433595ca2e9c2f68ba4863f0cd418f494394be336422c846b1fe524e630c843c926f2da44f1833b15b90b2e26584cf14ba1444adf417bad5e1a24092c125024205ec16545158a2a12ea48ac619088523b619a832f13d1236619a832f063a284238bc7bb0e2d23365118a2b092628a230cc61919b91a2eaf989c68b4f169c34588cd067e59c2466cd87164922c6623834c914f14141f94889938a288c2798c4291030e941cc8be08503121c242945503ea080c140487f8966132a40cc61f0c36333a09ac819026921ce8208f2e909b14e455f484babf21732170c2e11719211e89c8f9b0362400a422d45518e5210e672955a8fd75614265406580ca37da3bcc9f306762bb23b0c76113b61fac59147618ef21d8241bc59b0b2a181a41ad5f71cbe4ec2419c0db18920cec2e747578eae317a40cd45523fd01960328b75065227a2408c037256e576c04348078f261e2438a47fb9ad2122a3f5c33f16a91f5e6d8965a8e3f1ecc38f47bf899e132c29f84ba8f2f330c88f477f9a3e2f123bdc5ad1c020f9a3bac1f303a11dbe3e089b68ebf13cc9334747891e4dca38fc33f2c7d1c4e16c968a8e0f14c4b09470189261faa37cc6f92cd506166cb81848df30e4c54a4205840a283a377c0330e3d1b7e29896068d6b1ecc8d0469f874a245234dc5a12abd1a4e10b924080971a24025468f829a21322a0c7bf0a81092617483670b2e1654b51827e846708cc124468d891a257a04ec235013904561e081148d071ebc9a2451b870a146a323c2252e21190612f88108c3b124424d89a3148613d46464223a8c2088c29c8537067629d22f8c341131917ae90e824f0d2516ee00a928a8b331dfc8bc8fa708be46a22b7c9f52df1111e223845d1a89111e87f8447220d155605485f08a9f45e48b5846122ed149e26584cf0a8e12ea292c0152dc5047ea9e956b023d114e42587ab18bd10fe229843e8a1f1f24a8844cd908618ca23fc33f14cd118e19e833b148d114e6e4833b0682315a21fcb2116a20cfc4ec44118aa6145426543fd8a4e12f429243fb90e6) (q (ReplayFast.packedGroup 6 0x175c374428b84461c6c03a835125260ba4486921d19ad088e94982230cc2182a111d24f06a21b0c1468d57084a0ab415a85b92526088c30385d31089088e03a822306a20bdc6ab91ed002e00542dc83430bc2078c2fc9293099e1a6c14585290b4a204413a883305a247842938c31154e4d8c627862f11110a361a886c3044616e42ea860723da004c9c882a31caa4bfc00b801506a238ac17b82c30b4a0ad4311828ba5260abc16588df1ae9088e1a882e906524c7c729826905ea38ac8f680150b724a4c1be807503c6113413f884b2bf20eac62e8c310516088c19084b32db618c42ba882f051912ceb27869509660aea226c32904d24a4c1be807503c61884226828b0c5e250c0b48a2a889b0ca4134929306fa17840f1827b051a20b4414886711ce513c515844d0cc90ca6194835105ea355c212c2ad056a038c154432986a24bfc36e8d9f04fb2b5c15a418d800201ba0b8c02d00dd01d639e95d30e7a0634194817100ea0d44949827d0d86220cb53427da52624043b694d1004e0b4c13e84248edb16b42d891108e7b06340b8871b0eda28ec39e8a388edb06342b845db805a00cc745427d8ea60f9c43c87f50bde1db44898289155506361a8818d0b6a4a4c36186a10c1506361948351249e1d4c8f680150b720bdc2f0817103c6176c30588370c0e38ac1a195f904fe09f40c6836f0f4a0ad4a5c8c31144228e44768a3c8bb716e494985db0d41244e7f090e3036204da480cf5321ae0a2487845db86520d4492787530b724a4c17b85f90d364b348e5432982e201d41a8832925260bd4174871b0bb610a4441ca390bda28ea2edcfdf21de444c27d9096865305c41a8929323da493c2dc82f505d2005448085db0e0a0ca430245db86a20bd48f681712526493c1748901002616e42ed888306a24a4c17a82e923da009c375835105a61b044894883a5260d441698171249e0bd417491ed004e240400985b9002a176c3758913055a0b4c492888304fd2496375835704ea593c33989250b624a0c7f19311213524968798fdb2aee424a489d1152132523c87849019bb2227447884fb1fc23eec1438f1a91e3426482882871e8522be30d861f04cd1f7e7af8f631cea3d4c7a186f323851db67af8e7504be3caa3a9cdab1dee3d821d6ccc906a10d0e5f787930b9905c61048351068609ec3b683ad183e0a141448bd519da029401d924d29a2165417b8d1306de0ad40b889e0875b0d441a1827b0eda078c27b875306a20bd41a1827b0eda4a4c0f184f707620eb43ef80b508525804b0c8abd184a133c3da852912491f7e13d8ced050e2f5495d91ca8edb1c6c6cd82f50fbd0d0e1a891ed249e16e400a876d0e0a0d0c302476da3da493c676827b050e2f541448c1f002616e494981e309e6176c45788370c0e1db49878d5303e6044415a48afa526493c2dc91ed002633b413d8289183e0a1c5ea835105ea0054a2385db05d222bc13f95f92c9e0eac34a84b32ac522be949924f0b7247b40098ced04f60a2460f828717aa176c441c2ad056a0a7413a83b910a3089c08845db86a20eb42e6884b056a4aec36b88371022176c210476d98ea18b463846ab814a03320f1c1e3087e1aac0f180750eda295c52c85ed0c5e44423efcc1f249a0a24676476d84f61aac94981e3085218bcb0046a5a8ee3b4c87886a522291d6e4418cd68d57078c30592930cc316e4350434399da09ec1448287183e2f54194c36d04fd078e1a88cc9065228dc1a886c303c60d0c1948a5b14ae178437580750bfe13fc45788ab0fea21d494984cb0d5612b452886611452290c5fb8a168d570d443618a5b0c5a0b4c11e924d002a005c01382cb19e23e5c09b927d017e3e120f1c3430652296c52b862d0dd60d4436184ff115621d494981e28d4b1db433d909886870d442e6832914ae1e4c35e972b17de14a41be83b1075a270450e8a2903121edc560432980ea0d4419483430d4a0cec62a86a5067631640b4816b12d91a9663f9281087718b464143438b9a1b64b854329868610ec2fc85ff06a21b0c71580751abe3044194972b195a14a42a8837d075a2b446178c5518625d24b22443b80ea0d0c6af8a0306760ca45fe43d18d5616143524343997230cc65c928083c73b4c88a93e721e101d61a881e30686263421d83d113ba01d4364873d8c5e51da03ac1e307a2277421d8343131a0d4416989df0c5a126429b94770d2e1d6c39e86fb12023c4480780750f2f57bc09b473da8ee4444769910f1fc217a42618b3721e110ee0f18343131a0d441e889dd08761bdc39e86c90c5e1e5a39ec9dd0dee263460b96e713be18b439e8797893246d239ec7050b6a1e5c486443b83c60d0c4ff898c87d716e497743d183c60d0c4c683d102d605a43178e9487a30d0c0f18a0313190d0e0f1843f169e280c4ec427b98664a020f1c35119920d440f1896904f6276c2798b410db617345ab8b09164651f46e1941f243a0f445898c2b16920adc430818f247509ee2f0896906a209ec3a185cd0db618bc24c866511de23c4460886b06861cf49e5820113650d0e24c821d09e65d9c29c83ea84f718bc2f0896903c61bac1a882d304f603cc21d89df0932244c78188f100ea21ac3ef83d110a20d0a13dc62f09323c0c13d816b120214dc4ef496d8c5a3a524b4c1e3169e18bc4ec843b82d2) (ReplayFast.packedGroup 6 0x111c514455f86720cc462b44b59eca41941439122895f2fac5ee833f1411111e1998a5887f712d471741e58c621ca40f243b78d661b142d243a387460cec2f843a3929e0cf44ab432188c6288a18fc5b107f60f9a13ec27d16322bec1998b3285db236418f94b6841f2d44590833315f907e64b38cbd12d505ae22390f121ce43a2032d29300c901d66ea96fa80cb07e403282b5055a05ac03a822f27a6083ca0280b50a7e15343a0406580ca10a20fcc0750642019617680750abe1f0c1d185b707de06040098065106e0ad4afc93510986525a032c075055a16dc50287c302d6082402e85f5281e30a4a4581f9098612f40fa85a1292e38ac30186dd114e104c03293e928aa4b347678ecb1d923b1c1db8ecc874701d42af87c3095e01d42af87c302d6082402e96472696032c2bd806507ba1b7447c8619074515ee06596ce8aeb2bb43158af08abf0bb40b580750c1601743e2964718524cb42b78ed31d96032cb7e42eda5260bb2211c45921f90bb6211816b030215d20b5c07502d61f0c17684afa6e20ad2176c16b00ea1f0c5fc929323da005c90582ad041205ac03a957329160ad40f981f50bea0e8c2d0855f095e0bb436592fe8abf525c36d87be8847180403a82f5aae60ad2148c36b076905ae2af8075055a05ac13d829082d701d4156855f02d60a4610782b482d701d4156820902d61f14336920903ea0a448f685b9002a4bdc30482a9288e13e2148c0750f8a48240fa81f30cda0ab40b585fd2526482c8f682f5002a005c14882a925fe367c6a186e705950a469498421241605ac17a82e90bee17f403a87c5241207cc33682ad04120a6c1878e1f08460a422afc16b249e01d4156827b056a4dc4a0594050f1258540e783b905d200ecaf680cd014a0dea0b5c18102d512ce156820f81c635b20b5c20f00ea08bc2bd854d00ea083c11792090f121e2ca0584b300ba157c2d3890d0ec226143178aa722964554771826102d5157e2b88acb0d4e438a259c20f00ea0ab4071822f249e0442107c075041e095691f82b4841f083c03a854b04a905ae37d816b13b9083e1078075080f0ad4190c2ad04f71f149c94255a81e0ad2107c075041e0ad43e285790a7e032c2598ced04a9083e15a8209041e032c90580750f8a15e429f920903e60ab417b92930b72132c3f58d530c121084b9484e1127223e2107c5b500ea1f14104866d055a1b342bc82d3098614fc25f80cb23da0bb400a8599019601d43e285790a5248240f9820f04f6362c221890d239509ee48f8aa7064209ec2038a61145a294c31893c6880f373c19e8631129e26e405d8f7486a33ef478e82871fe10cde1b583b280c3101c0304075830201d219ac5d31a5909f63218c3f066e2f6a0b7c64302de2da203ac35104fa33242af859f04fa01d42b7929308520cd4885459f86a209f4664855f00ba09f403a856f1d9e15c4614455f84fa0d44664807504fa15c46ce427da49e4a4c13e859889c70f8c6aa4343a8aa0ab213ed29300ea157c92785b90686337c30385d304fa5d62257c6b1115e4fa21a1c42106a2167c36191ed002e0054927855f13ce1b0c2658d571c56493c36d84af095a0ffc27185cd2c9e35d41a18623056a0ab414e88508b3f16e4350855f80ea0d44337855f0aeb493c2b796ce8abf1804ad38cde896702fc05e8958889b02f436344458c5e1902145c65705150eb64b2849b165d01d694983ad00ea16621d6d24f075a113403a844525261f5c8754445888a15c2226c4450ae201d492687d7243d11169498075249e1662194c05d01950a2e07782a8846325244b7833f12c5088e29492de80eb088c22296e71b620d4403a805d04120ca4111844528de08c416192930516113416987531bb2227417485db0fbe23c4352948f050e326a226c2c305ea1d4a118d2932ba6493401d85932a4e095c60184cf039608c2194c223088a51bc8f0890d25260ca4b674445a5260a2c21443438996133c270967286530a2c111857128de0a2c03a91e106a249342cb95d325260174b728d03019654a4b8d8cfd18190a2e8f68017002a004c92785b92526088c03a805d06a2082414592ff25ee0b0c9c884210652254c2cf877305960bd43a980bd087e126c1ef8def2d990ca62dc866f0bba1b9c22685ea851701d4336866f041247b400b8015249e16e4949822306a20d0ca3785f71aba1694194828b04a20b2c311428b8b7217dc3368209252619bc6ae85a5249e0bd4176875305162432194d46f0bee0ca21a1c075041247b400a924f0b724a4c11191e10686132c25684b3201a18246e882031352111447c44b3899619b43378d5d0bee10842d284e1089b186447c44238cda19bc6ae84cb0b4a138430f84828687493c111835105ea0d0c4868752868701d41a1924f2526174c4228422868719bc33682090abe493c2dc929306534b3447c43219202438c86e8c1f1fb216c498e42c385360ab2145c30f04064fa4156422386a21b0c03a871b0c021f046ab8e2b0a0a4b2403a83510d864a4c3e0871b0e3247b492786db14b9078e13a8a0a80eb078c11183510d8601d4949875a84f705ac0b4827b19da0a24746407580ea0d440f186c31219078e14583512526133c29482f705860afc111871b00ea078c3b0862f093251dc13d92e126c628b2161c2230e36243403a428d841a)))) (q (q (ReplayFast.packedGroup 6 0x4475f429185220ab2056c0ad103209fa132c2651095078e0f18c5686df44ec81b825f1db50dae3538a72866f28442f5431d80be0092128d10704573c0c13091b083c7312c2498c5a824f0cbc18e8b74810b0a8c688407f815a0dbcab6812080f309440858127066e260c7338551045605fc128810900f201fc343964b010a4a4c02e91dd029a052415685532b06113c2b083b506d6078c21e433784a205dc093822b02120824a49820a84a33384093413d9576126455c4127824e042c09e42078f06081c8c085af22fd081e2d485ab230506ae7fd82df230504f609e8064830b06140d5413d824e041c1159293027a0824214805d0842174c93185d9293a081c1568f8f0ee65ddc165413d827a049c949822b02ba0174a4e817d254e052401d929b05e608f417284cf0996165c12884bb081e15143604251953e4b2c170413d824e042c09e8064829705c4016927a827b3424093c127027a080c08492c4827b049c11592f10a3e01fc093814b027a4a4c115924b10f608f417b84cb0b2e05fc61694d9029e09444fa82ac8357211c0d5413d8a3e021403f813d024e4a4c1158109115a0cdcac185618d8621b22a9c487016217aa19bc8ad07760cdc0ed8e3e895f0174257451f824e0192155c2dd2a0904f609381fb0279049e6e58177024e08ac1048980824f372c949858b09960aac09388f88a331464098438997020e2453f4515a7120aa414594748047370401144eb95f22e92270c5b32b8912be93f8484870f0e1c3ad4337855a0cdc73044838412082a0e4c209039110f621e8bf0889f4774626931f0b3610f42274411a9364aec13f873b0a3d0f8e55c8c3b22ce31da088c51502210cce1f18bac85c703944f242ab833a13aa146c193239a334c48a4277969e18ac5a940cf819e08ec2fe92c2840f20ac2104155abd25b92067c155019e133c2a38277256e0894265939f254e52cc2108481001e3264103427782aa133c0678547044a0d142148791055a0ccc04187530c9a15843b58d50819f055426584cf068a591c06782e3082217f413b8d01095a0aac2a995e904120ab424184e108420ccc41b427782aa133c26580cf082217f42fb83452c8e0d2c146807d010609dc3de82ad079219343b28d5d0ba109de43f883328d20ee413b85a4851b055426784cb019e10442fe85f7068a591c1a594b3084212bc3de95e90cda0a32257c87f1bd2154a208d647128a10a43c882ad02f205dc041864d0eca1042067c1550996133cb2384af0bee17f433784ad0aa61ef4067466f82aa133c26584af256e05549cf842123da004c00a80172e460b2c70144afac8e5b942148791055a366425742078cde081a0aac2ef0dfe47b400a82e5249e18041a980e7084217f40aa941f17ee35420aad1ed002e00540099723059609440768e030ee605540fe8b0e8dff10a4ab486fe91071eac2bb48819bba5b3220ec41d1c2120de03e8083106d12be0bc8177010610462089469095d21167038f84862f21147b9415593960c5c10181551c065c8a428d081012e3e12425ceef1dce116473c484791022a5a14cc39b0531211673b825f1e5920de0128561804215543cf428d8ac20a32419cdf30aa520be50a8a228fe301f4b2945b78b6e2bf2389c7f10e2629d2416c21f26de03f2408d14f0de6454a38ed1490b9240e2389c53916a51b8e3e1871c8bf7285cb4641838bf6060a201c40314251a96a7386a487430a14389438b87420e2a202c6e308090fee2a383fa901f1eb4ba642a78c360a9a3f5c5291239113e00d844e8fbf0cec67d47d98ab639921fec73707f9060e3e081828f7f0cf468b47a5843a23d23cbc2db101d00162d980048c6f18dc31c88c68d4f2d2c2978b5088070cfc5fd439f88061a9a0ebd3ed03ad0e1e1cf86f9070e2a721d0c393070e0e8460e41b7836e211a3b6c57b06251dae4f6828a8e7b1cf424d849912f11d6e37c8bd71a4a2da2153c2a726191d4e0bb808314911cf64bb849d177d0f3e1e7849b12991c6603e8024888f111c24d894a8def44048d586f70df646ca273cd4b22dd101620284e68dff118c1a946e1832602ca243c81b090e194c20946cd80a64bea363ca6f14e613c453540ed8ee626bc07646c5894659b226ec4f50da2050c55a84dc8d67059c03941b7836e4b9a358c22d02f91a9e074848a8d4b549429041b7836a06dc79140738f2e01ca32ac6551fd644fc16d90a28d432d645a8853b14e51a6e8e2849d0932264a332c7b10dfd121692884992dd103b6243848501da2aca32ac6551fa60b7c863465585ae0b6480443718caa1992182c7d9277107460fe81f503a107fe181830506e207fc1054695987a321c1ce8aba8ccb262c4cf848f134103a607496308cc334c445d4643acb20d3a311c3d507b645a21b8c20b06e2048230fd1df062d181eb3f961e8be35dc490c834e834717b43324127824e068a092c125059917aea2a91d90515118e1a280e686674cf48ec841e82df05bc199432188c6312c1a083208bbb2b943188b3484b71ef412d45db9a42380a199cae315de0ccc56e45d7845a473a067c0cf0ed5163e370939c85c32b2c17043a392ba163a118c3a30461173636492308b6f2c841cb8b528b3f19e48b144959512256c24a8a828a9f153c22d845d236d15ee1018a988abf07d40e944af81d6082a223c4af0abe) (ReplayFast.packedGroup 6 0x127c585942710d2219c3f482450cd62a0a122c8eb028e26d403c895b27ea11b4ba2409d9502051c4da814f00c601e44ad925b287a2a0c1f88d59111e21ac0c08319284e29fa03bca81028e26d40a7806300f2256c03b809d0db6331c1f88a8f28962a0c54382451516356444388b9197e1ac4544424587922a0204ec147136a5dc436d809d0f764cfc26c8505041a29e40ed8a7b078a29fc53e86f907660ae46c241f794fe07dc53d8147136a01e44ad8221048a2a3c44188c510d623f453141f7828e26d403c895b044209145478883118a21ac2b382b1151a1b740fb8302856329fc0a389b500f2256c1108245151e220c462886b08f9091653f82b114c619f419e824515190ac65318a7b14fe0c8c33e42458dba051c4da8349293107de53f8147136a01e44ad8a8f030a50845f98a7c828f091454581f71512051c54787ab043a298c53f868b056109165408245151a0f2604e9436848b07dc544884b14fe0cfc0fb8a8909ee19f20a3ca81092a051c5468a63068207dc54487b1048a08742bb88bd12060f2454585ed1ad61e047ab43c983ee2a240a38a8d0f62091410e8577117e1f9c531834100ba256c03594352779051e99f809d0f760914104820d0db62a142828a7b0d765cac29483c9117a228c0a384a30b790f2612281f715124c1c53f424594c607dc544809d09ee13cc5468a8515021eec99f86db0a0a083453d83c91a0a091453b44978cf60464652449583ee0f0e4258a8885630cec1e94229843613d4368833f2a6507de1568a810452256c531806b14fe0cec10d81f7150a050c15881730ff221941e987ad1aee2a3a158c22903ee2a1427a8a8d266a2a2c300827a845329fc0fb8a8500ba2a2c3db8a63067649cc43289032ae63ebc54641f783ee2a2c1148a8d150255cc4ad809d05622a0c24b80d714fe1edc1e141f784522a3404e805d12b61b6c3e1948b0af2180c0fb8a7f0a52128c10687210a262a1c24a8a7d031e19c428585e5116a2a3c4359420892b1dbc683422984522a2c3e28494845308a453f4495a6e2256c5408a7f0f6602741588a8301ae12441e1d41714c508a604e8a81056208a454142b187fe12e4b32848a84530cfc10d863b056208a4547940b12b50ac631d848f2cdd05162c08a8a813b2a040a28a8b013a34ec546409d813a15ac03c81451516591c24a8a8915060f0c4ad4145813a1e340a293171511051632c8145013a15ac541807912b6125c1e1422981ae086424785a8813b0ac45458229136a02742f98a830f1a18d49b8895b0922086406b8a7f0b530cfcb548b2910d21fa444695f102010ac611489b5013a17cc541805d0c9a256c53b8d77281e2a3c29f8a7f09221e9c543833f279e5582114ca8d1a7605165468a8b04520ac4545878d00f2256c2b58a83092e4c5c0a2456b8f32508c32b4229951a08a45458a8d136a0274ab9895b0be62a0c24b82190f321b8c18c86352da62a3c3158b2914fd0ac64da809d056217cc54142b1936a298c04e957312b601ac2f0933b14fd051604e89b500f2256c06b8a8915161ed431a814504521784334870111de223422b847a845301e432882b0828b02744da8a6315121ed403c895b044218d4bb3959924b217843288a76813b2a242b58a8d0b522a2c114895b093e2a2c546821d1012256c04e8145150916a62b58a8d1a762a022b5ca8909ee16a4545864b0ad62a0a2d4c80912b6127c1e185a89013087402e822915162a3453184f710123e3c54148098f6a124c9a686828caf2a14237864b0cae17cc544884b1516202436884f10b52256c03c89b52bea22f453189030bda0d046b54809951a48d44ad8079045226d204ec4f3013917ce3c685f326e2256a2f9c64b0cae48d22d4c5f304322a0c32b8a770c962a2c3d785a92be917ce4da9211151226d4541865714ee192c54587af0f3208845409423150a13c464585a9a4b2298a1e1c22101ae16a427b83c3136916a664588c510d629fc23ec89114c50f0e3d886350f3213c454292ab287a12b41f88a870a5611f2114c84b00ba2a2c3da821d0c6a1e641148a8509e6587445f88eb0cd21784b698de1151d08a602e8a8b028b1ed431a87991bc22a3cb6996110bc22a1c33493410451027610e87b50c6a24bc496849f2e4e5b0445c88bf118a20c43f388eb0cd2222404e8a770cae2a0ca17845927e902762d4849f043a155c1e180d512224a4470a8103008a172430a8029012e17cc46891e70f920274a2481451011222645f87e700d649649298a770cae2a0a2b5c05d12b61ec42b5806b14c521fe03180649097126424d8a8b00ba256a423cc7f29e630f241bc8370f6a58a241bcb4f0f5e2d42419d04319f24112415c3c7121909be30a826e903301e407347919cc64c62329c5e30d45193e25c97390ca6540c32787838bfe323a3add275235115fe29f84ad2a7215fc3c996228ea70b6ca3d473b974a25cc24f8ba28dff005c00e808a8d4f14d49e44575964653cc5a7437586ea15d2337c62b14c119b603888d72a9d17f603c805d1472126451b45f7814a50521cccc3b07322ae22eccba509322e8a206c2270819174655e8c3f18f626746444561987a2aec63c899d190d0c0e5448cb714fd01fe181807f0415154e03c805d13550e268998b96870f1be41c383890eb5147e0158da0889f06c47c2443d9ce6)) (q (ReplayFast.packedGroup 6 0x18ec2a08311164d063e3178b250f5e063c396819d14ce4dfc21f84990a5614320cecb2509ea02fc0b68803087e4f4c593419980f20174262876100922c943d7808100f60424087882b0416066c9f68b1f14ce18bc05f88030e562c9ca05843e809301e4040807b098a01743b0833f0f6e01240cd93ed169629cc8b3856e809301e4262805d0ec20124317856e809301e4262808100f607742b78079121a043c084882b04160564185830d23be086c02e87610f6e0cfc085812b0b4e0c641c0931f23aa1db4434842b10be01245ac81e50a5206748df83b10331079619f807927422d2c2a08c170fbd067602e80790ec2042c29491bf03b2066621f836b0a1610e459e404980ba01e43b087b704360e048ea886311c621944518861067e243408781091056082c0ac8b430ab60d5c2d382d302164adc3a1872927924fac29484790092281c8aa412b80f204ac0cc8b15161a0cfc4e6419980f2169c02e8761121a20ac18c82bf12aa082c9ae830d0ade4c7c69e876d06f60dcc215872106fa0eac0cc819d164a2c9c58f81e514cd067619f8ac516b22d2c539862d0d4d06664e789df13ae26cc3168535264904ae03c85a7121a20ac1dc82bf033a009409181990255067603c85a7121a0afc02e8761033a15bc98f935d01660dcc69e842b06fa0eac13982c1067a2b1453089c314a618b4ab842c1945a28bc4dc8a2703cb1ebc0f2427386760d047138c5f18a61ea40f2c62d0a6a50920eec079098a169c486831900f60204160802504e607740f283b987720cec1a08c1a8773287c19e8a1a83cb0774040831900f2131448685a7058201ec01284d923c201743b092b7077e07943d785ed06820cf46e78e2d144a1ca436883b911962394331862d0add0ee619e83410c7618f419089f90ee610e43b541e583ba136426280790eae077403c84c5121a169c0408319058201ec012827309b201743b0810b0e5215bc316838f03ca0cec1dc937f087e35bc24c939487730ee4a0689c28a1718ec24993fc83cb131418c8079121a47846288a2d021615bc1c7805d0ec218b42d38081058201ec012827309b2079421f937f0772503455741e5871e126427981e483bb01e4262890d0b4e020418c82c100f6009413984d903ba2d642858b1484e709cc156450b80f22774592821b063224348f08b430ab601743b087a90b4e0b4c394838523aa219443088631146238c2b7862d27d611e40248d610c6a18ec212850b167901263d480490c7217149d34479968601e44ee81430cf219ec33a84db0f22305c9bf8a7283bb020418c8079098a24342d382c100f6009426c81dd164e0c6403c890d23c22c74368855b0b4e01743b082ad0ade18b42898273161a0e3c188427388f209cc15f87990f2a5982289c05d0c6a18ec2128b1b0a1702c4a8343118e521ebc9d388e5121e198c37a875483bb017403c84c50ec21ebc0408319121a169c160807b004a13648f083bd067e277c4ea855b0da20ab42b787bf0c5a0774212847904d202c44e6851b2a0e1ca429489d3128e18ec4d9860d270e124c21f41dda3c227542ad83bd0f3218d418882b7057e273439493a7119e218442a880f03ba0d8226cc079098a169c00c805d084a01e426285a70032020418c890d058201ec01280b12a0e042c9498c72898b0c6495b8cc9249512e603c805d119910765918b21163608748fd43df883a0f7a255c07900ba1d8424783211679095603c8254892b310461c89e9155111f64d18989067a07e223cc021002a09cc3cf445785ca0c043e3442f836201da1e9c31900c90f260da81368113015420c8088868f1b7438b408d868e1b2a045c08b00f202321e1c16718890e5686a9293216e1174863432f9bf2039a193cac90b750c0e2b680e685731e2c32142b18f163862153c35526ba0d4a07ec21f01f9091600b801d2a524f82116cfd108a23f3a0ffcbcb0ed107dea2382a7041904c6938813103a506f608d802b0b8e1f2c4498637118e555c255842f01b211ea07ac1e701ea06f20d1c395072601da092c1ff0249054e2cb8593298d051e3b894472e55033e02e80ce81a321ec032409d80f20ad203bc147136a01e415a809d00ee298a04ec147136a591c1e1407783ee29fc03b8147136a01e44ad815315121ee4760942b01a22a0c04e8a8d14fe054c5448b0b0a52068c5438517151e1ccc35d9230813b2a2404e8a81098a2a120fbca7f028e26d41978a7904820cf454641a394fe054ca788a8882a7051cb2389b4828b054c60580e880ef05145468147136a01dc544857d151e29fc3d6807912b6087c116806303020c6453183d310ce16044758a8b093a18ac0d14145828e26d403c895b14fe087c03b8a890afa2a3c116806317fe358c29f8185150e516c315814480ef051c4da806303020c6403b8a8500f2212c04e8a8d0692358c53d8a7f14f22c2c924852910ca2124b4b8a7d056a386c28b8a8f0d764ba4673409d89e207da03bc147136a0914a1e8793029e598c88f809d1516591c54483c300ee018c0c0834f14fe0c6458585290b9a2ef2122ca81028e26d404e8a8b2c8e2a241e18077151a018c03c895b07e20ffc5418181063229fc5318891161621a43f4888d27ea115c23c409d80ee2a345408147136a018c04e86e714f652743d78147136a053c03c895b03ea08b453f8a89064e) (q (ReplayFast.packedGroup 6 0x18043b7864b0c9a149407840a9809602a40c08e1b013902a6059804b040602a41128de3032a01e40bb933d1c56355c0b1837b05524a341024163815205dc6ab804b00f20ad44a881828167012c95b8d628153012c0ca83c5044a01e438881810152517401a94fb2e361ce428440a980960894388817f1bc6080c0bd804b032a01e405485f5056902a62da83c502c63592025c2251bc6012c0bf871b255a080c054809d2af21b644a8819e81530654b8d816c8097065402581770ada066c054880701660dea054c19b009605dc2b68195078a1c24387819d194e02a41bd87952a320272054c0a903ed067638787090096066c03c822502ee15b40ca83c5006a0284284819d03ee0dec3ca8a4c833b065405983728337066c2d085970d1235243e0809c8337012c03c82251bc60d2c16686ff02ee15b415682a52a324fe20c7c18f091a25da0c7c49109362eaa059c29d0559012e9cf834b044a0f1403c804b2c56063c20a80b2809708946f192650292012c0c741998a5614c45a9418fa40249940a48481273e0d2c0ca8225013a1f040c788070e2a0dec1bb86d90dae149c156829104ea0fb42d2418f8f820f1435f86af0e124bd4981820c82db05ec1bd412b80f20d52092c5b30d51042600f806481db113c7fd401f9032007a06ec1b700ed02ce23b812481030ba4925407b93de441c2118f58803f007c040823d0b7e3962024ccc91601007e03c84c50ade0124059834101ba01e4040807b0212043c08584c503ba04ac54885a700ba1d84486882b06320ab498f818f1c4e03b40b692190dce48740ac84a32906007c49080af223e314c258872d100a2e1c48e8c5f0a9610fa076c4c5009202cc1a080ed095505b626280dd009202cc1a08c5101ba131402480b3068201e403d8081021e0424415819d0416066c629810b03ba04ac1ab818f1712389c076832100ba1d840b6843f085a06620cec0b3098a01240c78e2700f2020403d8109021e042c0ee812b06ae0d045c4805d263e1d84486857b085606640b6843e833335dca02853f04e5063e03c84c5121a077402e931f009203b419080b306820374040807b0212043c085882b27da082c0ac8c5126fe01e42d3805d0ec210fc0f1821d09e6383c31688810762317a076c04901660d0406e8079010201ec084810f021613140ee812b152201743b0848b11be03b41f88c51028615bc0c7937f087e087427987a509321e04a01418f80f215bc215834106ae169c02e8761121a0c647138b8902da10fc9b8940b0f160664139416d8f6a13cc0b640b381ba012403c808100f60424087810b098a077409585a700ba1d844868319256e28b42f680b313720ab42b7931f071a063cb948773144a067421f84f1211e3e9414391b8833b10ac03c937128161e2c16081998872520a0c7c1dd00f2017426280490ec20374516824300c60c8424785ed0d0623a440e8262816701e408584c503ba01ec084804900ba1d8406e8a2d0bda2a4495b856f0166122c2588784816701e4040807b0212043c08584c503ba04ac06e92b700ba1d840248a2d121a20ac9f6820b23be0c2c16180b302b22894368818f144e1cb42f68e2d0f5e0efc190863b0fb2232c25c88e526d6198c3168dce831f17b471687af077e10e4190848f0c5e18ec861908b06be183206ec04900f2020403d8109021e042c26281dd02560d5c02e8761121a20ac19e833b01ba270c9f6820b23be0b0c059842b031e294c21c84ab064218ec2b792e10e8e28d40f0872e831f140403c84c50102043c084807b00920cf419d80dd1386042c0ee812b06ae01743b0937f087e53d4970950a81bb012419e8079098a0cec040807b0212043c18c882b121a01743b085a702160774095818f149e156c3db83bf17ea21a4430885f01ba00948ef948319aa1b3c3c586e514a64e5c39688cb0c76291c3b9842b2412241421f40dd80ba01e42628761010201ec084810f021607740958bf510ce23ac434885f10c20e0c10a818900920cf419d8319105624342d3818f149e156c3db8357077e06645298921027e07bc0ce829b0bde02c414089fd01ba0c820cec19b0676017403c87610f6e0cf4059843927e60c84255843f0c76199c2a0866e8333214c2ad83bf121a1cb492293a5056e09a40cc857b085624149c1843f1aee29820ccc90d10560c641058313015e1b3c07688cb0c760c820c7c0790dce48740ac9483056e082c490818727da294c0cc89c2809301e4040807b0212043c08584c503ba04ac2d3805d0ec2243441583190092273c0c789d50dce48740ac9483056e082c490818727da275c4d981998e5a0e0c5fa882706c1063e02e8079098a1d8402489dd0f5e273c040807b0212043c08581dd0256243441584d10ab61b44156829b049e15bc0c7802523be2f9466a81991365063e4e7838113ba063c4d986e1085606744ef862d062218ec4e984391996275a0cec5a726d60ec421f8c170446075a0c7c9dd0f5e273c10a818f13a61dcc21c8199a2ce275a0c7c9cf07021d1a024c079098a15bc2628049010201ec084810f02160774095818f06fa0e343438a66831f01e42628049031e0874108843f26fe299a0c7c4c500922c9403c890d0332056458e86d109ea156c0ee805d263e0204085857b0856477c03d8109021e04ac3b0862f031e2c7c21c8b1b083a) (ReplayFast.packedGroup 6 0x184c75285910b920b0c74e43738cf64caa1b8d18308ca3e1a181c3031edd0dae4d689092c2d0d7e2d785b322450c0e7d4874f1f4d0b9e10a9530833b06c401781190cf60d64944813a81d70e840c19164819f16cc08c867b2a85013e07380eb006e08f42ca929308c64c0417782e505e601e40bb8209065e013c067930f0aaa09fc0ce8ce506060b9c1d18740819f0cbc156864d0f3e033c37f404f865e4a4c17980cf009d0676104930f033903ae01b823d0b2a4a4c2319301256e00b417782e505e60b4c1af80e702ba01e41a5817702f2081c104832f055a2924075911d2242449437980cf174d0d7e1af80e686c300dc02a88d5010f007c043435f85e60b94177802d256e4a4c1048037047a1654103846326020b4c0ae807902ee05e419782ad1492103c07584b51eca031c6d940eb8c9a311496d81a502260464075879f1e8a06741d14351a1060a148c1404f80ba00dc11e859508c64c0417782f30116023c02782091586058c6be82e71d5d0cce08c83ca865f206415a43279dca3b5c3778eb68627138493e430d808e19b2116c5ab0ea20a42016d293045a00b4179819f05de0b94169900b1fae3fc48078ffb040e19ec37994bb250623cc001803110720af479491ef06ae3f2c152ccd1249908b601692931ff6401c22f924f1e5100b6116846b045a00b422e8f22845b08b401692931e3d08b694984651fe9031eaad8ce5257500b6a8f924f061a00ec179819f054a1d3c01685af05ca0b4c063822d046e19ec18980a51a064934066805d0b2a0694689835724020ea4578893b178e216c31395a2862719ec3a785af05a60c4c7f98fbf23e20d64005882511b623cc3299764862711441d08fc08017207c41c867b00150c4601d9356861b0a94179819f05de0b94154830d06220e849278fd48623493c7e4430d85ca0bbc15482a505e6067c186865f1fa60e847e1430d85ca0bbc15482a5005a0bcc0cf82d3061a547c7e9845d1f9d0c363a785af0cf60e84354830b11e6183c44992570a0254f47e285111f8e11847e1430b8b5e133435442a98c42210c68942a585de0a069498fe508ba3faa016c2ef05024a4c7f2802d1fde493c15240918c12015e0678604805b0bbc14082f3033e34d402b802d1d1a16242ca82a90122344a154c28105de4a4c7f282a588d63c72016c2c31f6a4a4c7f285af005a0a9405e8f1c854b32d414986410cbe3faa140c05705e6067c2d782e505a60a243a7929304120b0c1408fb71e3e3f3c65a924f249a19ec1498ff90b2a344c0488e8f2b421f4c40b428180ae0b0c104828905e6067c2d782e5050219ec152428180ae0b0c10482f3033e0a242d782e505020a9678c8fb3196a493c92682931faa16546898091088a3a22148c6a92626246a140c28105e6067c3a785af05a61aa447d887727cd0a06144805705020a4495b924f1ce10a461048e931e4e042c193924d012256c2140c05705860bcc0cf874f05120b4c1408f150b920a4214ec01f01150a4611b83d50b5e1aa44798629118d0a0602b82c304120bcc0cf874f0b5e0b4c92680a50b2a09fc0488e870b9218a411b83d50551024665a829d05de042c0488195065e2b0c0e5861680af0bbc14880b505e6067c2d782e505a60c64949924f249a0a042c982a5046a0a1430a8d371a663f947e68d3507aa19ec1858e8d08ce3fb448d886f10ea231c2e48fb5240e015c5db88e10b8619ec2d786a929761d243a286ed0bce232c3fe8861037e0f34533430b9a6a0b060858327244d0aa62c888e102490a969498fbf08ba3f0a016c02d0c5e292a148c351050a0a2478b42819fde0a147e442759dae0a1475242739d2a3afc78986ef1ddd098e0288db4849f0a0c03b4223878e1b9c224418f866601740c7420b814a48ca06dc4bd2285031e063844b08aa036c8d641e3823219ecad640db818e112c22880db22dd060e16f81190cf6393a06dc0c70896060c26184bd2366468c2d79005234e036c780802b039a44eca6582d305de1bdc31241cd82360b7ca7e922281b7112c80284bd2346046c8d38685098646cc00f8419230e134c69188f32446577c89d40c7a31e3ffc0c19195018e112c67a84612332130c8cf8685097a464c06d811b0cf20b7c91188f311f6224c3f984a920ba134c77d84192309036eaef9130818f042c2258fff232a031c77d81670aa601e402e9464818f112c230919919ea031c02e8079039a541c7ff854b232a078caa580da839b0064a6540c7889633d423091990986031caef81ba818f00f4a1c80c726d60732063c03d018e5ddc2a583708307060c2328f548307060c7ce4205937e0342044c0390111015e02b8a4083fb089c6a3417580260e7a0a5c5b102ea052a0fbc06b286a517a0f2d70d1671078e00f805d0909078611293e083bb4adc03241d782ae582a0e6c0c92eee0dc20dbc3e100c9069e00f82b4833f40449498ffd08ba40220cec05d0aaa09fc073807d02f205dc4cd419b806a391a0c1c459231d05f60be853d0a6e2ae20bec84d190505ee0fe855e80b34e2414580590a2905b62c4806482c70ad4156864d055102ce112808300fa05dc0e693e081530e2c05480b281e308940ea81d9254e028c0c880350e3102ce5f08b7307022f62054c743034e0e3c1cd8bd68097089403c83c5032a012c054817d0ada05fc028870b013a))))) (q (q (q (ReplayFast.packedGroup 6 0x12f420b906d0862419a089c5bf007e0fbc7b88f73097a105c7b684311ecd0246177906f054a3dba02bc2ef1eca0a94832400781220bbc003804f00ae1a147c44007800e024204dc8f30d51024602b86850002013c01682ef05e63c4c7718eef01223ac40b9971d11861d443f68f0d1072224c3a98357054a0994aad81710a02485c783409185e6013c789802d00ae1a1477780010cf60bbc77182d306b206743a98e83108220e401d87f311e6230c09281a5074a060c9ab8efc80af0004027802d05de0bcc16980571e263b8c33d809101363ac41ac8753108220e444d887711e61e6c77784bd1e0e3c2c21895751dea044c788409b85de013c02b8ee3005a0b94179817304e604dc04d8f1082e706940d8814b1d0504de048800105e6013c02b8f130cf60bbc771802d05a616fc25e924d1e0e3c2c74193f1261655d204dc09105de013c02b8ee3005a000408c82e505e60b4c9278e83005e06c409d82730fda12f420b88931e0e3c2c2188ef481230bbc02780571dc60bcc01682e51e1a06d4949827280af4a4c179804f05de001c77285af000219ec66d8237005a0b9416983191dae0c9c56983d50f3613ec0c486eb10de21e443a887104221d2444987f511c2026c2f085b922da52fc76e80911d46185446385c100ad024602782ef1dae119c76f924f02e20992003c001009e00b41698091026e19ec2d7874f0312001c0b981171cf105ce3a785af097a045c74084611cf9001e169802d026e000433d874f0312024402782ef000e06940da814b02e612f41d08eac831300cc189417382963a9413a818306223b9a003c137000200b4377951f0e9e16bc000804f005a0bbc17282d307423a9492782a9000d04de048804f05e604dca8f8ef108ba3c120a5c03b0d5504de7428137097a11ac77841379d0a11b47874117805e06c424b409181224a4c179804f05ca1a04016800102320b4c10381170e9e3bc401983e7079621bc1c89486822f0bcc02782e50d0200b4000811905a6045c7788f0900660f9c437883911260af4a9e83590a023acc228955b1dfd045e179804f05ca1a04000802d05a60e8435491c111f60d5c43b879b1dd63a94a1882a51cf10246179804f05ca1a0401682d32526045c3a78090822f00b40008119009e0bcc1698ef10b620f2c0d8924f1d0902462d786a911f621dc3cd8eeb2862493c73c4001809e0b940488001249e10f2048d2930121036601587f30fc20632048c09101b20004172924f1e8d044e2dc803f2a290246016802b05ca0bcc1ca80d90b5e00042dc804f05de0b4c1f283e710ea22ac0898117026e174c853816709fa1bac0484137805616bc1f3886f0f960f9484f9237298240942c396df0dd6108497b411785a600b417282f3072a036401585af08ba42fc1e182e505e60e5401680d90b5e0f9c1698137073d044e17282f3072a00b401580d90b5e0f9c43c87f500020bbc169811702ce0f0c82e931d022605cc0a5924f1e89052e17282ef005a00ac08b82d305e60e5406c85af0786059c0a5931d07ce21e43fa905d022605cc07d90a282e7134417282f3072a00b406c83e505a61d3c0d883130ce604dc7a584bb055e23e208bc2e5005a000408b81730362493c7a6417385ca0bbc85341718a22556a09bd24f0001045e016802b01b200042f082e505e60e5417782d30632429c2d783cb022e31141f388790fea486c42e874f124e0c4c36894850b1a19dc450889f10aa23fc6b58703063e1ecc1428365074d036617290cf05ca036494990b481b30b9417983950b6600b402782e51d7e000417782d30786493c1c0400185e60b94177802d009e0004169839501b204dc94990b108c242b209bc46708ba430206cd0d321563afc86890cf0ea21bcc0b383d126160f22000c2e505e60e54027802d05a6000406c90b521a63afc25e85ab005643341c190ce81b3000406c82e505e60e5401682ef214e42bc25e90c92862547c7a640d985ca0bcc1ca85af0002013c01682ef05a6036484e90a91d6e12f4379802b0c4a0e3a06cc2e505e60e54016804f0002036475c84bd0771036617282f3072a1d3c177802d009e000406c81cd026e0e5485984290cbe1bcc1df81bb056250e46738c84826f00b40b382e505e60e5416984bd21961bcc1e888fb0fe6547c09b81b11e95036685690a31d7642fc25e81cd2179000617282f3072a013c01682ef05a6000422e90a3218642fc3a7931480031e6c43a88ab11c221e43f187f50066434c75f90c5219e1bcc0b3957509fe00042c38171093e1dea04dc67b024a1d14a5d87a710721e3c36984fb02821bbc10887530312033c1ea80431dc253b406c817306c61fdc1bd94ea80871bbc27d821110721d4c0c4878f0cf6046411b803307aa417406c83630c2a231c021836b0b864aa2021c04301361f2206cc6d30782050408c823700660f5442b885910aa212448181ef119e141cb0b80d90b86196c30882950c890f860c48759123236bc48b84b7008607ba1e6c1670056078a1e3d5350ea50f1641c8752877f1bcc0b38c89069628f21dccebd2862547c73943a9850a0d6404f826e873f21d447088790fea21bc41c81b11f42033c7a4438fa14a3b748a0838b823253fa1c1c6f30c490e0685581b11e9d0dee2e193a6800f08dcb8e84970cf6001c01586a91dde3b9c77688e10742) (ReplayFast.packedGroup 6 0x3602b800d008600b4003802b000204641698091252645748bc816720ba46bcabb87ef05f201cc3ee91d91f0a4114022917101f601ba048d2930016493c003804707ae015c006802d0056000408c823705de0b9416994ef1f0a214404c80c722c901c69498057001a002c021803f005a001c0158001023208dc17782e505a6493c0768f8500e2031c1619165208a0f6404c804529dd01c68408359078e0a0c927884480af010c01f802d000e00ac00082d3009f16ccaa2400d8002010c33d803f005a0b4c3a7929303120b4c0168001000e010c2d7803f0e9e0f34005924f0b5e015c7bf400b8002010c33d803f005a001c01582d3009e01c42d7874f0122027c04981890016125c35481a511e6052c41c889320fa1d4c1c6800d0616183c8f89257014e44bc280921720f5003632f907880171d3c2d7867b050a0d6430a8753001620f446d88f3104618cc351826f0bc600343cb409b80ba01e44ed40938136024a04fc74f0b5e06d424b409b807e010c038874f000219ec01682d30311024e01f804300e21d3c2d780010cf600b416980930ea620e404d40938122013c01f800106ae0d64152907e8123547c0274071809e547c027803b0086000401682f3040e01c40488093013e1d4c42087f3158d027e00080430cf600fc01682d303120e443774091808600b401f80070056000408c823705a6024404f8045019e20e43c7875305f20d6406c83570549036684491d92041033e437879a813f0f5408c82370f921f443f688f3107e033a048c3d5008e143a038c02d0086000402780730ea620e41798207007e001c169807080e700fc000835706b20a948404071807619ec01581190fda23cc09d86a9034a0e940a5908126ae03aa027c001008619ec01f802d000e00ac08c823705e60b4c9498207009e01cc0d8809122fe067409d90810fda1f2c038915d07ae011c2e3955729de231c237843323fe4592038c02d007e06c4003802b05a6000408c813b0fde1f74021837305f247648b8904501f6011412f8070812301cc0d8833280e719ec01581191f5a3e1411683cb07ce06240d7886f0e9624641e2404f807e010c3a782f32526081c000802d05a6013c08b874f0cf606247c1404f807e010c3a782f32526081c000867b005a0b4c027805703120e8479d40578e9e045a027c2f32526081c02782d3005a010c01f82890e9e00040d883c706ae5c7433d80070056046411b82ef05ca031c1618279052621cc02285c904be37ec4988813046623240498c06809f00fc02182f32526081c000802d000e0b4c18c874f0cf600ac08c8237092e078c354829113e2057c47988f71a1e343441c88dd0f1e1d4c1ad838d009e3df40b88f7907b2184cbb288c70cba18dc2e285c92ab1013e449867b046e0f6c0f694bf0a02556c7bc86132eca231c32e86370b92213a021c2f30086013c949917a809f00b40038057008600fc00082ef05ca0bcc027929302ce00ac169924f02323e1c0d881330fda207c9e89083018e3e5a027c04305e6015c9499181009e45cc214865f06e2010c104802d000e059c02b803f009e0b94179807306a2052c68182a5221a154a039c9eb174a01e41a59647254e4e7c0658acf12fd015e02182f32526460a021c02d000e000408c82f305a60f9402191bb02ce4b6c103924f0f39010e179802d0002001c01f82d30b6200ac08c83cb25b60f9c0d281b102ce21bc7d4881f0076052c84883a926ae465a01fc007005a000408c82ef05e60b4c01f9159252644942d887672299010612f87a2807f4a4c01f82ef016a0f7a01fc2ef007e3dd4a8f82ef007e37146e380010cf600b4003802b02320b4c891835f07aa01048aa829112361bbc27d96df0f4e21bc0b0815f10721d4c29e83e080830bbc01f924f1ee900fe177804300ae06940168007000200fc079804109f64a4c0658f64807f0bbc0168007008600fc020c167249e3dba01fc2d305de00b40008007008600fc27d8112807f16e40158119007e0fbc20b813901b21fbc42087dd0f1e01bc17c80412ea637b2021d29300ae06942d780010cf6001c01682ef05a6010c7b29121007601cc9ab82ef012218547b2803b041200b4003802b0002046411b9119013e40cc2ef9207019604342b1404389f6010c0b38dbe81233d940a5906480e716bc33d802b023208dc6dd80431eca4484039814b0c2a4192021c5af0cf600ac189879b2dbe1d243a2886f10f221c43fa804280e73d9488b803b07ae011c2e3880d0faa024c06640578b5e000433d802d000e00ac08c823705de0b4c02b86150122049403986852242446c32f813b01b61fb4a6e911680e716bc000802d000e00ac169849705de013c00080570c2a049421380910b5e19ec3a680732242446c32f80db805a001c01580010232013c17782d3265604ec17c87ef23b21f3c8198d950a8501ce000867b005a001c0158119046e0bbc17982d3265604ec17c87ed0fe623eca5d91d900e6231c1ed80db228e12f48a040dba9da036c40840738056046409d87f311f619ec995871d02ce53b481d8045048e01ca092d29301220bbc089d24f1ec9027e1ec809f257d024600086ef0059015e000802d0dde16bc01680070056000408c82ef05a6125c09d874d0fda1fcc41c889311f61d4c1ab8057007e16fc1f7809129da044c152907120e6)) (q (ReplayFast.packedGroup 6 0x1c47bb80272d8d092e33d82db2dbd052e161825280bf177c02f814a848f373c4ef833f164d091695b83d2848317ec6484173863209040ee83b102e61aec18c834705d90906b7f817283ff1eec3b481ff2bfe0ad20b9c5512946169a0a8c17302a2037a11fc22727ca037c0ec42378f761aec99f8768845b495411685ff0bf23532116c429084e0fa4200420d8f7a497a104c53f281d081e2c985950f0507bea819738801b097c00641cb843e55020c1c537168d05be3e2853f030104a61759408820f041c0c140f180f207646ff80f12d7208fc932412782160192001c00307c10456001811481ff000c0f740b780061e1a055c003119501463b1875d024900861ee816f00a200840938ae306362b7a028cadd16d20f740b7832300422d92019c14d013d0026bbb9226800738940018e2d249e081a001c0090156000c0b38ce8801302ac02892b71c5a162c00181691b49000e05580030066156c2ab95a501fd000e0018df11ba602ac02880090832072a004c0512956081a001ce330006388400480511ba612fc2338e288013014409480039c4a000c6e98009112a21f405580b719d23944a718e2c80135dcc05540038aba15642ad8209094e12940018008841315742ad8895113221f443a83f707f2160c671400980121614a8983f8804715fc3c58022840f3454103846b1c65081e6e98d1500a2130c714846d1c65008e3c48022839f02f403b41cb99d248a4094c4c11c4102de2ad855702ce02dc1034051841a082468a8e331c6e01446e9803d0252388469488971126221447980ab244636ec10581cf1afe10d49438e088253083402884bd1ba5014610682091a2a38cc71b805119d204a401d8451048104a62d781a5039e02ac6dd82df07863892028c2091a2a083471b8e33015608b47108237034a072c0e281cf00a236ec3a7971d1b1a04a429084511c1109069ab8e08846f1144704810b0d4908b601d8d29112611444798e092446029c9198dba841b38cc714820d08ce374a106c2092a3e3452104ce3308d64a4c6e942078aba156cbb641af835e20ca0fec083143107b60f683d3003e01e418c8db10dba00dc41a41ed87a6007c03c92c8824311c409041e3adca48c20e6c22500f209120dec01300361fc20ddc4a3159906de0a7922c80c30934030416180b605820dac21d02861b443d7961d28064ef445e88b9008e240c44381430da20874a0184750f5e466c4be875f277a19e42f4802b037a57f20d9c7b30dfa0b9a0d8cb250cfa2d420d7c1af08be11ac82641af9e66117479841ab8412098a0cfc2091b2102ce10480b280ff082403f40ad841202b2042c20901090676104828c831b08245db4121841204820c5c2090669060e10481fc8303082449c417384122a4a0b8c2090ec9058610483f282a70824567405b8412016a0a5c20917c904ee1048a3e801f082400741398412159209bc20919a904ce1048476825b082423941238412048a028c20900a10496104820c822f0a8c52a4113893e32da086c18b1ab503ee10487bd0e6613e2011d44b095a1472010ce6b041204341208c0926120d2436e8079022602a407d86892b72005c01081250baa16d438685a51432060430c95251ca2008a089c11706921b7403c811306ba0ad2089cc090dba01e49768112822f4c24163810d18120d2435f81250baa045c2d292b10c364f5c9cd92a2824b0d2436e807912bd045e10485d519fe099a089c76f056904361a486dd021a012ca4c8c14821b090473583b481f71b741a4807909a903b610d8ad481d70b5c16c819e81b7283c58c40d9841206da067c48500ba263a05cc33f1975027e1048225148902660a6922c81271b6ca25409180024a82039c00105ed01c61408ff080df0824160405780024a6a021c7cd1af10106201882f148d00fe3e09392801b011435686f30019002e0208043032a002c01f8e4b00024a6c11d81d12972054c0b1404380024a6c7c2800b22460004003805700de42d491c8043230645d433c8ffb22fe4fc43f988fb2aea45e2037c057007e4204005912300020d6494d8b6705063e12020c03f2102002c89180010081010e000804280af3fec005912300020b5c0d590b5008724f400b95b880834a6c7c280ed049d00fe8bc80012536002c891800722fe0b0c9258239281241147778ffb01da009c0d5804504be1aca016c0012495003646b80408017002cb068eef000e45fc000823b1ff658d412490b505b60e2c8bc400b80165834777400b9a123e14005800722fe00a400680b9005a0ab48228293008a097ca67400d801a4114016cd091f0a002c0d28209000256a415687c71ff60a8c18481b30eca45f2006cd091f0a00a4428800b000e45fc00080450b92097c1568add12623fec149812d0465002e7fd960d001642d408c8d091f0a00bc000800d047608e42ca9635002a09fc16d835726521d4a006ceef1a12214400590b5023234247c2802f000e45fc00095812c6a0ab416d867b0526003482287c705f24caa006c0450b92097c499823280173424003917f0002583411d82391dde16542cb824902a6005400b908110a2411416682cf008a172412f82f906ae092c40a8823055a0a4c145827108824aca003d20b00030b4c17982ef005a000408c8007007e010c0058071001a06c41c8875310821fcc82e924f0605) (q (ReplayFast.packedGroup 6 0x1e44ec8277032e2c84069821b017208b42e781e48173018405c886510c6228c4718113293635ec129875481a7089ca3f405186fa07a200cc52900321c4ca0280190e2614a40288a750a6203dc536405180321c4c294853d0a6625c415480bb2e3225c429480612ec22c9c13289df048e1ecc0a184f501a6010c0d4805081a7084ca9d80d281ef5d844d997190a020af44ac806109ea03dc1048a7081ef18ac24e91a881a7034c06b833f01721b4427a871f10ca21a40e5960501ee228c080859f2c3d01460a183bd042603fc43480b92e32018200cc0f900a235dc294866100320ad43de8b210e662f7c2e686b92462018410781250d2e057a00cc07913b2084402e8b4f16422bacb659375017e18bc3a3886510d2218c59c88a310922004414828f04d206d40c381a103722c44097826b15fa2bcc36480190516090c0f88061022613220f8c7330f7606cc2828b3f0482522458341b580ba2d3c9ba8865114601e44ec920d02262f7c0304113894612b4a428b3e81f301446bb8a6e80a314a42b385391a621ccc07c89b30f42018468d805114e21264089847f0ace346c03089b3125224ac0da8a6b095a486414e4113843a014453884992c3a22f448187a100c2044c34b86c914ca0ce403b91e90f024efa028c7a100c2017491893ff0b9a1ae44ac869700a2299424d86cf06720a44afa40f98a52159c698853900f2256424d82c10e6607c425686c70226130407c41138ee248c41be8a710226299a0f8c567058201e44ac873303e21dc4974923106fa590c5388a670d8e044a0f8c7330a4607c40fd817f06320b04030807912b2088434b86c90cfe17c453542c18e661e8215eca6b004629b2154cb4d00462d12012cde50b7600e4029802483d74c6496c938283c7128c8ed41df8d7648c4aff81e2820322943f484db03d6077c08042a58df6166214fc01f09650a76486835304e9078680692f7160a163c3eb41bd889a413a074c079044a06f407481e1033300ec15a40eb832e0662038c0eb05b601c2064c64d0f3d0286144842e8077017401d80c9014253ecb5c929b00020ca492681630b26095c01985bb00c909be3dc845281d300040744259883209ba0bac00703b902e610d80b8803b00740ba419d832e067207ac21301e9085eb4a8c7e83630afc18740fb8ace03ec02e81b10a7204f20d8c0fb0a52159c06781b1042e375c072805d24421fec2d189e2842f06c429480fb032e089c00782590e660fec10b425981f601744f1421781be349a07dc1b10ace033c294869b042e1ccc3259429246210dc1db80fb0359085e24d85371331080632584ad1c821e4c3c4825908121cdc65484c88363126c24c852b1322017463c4109839e25ec05f896080c304240308b51036235dc15241b180c24dfc5a8410980c22d440848a7326d62d64592805d12de087c57786310736516c4458b4a82132bbc592810916b201846bb8b50821301744b7821f101e218c414869e80c32bbc0308a730a7206c45aa806114e6159c1008307021108062b381b1106e2d540308a73042e01e410088c526ee15cc24996e7182e0a7459e420190d64f2c592407d80fa4a8a0d8c05d12de01845398aef093614e4084d62d164901860308b5500ba25bc24d806116aa01744b782a9164a2bbc0848b590736518a030c659056a2c94577820100c2519c5ac4061840201e45928567021205cc156832f06aa0d4c0d88b0b01c60ec4b738c170a5208fc0ac806084e70a7c13f87310249080602e849916a904262b3810912de08045a58aef164a1ee403280630a560412084c07902e606c408496e68403159c100807902e627740d8936d17150806592896f056a08341be936301e6159c29c852b14e62d2c9c5936d164a10ac15e820117d62bbc05e839304e632dc59e8c17153610e40fe8064857b0ad4154c567063201744b7849b164a06c428b8b0b16b214a42958b4b032e4e2c9b68c1726f6152499c935e854b0a945aa8b5914e62c9415493bb12dd0aa6592839d2632218c47194050dbe14fc5a542a596aa2d645928a73042a2d441528af50c7a3782152cb5514e62c945ac8b51275625bc03c86a1073a4b7c9b196e7182e124cb948b3c853b039400f83ff26f219ac2108295a50e2b5a116c01f045906ce36d9610835b1ae4a1c41899bd60192039c6c9076201ca074c03700c90136821804d22b502be0748025015e206a0afc6cf128a17840d941158ce21924b7292211c824bd41f4954681f3153c3ad40af815e120a018c0f90229000e33d803107aa0b6c234811903121e6c377824b09f621bc0d687a702be20e4001875285234bcc332428d8e765ca427142838f661ebc5cb408b860a246a043c08701150a0601b92dd00a60a7203ec07d010625520e7c0bb039d09e63b5829b0bd509d643f8ecf243e1622139c21f01ae1ddc34840238a7e008a0ccc14f27a9060e0cc8183169909c605884112ab509bea6a859329bd099e458835484cb2bdca36426382ce3c8a127c24f1fb9094e34b84c8849f093c9498fda849f11747f04027a496032c1dd82e107463dcc7b786591cee019418c8253049e3d9c2e39293137e08e47b28f77004e1bcc3bd425387760b84156829301960e8c73b8f73062e3cb42ee8b19166a2bec53486410b564582127c3bb05c20e8c06591d924ee0be47a289bf0472) (ReplayFast.packedGroup 6 0x14a411b80fa80df01bc9a58bbe80df14dc033404980ee01249bf8bbe80932e5c04e8049178e05cc4f9802b176a5c9403388650a56228c5dd81e32909012604e89f300fe418a01acb9700562ed404e89f309e64b7c01a8066808714f4930402b80de00ac0398043009100ae039897900562f140218bbf043a57d445f87e715da0d040fb4073972e03cc021815d00561dfc5e28bbf2e4a22a443287f91092240c5d2805b16f61b9c0ac925b031d016e19f81412a361ad407694790a3e35e2015cba500862efc015805b15da17e42ff8b970676019c29482b5003e0194388853714662f1a02dc7890f1a069c06c402b8db6010c5df805b2da600ac5e38c970632145c5cb402b8db65b4c5e38043177e00ac3c48e41172e2eec296806706320cc46648b7080874dfc015c077042200ac5e38b970712010c5bd832500fa2efcace807280fb14ec033404380562f1c03b8b97263221a442f815900fa2f14049804280fb00ac5e38077172e4c6443488c1247a0cfc5df802324321b145dd407380462eea021d21903762eea015c07700fa00ac5cb8b710d7a1eec0218bbf03665a045dd83190a5e019a021d40b056900ae0158d77177d00ae5e2802b00ee010c5bd807300ff23144359725172d01ce27b8d71283e2eea021c32d2c222eec2978072805701dc108815d0d9e1b9c36d8b7b178a0f040a0832d172e0a0c173886510d21fe4424890305fe35dc5df877f00ce364c9cc8665008606a401585ab0c8203fc06a8da080fb35dc5df8077172e0cc429c806680e72e5c033d4f300ce2ed4279806f813a27ca033d4f30ace019c3bf8079029e2e9458584e307fe05143354067974a159c585805b0bfe07bc0c7405b8e7a007c21383ff031d012614682b2806b2e5c0d18b71134e0e245d2803526ba2dec1918aec806b0c640fd803500fa27ca01ac33f064a2f146fa8b7a803314a400c8049006a01e40b9805b0762019c94d92a10655019e1d883af055a089c03c805d0a520d341aa86dd0f761aec039827300de019c0a8944080e701e4073822701820442037c07906aa1aec3dd86dd01ce0ab4113805d0a5209cc03380df0221019e156824d19e6109202dc01900920ab401a80e3044e01e402e852927c608fc96a80130036016c033824d084a187cb6e807e80cf0d349e1835280b700d4093852903b2006201ac0190a5206640ec80190a52012401a819900ce01bc02d817326d60cac26081891c2e13a460b922e80b70ab415a806f033205ec0b9864d00b601cc0d682b480e71ef419586b700f64ba4245818080df1aec0ff4067803201241d88529006a0ad40ef8354806b006402482ad056a19343de8529044a07343f2803500e60ec4a2881d902660b440c992270d1d00d6294801901e200641128049056a1ef4156852900b6019c01a955b026203bc145806f26f6385c8e687310f420674042817e80df495c0e4859b189900d600c80490a52073411282ad056a19343de8095038602b401a970100de53ec3cf809902aa0582056c2b503be4d7a04ac019009214a402d8067039a0ab415a864d044a1f943de81390c8e14a4156817b26f60ad43de80ad02c6014c04a808327d902b6294937b0326385c0bd82250fca360ca2382730586166c2ca85a10f421fac37494d501660c3a033c529044a1f9415682b50c9a1ef4a4e964b00de4dec0bd81930166019c04a84e502c60d3c0568146812b1b343f54067a39a556c11189f680b74e2c03383b100b601e4a72819b17be4d7a02dd38b00ce0ebc95d83b1055a4db49b58173012a016ca538cf280b7089c0cb82ad01c6120c02e81730e660fec9b6936b04ce109402d815b188e305c13a4095855a1ccc15a864d04ce09d45ef8c1680cf019c10682b480cf065c5064049809214dc07b80190a5203ac0c1896b1642065c15a8101022602e4092811501f2276404a8b210f5a087c485886510d2228c4248066812b04fc0a18093167d019e44687e913b21b0c3e08b21077a087c49a8b2f27ee180426788b70992379c59c92b9134a0fa41fe84a3167e035c3678b070856137c07f810308f650cca44869127ba172c1fa8095023a019c119411586960452092c6c30f820c6408a8241048a318208ad4e5249e350205cc0490a6e03ac5978529003203dc024853701d6060c590896b056a044c08a80d7167202e41008b3e8173012429b80eb01ee25ac29480191642060c15a8101022603a421f811501ae2ce406a8af30de20fc44ec80610f5a02e43a684dc822b25ac9e08aea82270404294801901ee012429b80eb03060ad40fc83ad08c24fdc05cc0e913b22c843d680b901f22c82080c0eb009214dc2db80f70a6e25ac080863115d5040659087ad043e2bac05e936881f30e6c57540eb81ee0ad491f8018809300649bf80f7003214a40c1897116a6126c593933516ae03ac024810101f2277c5a98c6909ee507c59a8061069a395a080c9df16a6040463484f7095a018436184c88093277c0248b268203277c080804986320cfc122833100920182080c97101f308843dc93d881d72d4cb0d837d1b7203ac5a284f100c22cd43e093f70c02045207bc0190a52017403c93810306065c07b8b5316ae277c24c8b3501a62c9c07c95e318d201842568e41080a1e24103873681f3034c6dc40f7a702060c00c85290a6e2cbc02e8b4f0f52)))) (q (q (ReplayFast.packedGroup 6 0x3e8473e8597002e034427d82f9059a3d22068c0b90f36022c4378f311072115c3c78f4881773e6405d8f5902d23c8a05dc15d04c6039c73e40b9a5263dea04dc09b2d5502ce3eb8079056a026e3eb809b00fa591c02e8987093630ea04dcb050fae053413e8319013602cc01d88811b3e25142dc81e08167053402e82c3273a06c44a2900d04fe1494032409bae2e2b9203ec07d0fae01e4059809b0936320204dc07d067a026a03ec7d704aa01e405c8b05063209f4059807d067a2cd4534837f263221a440087e90a7a02ec07a80d901f901f664487ad043e095403e91d510d2200455e814d0a7a02ec70294ad0ba230940c3873f057e06c40a58376817315f43eb40b392ca0cf44cb402f805e3e72056d777299102861378104812f08940a9818a811b16c42d681752361020607d92de80eb01e407396ea80e30df40568bec80db06140ca80a8809f10ec5d1404d81ee39f2010c02121b50116949800a80633a448028261049d00be7ac82611cf900a682d908b04c23aaa010cedb04c244ea006d04b2dda3a7c12e8f0080173fd402290ad006201e40798021001643a46609173001a410c17d878f108220ec3f0881300da3ba495b836122de0974026400d801643a402290ad05aa00a47bd802f006201e400682811dd22b5c06e804f00e20fac04692fe80e300c4014807905022b5c7748021198245cc02280f3001643a48b784e704c216ac030830d011a47648ad404f806201e400590e924162724130916e808b00c40148021001602041748ad7241645bc7fa804f008a3cd43e382a119820d1c034404580420ba4905916f005200c40408ff5009e3ba48fa8ad701e63dec00590e92086011403687db0e4a076c164862322d20d9c08d84b720f1013e01082e9001643a4155812922e500c600682b4804300847bd8029801a00a41628ee88053002c43f4021a2e23fd4005911b051202d405080b300423ba495b887b22de45cc3a7855101da45aa010c00b21d2018c0b29641138e09840ba916e801700048b889bf253608e411d8ff522e63dec00a85950042002c88d80b308b250c48af912f22d1002e0008239002a4a6c7bd89bf22e63fd40168ee922e20034156800b056a038c83c807915ae01a4a23893704cd0086000929b1ef600a48b8400d80763dec0109171001a00a614482872236004483c400d804226fc8b9802d1dd23fd4003916f0052410c006825f00020c6402e8add05be03c4ad740298042000411d85930472004c7fa89bf22e600b4774800722de45c418c803b1ef60b0caa98f3520f242b413d8287001601c4a808e3c8043034401d88f922e245cc874803b1ef600a488d8ff5005e0084143907925760b0c1b39043215a26f48b54021a1d200a488d802105d207744a2835d0ade4ea403a4029a2e245cc01d8f7b06fa0a243a781dd128a0d7412d84e71791002e0058063055a001c14980b9104209b2005c063016a115c85682db023219ec7c8835700020ab400387c7076a0ecc1518309287205c465082b4800700a418c8e31001642348d89007236a08d404b8031209a115c86282db009e000a018c79b10e21f3c43791e707aa00a412f80452b42022c3d189070f920354018401186fa0ab414980010472005411d85952526502400380f7016a0b0c124827f06ae03fc080801101f238c4001800a82033fd4802844d1f7103e603180b500220b6c07c40ffa36606f48b940f9823232ac41d881308d602e207bc02d25263ba42358f0281e3001c203406f8f8201bc92e40ef803e043c0d540ed8de61c6c5e440eb82d6029cb6740df80020d5206ecee902ca3fd206cc0630bad02de3fc88a31206011e03f938f008e02da06bc7ab0a6e384a05bc7ad077a5d0cb0f82290da216aca8e85c70d3223443e787cb118e1c8c469863f016d034e0f58acd0a064f1a05cd16f2086568477440b383b20372056c3870e6a061204dc3ad00ba535a04ac2b50aa2077a042c33117c615a4af34077928a13b2008cf490022431200cc2b516460214a028b4f012a01dcb77801925bd021603b8a710136086c2948085169e0254b6a92de810b152c29f8b5716920e74ace4077803201e40428077161202b42a68b4f012a15d2056c01900f2021403b8b0916ae026c10d80b301722c4c39480ac817301e41ba9151221e0eac1a640b3810a2d5c1c280d3032a2c4a042c07926d605cc5a78095010901de03b8b130136086c5ab8729070a02b65ab80190159025604d84f7012902b61ba93c880ef01dc04ac09500c101de0ca80790dd602b45ab8551075e0a9c9f182ad00ee08fa056c09b067e065410d8743015a597c1d58a0d0e4214a40158375053102b604d833f15fe1a741cb943b26fe2d3a04ac09500ca007c5984095966202545a083192ae62d3c00c8b0b0c9e173a04ac319013655cc5a784f3010b0064a79407f8436181ca98407d987e0e7455e40778026006c12693b080e70aec28c88f880df1c2c3b740678e360182024cc85067e30f201ac07900ba34fa015c0351aee01240d2806712f2073c065802b176a02744f982f5178a13d45e3853d1f4614fc5dd899d172d019e5e38049174a50145cb853f1776267405a829e806b01240d28bbf0a7200d2024cb97013a1de40248bc500ee019c0378bc680cf01245e28077013a27cc0158bb526d62efc27980670cfa) (ReplayFast.packedGroup 6 0x3940fd91df180a1b54a1982b7004251543b98059025a031c105827080431edc1de80b50bee2f3431e829701565a14610401f86423cfa00cd24b001a0ad4000807a802f005c02e95d0802f05d40d640138f7a05d492e4003856a004c00b8c3d00062aec63f87b9004231e2001c005001a005c63f801318f2089c06784af2a7e030c0608ba5000606440ca831d18461dac9b38bce8007005c0018a0d06fa0062001c017003e321c0118079001a001451c8c3d0006089c25781c500320e6c5d24023802631e400f8c870e4e005c63f87ab0a522654110869b00521a342868c6708561dcc5e780d5004500a600b8c7f0442079c011c0d7017a00aa00fc5511576005c63f801318f22e9405f810d1879005e00b801e8043459c0154017987a4dfc55d801318f214d410a899d03d60e7422c93c68027005c009801f9aee321a009c09d002e008c638801300424d2c028801e8043027451c80031879007e64287a71472086449f8941187a026cb87871f10ca21ac03580b6802f30f400b801f190e0e6c015401f802e0df40098c7f0936151439988b3190a22a451c961b09d5005e0098c7f093603cc65b8017190e007c9f78aba803f4db404a8216802f004ca318c7e8027265461e8013190e502c00b4013932a01e451c80050026089c0cb854703aa0df417e8019844e01e451c8005001a31fc06784af0102067c06180c103ad005e0028c7f0a8a1ccc00b8c3d00320df4459807d01f6211a00ccc3d002e00140408c7e802f01e451c8c7f006a13cc0d98c7080072aec009821b0f5a1d0c34a91d510d2000c02189948027086c3d687430d2a47544348801118221943fc8abb0026158400b8c7f247a1a4c29d9419010a321427981bf17a2079c5f48c7102d2059c61186c3012612b4265882d1c3a26540068294802f2aec009899d0e86158410d87ad0d2a4754430885310ca240c42488a30ff221ac49f8941004614fc6389719190a012438f80472a76521427a806b0946016ca4d811f271a308a009cabb017e00aa002c0130022003403c80570002001c9498ad7137e0ab41a6800501c61b746738068802700fc008c065001b206403c8361001a01e4087810b003e00440d582e300e50046006810b0575003600f800d00221afca6a401190da003600692931cb1003600f80b2801705d4214400580f20014006800b25362b5c18a82b1081a0612006c00500f20034008929b0b4e5b3a008c00d17960d1c03680a905860de2006c0790017037c02b840d006d001600582f9227e003400886eb00260c0432a80052145004e38d801180f20d542d390da801b002c0198edb011640da001c00300ba00ac1568019008a00bc37580110026005c085924d249e16540068251240600a4142802105d200c40f691090496425200bc05d0056006415680030026038c02283e5005e01e400b92b705020d84b0189b6802f000c0324013998205d443d95d311020a6c00640118006017401582ad003200bc905823b253608e4a04924b1796164c0888013001a26c4113825705360d1c6c488808007017401582ad003201141f2802f065e001c02b89bf002e00040268111044e00dc01c801108d6000a01cc88105360dba01bc071030900be01b805d005601e400c876100f2014c06f8039249a00ba029c2ad01c6017414d803f220e49342c4823b047a00bc6b696ed002a0a24382860504fe0db486d403f80f2037a01bc05d005601e400c8761006e00bc2ca80790b72037c883803905120b0c86d800d1b0603ba01cd689220d00de02b812680674a4c26b9154804b00fc019805d004a0184325970900ce00e4b674025804a00fc01b81fd254203aa01fc03f00c6014a01fc025044a00dc97880e0804b00fc156802d00ba16eca648de5015a27bc01c8089004a04d4064403f807e00dc019805d005a111c031c60119450156b9482ac806f4adc02e8063036e16ec01b808702ae015403b406380f6018c1128099011e33dc0fe80e92822151c019805d005a0ab40b18279014a02c423e89ee80c701ec04c803300ba018c20d8245005a0ab413a86f10c39018e04c803300ba02840318089005a0d0c30e406389de01740318de50b7621ec1654063813200cc02e8063123a472c3f58551011902b602e80eb29925b3a050c07b0132023c019805d04ea02b492e878b005a0f3c18a8203014102b613a80990066017423e802c8143017432580ad251e10642cc40999c86014a047c28101324c02046c56f0462028421f407b80660174030864b006e5c22033c64b00ba02b2029d2b700a50186067802c80a700cc3e08041805a4974067403f80ba023a019c0331ca21f143388117128a55e4bb7802d00ba591c2c0932d281e07cc18a80cb007e05bc03d403f808212444a640338f8a4cb4019803f2c8e01742dd80c5124500fe3e2925d083616040fa928e80670174b23808e805b00ec156802f052605d4949800b00ce00cc01689bf08d6002c04686591e06000c32082c3209900ce03392932d9e0a940ba92932d9e00bc005846b00ce00fc02e80610212097411581af006e4c040298281054200ca033c17506d100be00b8175040a327403382051f4203440ba8017193a02ec05c802f24963e7c79184fb124e3d243a782e91ed5034600b8f5905ba3c8a00bc00102ea3e7405d80b9281200b411d82391e46)) (q (ReplayFast.packedGroup 5 0x192c000800700160d54a1c80030035002e325806e8007003c00183ab068a09540104003801608940078003038e0d3c456825525ca0182001c00f00960d2c00183b4801f003c3e0825500264adc0204013801e095403087c125ca192c92e848b254e025a007c00f001609540308345055a151c13c400f8016089400e8023002e071400780130292053c20985930b3a271490985268027004c011c01903a2329c12a80610016176c3ba81d1003a095411285a1201a0484020848127120ae200ec34f04aa0184325801d03a2122a00ec14d00270954030800b25ca0632005c01303b2005c12a800a8027004c1d88d090045004e00e8255076a004c030401d844a065400e81d48047076411281d3032a00041da400b8016089480a834500430084156400b844a002c1da8195003b34240e9400b80760762004c01300aa008c00580832c8e192c0048027003a33dc701802505765344675401d8016009c32580230106591c00e817902ee02bc9728137013e048c263402784b20d0a005d2930015008e0ba929308520d8420f4021866e0182001c0030129006e00180268023000c23e400d800608c2002c2b500070044003800d0ae2017400180050942006a002c005004200a4015802300220c6403c848f1462318c10d8707173900ae2478c6a8053008402e802b0d8200a2015c01b004255cc00880752a7e0fc405a80230f6e0c6403c8a3d18fa322403f8c750816041c55f91670e8100a600d95732702006c00880752a7e122405a80e5004600841178319005200ac061805f0ed60ab2015c07913762adc17093c6805306941ce899d05e21744596877d26a9008e010801b0022001403c805d14423104247862b186a01d405a8029155214f410895730c1630fc01182e10929008eab9805d0a7e008a014c54d2809008e06d91bc8043502c00dc005019e004418c800d00f2006c3ff8c31005228dc61d8ab90f6e5b2443488631002217c414802b005e0084641804f01a631dc4fd817d017e09a40114021805e006c0148c3b0f6e008400687ff00220f8c5ef812a805f00a45d1402b87322e8a014c499000900860008010803702d40088319000a003402e84990bfa4d6c93987b710d2218c40088290036008401e80c30bb204f41cc83e30c5e27ec134802308b63bbc7fd816722f1008e0e0880b17ce376cabe401b81ca001402e801b0146029c06097770bb2121c1f1879527590086008800526b60c642fe927310c2214c24c805d0bb2033401181570041008e0728227027611c40cb81912a7e514c18e876a8043001424c8c6f019a089c02e85d90c5e00449ad83190bfa49cc432884910c2) (q (ReplayFast.packedGroup 2 0xe0058009005a000401d89ef000e0044b238002800f018c0054003801a124400f4001a526000c6ba8001002a53441574001800636a400084410b2a05b2001c0030012192c0078001000e08ec11c89452a32165400a80df08860ab4a2a964300b1003e004800b80320192001d1ff2576002400c80650012) (ReplayFast.packedGroup 0 0x500060244000803b11f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34960 : (runProg 6 (evenMask 217) (s34960,get4 s34960 0) p34960).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34960 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R (R Z7150 u74 74) u118 118),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R Z4968 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1797,(R Z5607 u96 96),Z1797,Z1797⟩,⟨Z2690,Z6592,Z2690,Z2690⟩⟩,⟨⟨Z180,Z3649,(R Z7451 u118 118),Z180⟩,⟨(R Z1075 u81 81),(R (R Z5078 u36 36) u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2016,(R Z5784 u36 36),Z2016,Z2016⟩,⟨(R u49 Z2932 49),Z6727,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3859,(R (R Z7668 u104 104) u108 108),(R Z377 u24 24)⟩,⟨Z1369,(R Z5234 u84 84),Z1369,Z1369⟩,⟨Z2295,(R Z6031 u74 74),Z2295,Z2295⟩,⟨Z3095,(R Z6866 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4823,Z7767,(R (R Z615 u74 74) u108 108)⟩,⟨Z1502,(R (R Z5352 u86 86) u96 96),Z1502,Z1502⟩,⟨(R (R Z2505 u104 104) u108 108),Z6348,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3241 63),Z6997,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R Z7305 u118 118),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R (R Z5002 u36 36) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5668 u36 36),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R Z6631 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,Z7580,(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),Z5134,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2055 u36 36),Z5835,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2986 u42 42),Z6781,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,Z7694,(R u65 Z446 65)⟩,⟨Z1398,(R (R Z5264 u84 84) u96 96),Z1398,Z1398⟩,⟨Z2343,Z6088,Z2343,Z2343⟩,⟨Z3124,(R Z6893 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4880,(R Z7817 u118 118),(R u79 Z660 79)⟩,⟨Z1518,(R (R Z5377 u36 36) u86 86),Z1518,Z1518⟩,⟨(R u113 Z2534 113),Z6464,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),(R Z7021 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z88,Z3560,Z7354,Z88⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5031,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z1920 u102 102),(R (R Z5716 u36 36) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2821 63),Z6660,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z275,Z3762,(R Z7614 u104 104),Z275⟩,⟨Z1264,Z5167,Z1264,Z1264⟩,⟨(R u106 Z2170 106),Z5890,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3006,Z6817,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z518 15),(R Z4579 u36 36),(R Z7718 u108 108),(R u15 Z518 15)⟩,⟨Z1414,(R Z5300 u84 84),Z1414,Z1414⟩,⟨Z2377,(R (R Z6143 u74 74) u104 104),Z2377,Z2377⟩,⟨Z3175,Z6945,Z3175,Z3175⟩⟩,⟨⟨Z697,Z4917,Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5413 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z6516 u108 108),Z2594,Z2594⟩,⟨(R u127 Z3295 127),(R Z7074 u74 74),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z139,Z3614,(R Z7432 u118 118),Z139⟩,⟨Z990,Z5056,Z990,Z990⟩,⟨(R u38 Z1938 38),(R Z5762 u36 36),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2880,(R Z6695 u118 118),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z331 79),Z3820,Z7640,(R u79 Z331 79)⟩,⟨Z1311,(R (R Z5196 u84 84) u86 86),Z1311,Z1311⟩,⟨Z2229,Z5992,Z2229,Z2229⟩,⟨(R u127 Z3057 127),Z6836,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z576,Z4766,Z7744,Z576⟩,⟨Z1470,(R Z5325 u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6254,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R Z6980 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z728 15),(R Z4937 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5541 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6556,Z2647,Z2647⟩,⟨Z3357,(R (R Z7116 u74 74) u118 118),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R (R Z7157 u74 74) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),Z4975,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z5627,Z1808,Z1808⟩,⟨(R Z2697 u84 84),(R Z6603 u104 104),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z189,Z3682,(R Z7459 u118 118),Z189⟩,⟨Z1096,(R Z5084 u86 86),Z1096,Z1096⟩,⟨(R Z2027 u104 104),(R Z5788 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6735 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3864,(R Z7672 u104 104),(R u88 Z385 88)⟩,⟨Z1376,(R Z5244 u84 84),Z1376,Z1376⟩,⟨Z2317,Z6056,Z2317,Z2317⟩,⟨Z3101,Z6873,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z621 15),(R Z4851 u96 96),(R Z7794 u118 118),(R u15 Z621 15)⟩,⟨Z1506,(R Z5361 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2516 49),Z6412,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3248 127),(R Z7002 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z7333,(R u1 Z36 1)⟩,⟨(R u79 Z788 79),(R Z5008 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5683,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u38 Z2763 38),(R Z6639 u104 104),(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3726,Z7585,(R u65 Z232 65)⟩,⟨Z1181,(R (R Z5138 u36 36) u96 96),Z1181,Z1181⟩,⟨(R Z2107 u42 42),Z5856,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2990 u42 42),Z6785,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4121 u84 84),(R Z7700 u108 108),(R u65 Z452 65)⟩,⟨Z1402,(R (R Z5269 u36 36) u84 84),Z1402,Z1402⟩,⟨Z2348,Z6099,Z2348,Z2348⟩,⟨(R u63 Z3128 63),(R (R Z6899 u74 74) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z678,Z4891,(R (R (R Z7825 u104 104) u108 108) u118 118),Z678⟩,⟨Z1525,(R (R Z5381 u36 36) u86 86),Z1525,Z1525⟩,⟨(R u49 Z2542 49),Z6472,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),(R Z7030 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R Z7375 u118 118),(R u1 Z101 1)⟩,⟨Z940,Z5042,Z940,Z940⟩,⟨(R u38 Z1926 38),(R Z5729 u96 96),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2837 127),(R Z6668 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3767,(R Z7618 u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1282 u81 81),Z5179,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5930,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u106 Z3010 106),Z6821,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4734 u84 84),(R Z7724 u108 108),(R u79 Z539 79)⟩,⟨Z1430,(R Z5304 u84 84),Z1430,Z1430⟩,⟨Z2384,(R (R Z6151 u74 74) u108 108),Z2384,Z2384⟩,⟨Z3188,(R Z6964 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z711,(R Z4923 u84 84),Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6528 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,(R Z7079 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z155,Z3618,Z7436,Z155⟩,⟨Z1023,(R (R Z5063 u36 36) u84 84),Z1023,Z1023⟩,⟨(R u38 Z1942 38),(R Z5766 u36 36),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R Z2884 u24 24),(R Z6704 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3828,(R Z7645 u104 104),(R u79 Z341 79)⟩,⟨(R u82 Z1319 82),(R (R Z5202 u84 84) u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R Z2237 u108 108),(R Z6003 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,(R Z6841 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z581,(R Z4778 u84 84),(R Z7748 u104 104),Z581⟩,⟨Z1479,(R (R Z5329 u86 86) u96 96),Z1479,Z1479⟩,⟨Z2465,Z6264,Z2465,Z2465⟩,⟨(R Z3224 u118 118),Z6984,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4941 u86 86) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u106 Z1752 106),(R Z5548 u36 36),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2658,(R Z6564 u118 118),Z2658,Z2658⟩,⟨Z3397,(R Z7120 u74 74),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R (R Z7172 u74 74) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),(R Z4980 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,Z5647,Z1814,Z1814⟩,⟨(R u49 Z2701 49),(R Z6612 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3690,(R Z7482 u108 108),(R Z193 u84 84)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5092 u36 36),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u38 Z2034 38),Z5826,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2956 113),(R (R Z6741 u74 74) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3874,(R Z7685 u118 118),(R Z401 u104 104)⟩,⟨Z1389,(R Z5254 u84 84),Z1389,Z1389⟩,⟨Z2326,Z6064,Z2326,Z2326⟩,⟨Z3112,(R Z6881 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z645 79),(R Z4863 u36 36),(R (R Z7801 u104 104) u118 118),(R u79 Z645 79)⟩,⟨Z1510,(R (R Z5367 u86 86) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6428,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),Z7012,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R Z7341 u118 118),(R u1 Z42 1)⟩,⟨(R Z810 u96 96),(R Z5013 u36 36),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1886,Z5704,Z1886,Z1886⟩,⟨(R u38 Z2773 38),(R (R Z6645 u104 104) u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7593,(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5147 u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2113 106),Z5860,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2995,(R Z6791 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z473,(R (R Z4191 u84 84) u86 86),Z7709,Z473⟩,⟨Z1406,(R (R Z5274 u36 36) u84 84),Z1406,Z1406⟩,⟨(R u38 Z2356 38),(R Z6124 u74 74),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3152 127),(R Z6925 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z688,Z4899,(R (R Z7830 u104 104) u118 118),Z688⟩,⟨Z1545,(R Z5396 u86 86),Z1545,Z1545⟩,⟨(R u49 Z2547 49),(R Z6488 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3270 63),(R Z7053 u74 74),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,Z7411,(R u65 Z116 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5047,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1930 38),(R Z5741 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),(R Z6676 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3793,(R Z7628 u118 118),Z300⟩,⟨(R Z1287 u81 81),Z5187,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z5956,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6826,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4741 u36 36),(R Z7728 u118 118),(R u79 Z550 79)⟩,⟨(R Z1443 u96 96),(R Z5308 u84 84),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u106 Z2393 106),(R (R Z6163 u74 74) u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3196,Z6971,Z3196,Z3196⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4927 u36 36) u84 84),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1630 u24 24),Z5499,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3323,(R Z7099 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3633,Z7440,(R Z164 u36 36)⟩,⟨Z1049,(R Z5070 u84 84),Z1049,Z1049⟩,⟨Z1978,(R Z5776 u36 36),Z1978,Z1978⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6713 u74 74),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z349,Z3832,(R Z7650 u118 118),Z349⟩,⟨Z1327,(R (R Z5207 u84 84) u86 86),Z1327,Z1327⟩,⟨Z2248,(R Z6012 u108 108),Z2248,Z2248⟩,⟨Z3083,Z6847,Z3083,Z3083⟩⟩,⟨⟨Z589,(R Z4783 u84 84),(R (R Z7752 u104 104) u118 118),Z589⟩,⟨Z1492,(R Z5337 u86 86),Z1492,Z1492⟩,⟨Z2476,Z6280,Z2476,Z2476⟩,⟨(R Z3228 u118 118),Z6988,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4948 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,Z5563,Z1765,Z1765⟩,⟨(R Z2670 u36 36),(R Z6575 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3417,(R (R Z7126 u74 74) u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7298,(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4989,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1848,(R Z5660 u96 96),Z1848,Z1848⟩,⟨(R u113 Z2738 113),(R Z6623 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3703,(R Z7576 u118 118),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),Z5114,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 Z2044 38),Z5831,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2966,Z6767,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7689,(R u1 Z414 1)⟩,⟨Z1394,(R (R (R Z5258 u36 36) u84 84) u96 96),Z1394,Z1394⟩,⟨Z2330,Z6080,Z2330,Z2330⟩,⟨(R Z3120 u108 108),(R Z6888 u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4867 u36 36),Z7812,(R u79 Z656 79)⟩,⟨Z1514,(R (R Z5371 u86 86) u96 96),Z1514,Z1514⟩,⟨(R u113 Z2528 113),Z6452,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R (R Z7017 u104 104) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z7348 u108 108),(R u65 Z65 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5018 u36 36),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1912,(R (R Z5712 u36 36) u96 96),Z1912,Z1912⟩,⟨(R u63 Z2811 63),(R Z6652 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z261,Z3758,(R Z7598 u104 104),Z261⟩,⟨Z1236,(R Z5153 u36 36),Z1236,Z1236⟩,⟨Z2121,Z5870,Z2121,Z2121⟩,⟨Z3002,Z6808,Z3002,Z3002⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4271 u86 86) u96 96),(R Z7714 u104 104),(R Z483 u42 42)⟩,⟨Z1410,(R Z5288 u84 84),Z1410,Z1410⟩,⟨(R u38 Z2363 38),(R Z6131 u74 74),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3163 127),Z6935,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z692,(R Z4910 u96 96),(R (R Z7846 u108 108) u118 118),Z692⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5407 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6500,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3274 63),(R (R Z7061 u74 74) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,Z7425,(R u65 Z127 65)⟩,⟨(R Z969 u81 81),Z5052,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1934 38),(R Z5749 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2859,(R (R Z6684 u108 108) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),Z3800,Z7634,(R u15 Z315 15)⟩,⟨Z1295,Z5192,Z1295,Z1295⟩,⟨Z2204,Z5984,Z2204,Z2204⟩,⟨(R u127 Z3049 127),Z6830,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4751 u84 84),(R Z7732 u118 118),(R u79 Z557 79)⟩,⟨Z1452,(R Z5312 u84 84),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6236,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,(R Z6975 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z722 u74 74),(R Z4933 u84 84),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5531,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6548,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,(R Z7107 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z172,Z3641,(R Z7446 u104 104),Z172⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5074 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1999,(R Z5780 u36 36),Z1999,Z1999⟩,⟨(R u49 Z2920 49),Z6721,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z364,Z3847,Z7657,Z364⟩,⟨Z1341,(R (R Z5224 u84 84) u96 96),Z1341,Z1341⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6023 u118 118),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3088,(R Z6858 u108 108),Z3088,Z3088⟩⟩,⟨⟨Z608,(R Z4796 u86 86),(R (R Z7761 u108 108) u118 118),Z608⟩,⟨Z1497,(R Z5348 u86 86),Z1497,Z1497⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6288 u118 118),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3235 63),Z6993,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4955 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R (R Z5598 u36 36) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2681,(R Z6583 u108 108),Z2681,Z2681⟩,⟨Z3434,(R Z7134 u74 74),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,(R (R Z7154 u74 74) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z751 79),(R Z4969 u36 36),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1798,(R Z5611 u36 36),Z1798,Z1798⟩,⟨Z2694,(R Z6595 u118 118),Z2694,Z2694⟩⟩,⟨⟨Z182,Z3651,Z7452,Z182⟩,⟨Z1084,(R Z5080 u86 86),Z1084,Z1084⟩,⟨Z2019,(R Z5785 u36 36),Z2019,Z2019⟩,⟨(R u113 Z2940 113),(R Z6729 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3860,(R Z7669 u104 104),(R Z378 u24 24)⟩,⟨Z1370,(R (R Z5236 u84 84) u96 96),Z1370,Z1370⟩,⟨Z2300,(R Z6032 u74 74),Z2300,Z2300⟩,⟨Z3096,(R (R Z6867 u104 104) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R Z616 u108 108),(R Z4827 u96 96),(R Z7768 u118 118),(R Z616 u108 108)⟩,⟨Z1503,(R (R Z5353 u36 36) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6404,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3242 63),Z6998,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,Z7306,(R u65 Z30 65)⟩,⟨(R u15 Z768 15),(R Z5004 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1867 u104 104),(R Z5669 u36 36),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2750 u118 118),(R Z6632 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R Z7581 u104 104),(R u65 Z225 65)⟩,⟨(R u88 Z1162 88),Z5135,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨Z2987,Z6782,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R Z7695 u118 118),(R u65 Z447 65)⟩,⟨Z1399,(R (R Z5265 u84 84) u96 96),Z1399,Z1399⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨(R u63 Z3125 63),(R (R Z6894 u74 74) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z669,Z4881,(R Z7820 u104 104),Z669⟩,⟨Z1519,(R (R Z5378 u36 36) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2537 113),(R Z6466 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3263 127),(R Z7027 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,(R Z7355 u104 104),(R u1 Z89 1)⟩,⟨Z917,Z5032,Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z5726 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6663,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z284,Z3763,(R Z7615 u104 104),Z284⟩,⟨Z1265,Z5168,Z1265,Z1265⟩,⟨(R u106 Z2179 106),Z5907,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3007 106),Z6818,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4636,Z7720,(R u15 Z519 15)⟩,⟨Z1420,(R Z5301 u84 84),Z1420,Z1420⟩,⟨Z2378,(R (R Z6144 u74 74) u104 104),Z2378,Z2378⟩,⟨Z3177,Z6959,Z3177,Z3177⟩⟩,⟨⟨Z705,Z4919,Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5414 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z6519,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3296 127),(R (R Z7075 u74 74) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z141,Z3615,Z7433,Z141⟩,⟨(R (R Z993 u18 18) u24 24),(R (R Z5057 u84 84) u86 86),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u38 Z1939 38),(R Z5763 u36 36),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2881 u24 24),(R Z6696 u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3823,(R Z7641 u118 118),(R u79 Z334 79)⟩,⟨Z1315,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1315,Z1315⟩,⟨Z2230,Z5996,Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R Z6837 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z578,(R (R Z4773 u84 84) u96 96),Z7745,Z578⟩,⟨Z1471,(R Z5326 u86 86),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6255,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,Z6981,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z730 15),(R Z4938 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5543 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,Z6559,Z2652,Z2652⟩,⟨Z3359,(R Z7117 u74 74),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,(R (R (R Z7165 u74 74) u108 108) u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z755 79),Z4976,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,Z5628,Z1809,Z1809⟩,⟨(R Z2698 u84 84),(R Z6604 u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),Z3684,(R Z7471 u104 104),(R Z190 u84 84)⟩,⟨(R (R Z1097 u18 18) u24 24),(R Z5085 u86 86),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2028 u104 104),Z5823,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6736 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3866,(R Z7679 u108 108),(R u88 Z391 88)⟩,⟨Z1381,(R Z5245 u84 84),Z1381,Z1381⟩,⟨Z2318,Z6060,Z2318,Z2318⟩,⟨Z3106,(R (R Z6876 u108 108) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z622 15),(R Z4855 u96 96),(R (R Z7798 u104 104) u108 108),(R u15 Z622 15)⟩,⟨Z1507,(R Z5362 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2517 49),Z6416,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3249 127),Z7006,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3530,Z7334,(R u1 Z37 1)⟩,⟨(R u79 Z789 79),(R Z5009 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1871,Z5699,Z1871,Z1871⟩,⟨(R u38 Z2767 38),(R Z6640 u104 104),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3729,(R Z7586 u118 118),(R u65 Z233 65)⟩,⟨(R u88 Z1218 88),(R Z5144 u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),Z5857,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2991 u42 42),(R Z6786 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4123 u84 84),(R Z7703 u118 118),(R Z455 u74 74)⟩,⟨Z1403,(R (R Z5271 u36 36) u84 84),Z1403,Z1403⟩,⟨(R u38 Z2350 38),Z6100,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3136 63),Z6920,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z681,Z4892,(R (R Z7826 u104 104) u108 108),Z681⟩,⟨Z1532,(R Z5393 u86 86),Z1532,Z1532⟩,⟨(R u49 Z2543 49),(R Z6474 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),(R Z7032 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3577,(R Z7380 u104 104),(R u1 Z103 1)⟩,⟨Z941,Z5043,Z941,Z941⟩,⟨(R u38 Z1927 38),(R Z5730 u96 96),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2840 127),Z6671,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3771,Z7620,(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1283 u81 81),Z5181,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),(R Z5934 u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u106 Z3011 106),(R Z6822 u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4737,(R (R Z7725 u108 108) u118 118),(R u79 Z543 79)⟩,⟨Z1436,(R Z5305 u84 84),Z1436,Z1436⟩,⟨(R u106 Z2386 106),(R (R Z6152 u74 74) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3190,Z6965,Z3190,Z3190⟩⟩,⟨⟨Z712,(R Z4924 u84 84),Z712,Z712⟩,⟨(R Z1627 u24 24),(R Z5467 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2606 49),Z6532,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3318,(R (R Z7080 u74 74) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z158,Z3619,(R Z7437 u104 104),Z158⟩,⟨Z1025,(R Z5067 u84 84),Z1025,Z1025⟩,⟨(R u38 Z1943 38),(R Z5767 u36 36),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2885 u24 24),Z6707,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R Z7647 u108 108),(R u79 Z343 79)⟩,⟨Z1321,(R (R Z5204 u84 84) u86 86),Z1321,Z1321⟩,⟨(R Z2238 u108 108),Z6007,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z6842,Z3071,Z3071⟩⟩,⟨⟨Z585,(R Z4780 u84 84),(R (R Z7749 u104 104) u108 108),Z585⟩,⟨Z1481,(R (R Z5330 u36 36) u86 86),Z1481,Z1481⟩,⟨Z2466,(R Z6268 u104 104),Z2466,Z2466⟩,⟨(R Z3225 u118 118),(R Z6985 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4942 u36 36) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u106 Z1753 106),(R Z5549 u36 36),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2662,Z6567,Z2662,Z2662⟩,⟨Z3399,(R (R Z7121 u74 74) u104 104),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,Z7294,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4981 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5648,Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z6616,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z194,Z3697,Z7568,Z194⟩,⟨Z1129,Z5098,Z1129,Z1129⟩,⟨Z2038,Z5828,Z2038,Z2038⟩,⟨(R u113 Z2958 113),(R Z6745 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z3875,Z7686,Z406⟩,⟨Z1390,(R Z5255 u84 84),Z1390,Z1390⟩,⟨Z2327,Z6068,Z2327,Z2327⟩,⟨Z3115,(R Z6883 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z646 79),(R Z4864 u36 36),Z7805,(R u79 Z646 79)⟩,⟨Z1511,(R (R Z5368 u86 86) u96 96),Z1511,Z1511⟩,⟨(R u113 Z2525 113),(R Z6443 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),Z7013,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,Z7343,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5015 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1887,Z5707,Z1887,Z1887⟩,⟨Z2775,(R (R Z6647 u104 104) u118 118),Z2775,Z2775⟩⟩,⟨⟨Z244,Z3739,Z7594,Z244⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5149 u36 36),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2115 106),Z5864,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z2997 106),Z6792,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z480,(R Z4199 u84 84),(R Z7710 u118 118),Z480⟩,⟨Z1407,(R (R Z5275 u36 36) u84 84),Z1407,Z1407⟩,⟨(R u38 Z2357 38),(R Z6125 u74 74),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3153 127),(R Z6930 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z689,(R Z4904 u84 84),(R Z7831 u104 104),Z689⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5404 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2549 49),Z6492,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),(R Z7055 u74 74),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R Z7416 u104 104),(R u65 Z117 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5049,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u38 Z1931 38),(R Z5745 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),(R Z6679 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3794,(R Z7630 u118 118),(R u15 Z305 15)⟩,⟨Z1288,Z5188,Z1288,Z1288⟩,⟨Z2191,(R Z5960 u74 74),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z6827 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4745,Z7729,(R u79 Z551 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5309 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2398 u102 102),(R (R Z6164 u74 74) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3198,Z6972,Z3198,Z3198⟩⟩,⟨⟨(R Z719 u74 74),(R Z4929 u84 84),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1631 u24 24),(R Z5510 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),(R Z6543 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3324,(R (R Z7100 u74 74) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3635,Z7441,(R Z165 u36 36)⟩,⟨Z1063,(R Z5071 u84 84),Z1063,Z1063⟩,⟨Z1983,(R Z5777 u36 36),Z1983,Z1983⟩,⟨Z2912,Z6718,Z2912,Z2912⟩⟩,⟨⟨Z353,Z3842,Z7651,Z353⟩,⟨(R u82 Z1329 82),(R Z5218 u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2249,Z6016,Z2249,Z2249⟩,⟨Z3085,(R Z6849 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z590,(R (R Z4789 u36 36) u86 86),(R Z7753 u104 104),Z590⟩,⟨Z1494,(R Z5339 u86 86),Z1494,Z1494⟩,⟨Z2477,Z6283,Z2477,Z2477⟩,⟨(R Z3229 u118 118),Z6989,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4949 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1782,Z5572,Z1782,Z1782⟩,⟨(R Z2671 u36 36),(R Z6576 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3418,(R Z7129 u74 74),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7299,(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R Z4991 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1854,(R Z5661 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2739 113),(R Z6624 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3704,Z7577,(R u1 Z206 1)⟩,⟨(R u88 Z1156 88),Z5125,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u38 Z2045 38),Z5832,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2976,Z6768,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R Z7690 u104 104),(R u1 Z415 1)⟩,⟨Z1395,(R (R Z5260 u84 84) u96 96),Z1395,Z1395⟩,⟨Z2338,(R Z6083 u108 108),Z2338,Z2338⟩,⟨(R Z3121 u108 108),(R Z6889 u74 74),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4877,(R Z7813 u118 118),(R u79 Z657 79)⟩,⟨Z1515,(R (R Z5372 u86 86) u96 96),Z1515,Z1515⟩,⟨(R u113 Z2530 113),Z6455,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),(R Z7018 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3555,Z7350,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5019 u36 36),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1917,(R (R Z5713 u36 36) u96 96),Z1917,Z1917⟩,⟨(R u63 Z2814 63),(R Z6655 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z262 38),Z3759,(R Z7605 u104 104),(R u38 Z262 38)⟩,⟨Z1259,(R Z5154 u36 36),Z1259,Z1259⟩,⟨Z2135,Z5871,Z2135,Z2135⟩,⟨(R u106 Z3003 106),(R Z6811 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4311 u86 86),(R Z7715 u104 104),(R Z484 u42 42)⟩,⟨Z1411,(R Z5289 u84 84),Z1411,Z1411⟩,⟨Z2364,(R Z6132 u74 74),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6936,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,(R Z4911 u36 36),(R (R Z7848 u108 108) u118 118),Z694⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5409 u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2575 113),(R Z6507 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R Z7070 u74 74),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3598,(R Z7427 u104 104),(R u65 Z128 65)⟩,⟨Z978,Z5053,Z978,Z978⟩,⟨(R u38 Z1935 38),(R Z5750 u96 96),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2860,(R Z6687 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z318 15),Z3810,(R Z7636 u104 104),(R u15 Z318 15)⟩,⟨Z1298,(R (R Z5193 u84 84) u86 86),Z1298,Z1298⟩,⟨Z2212,Z5987,Z2212,Z2212⟩,⟨(R u127 Z3050 127),(R Z6832 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z562,(R Z4752 u86 86),(R Z7734 u104 104),Z562⟩,⟨Z1454,(R (R Z5316 u86 86) u96 96),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6244,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,(R Z6977 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R Z723 u74 74),(R Z4934 u84 84),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5532 u36 36) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6551 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3351,(R Z7108 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z174,Z3642,Z7447,Z174⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5075 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2001,(R Z5781 u36 36),Z2001,Z2001⟩,⟨(R u49 Z2921 49),Z6723,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z366,Z3848,(R Z7658 u118 118),Z366⟩,⟨Z1343,(R (R Z5225 u36 36) u84 84),Z1343,Z1343⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6024 u118 118),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3091,Z6860,Z3091,Z3091⟩⟩,⟨⟨(R Z612 u74 74),(R Z4797 u86 86),(R Z7762 u108 108),(R Z612 u74 74)⟩,⟨Z1499,(R Z5349 u86 86),Z1499,Z1499⟩,⟨(R (R Z2502 u104 104) u108 108),Z6292,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3237 63),(R Z6994 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4956 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z5600 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,(R Z6584 u108 108),Z2684,Z2684⟩,⟨Z3437,(R (R Z7135 u74 74) u118 118),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3460,(R (R Z7155 u74 74) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z752 79),Z4971,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1799,(R Z5613 u36 36),Z1799,Z1799⟩,⟨(R Z2695 u84 84),Z6599,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z185,Z3665,(R Z7454 u104 104),Z185⟩,⟨Z1085,(R Z5082 u86 86),Z1085,Z1085⟩,⟨(R Z2024 u104 104),(R Z5786 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),Z6730,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3861,(R Z7670 u104 104),(R Z379 u24 24)⟩,⟨Z1371,(R (R Z5237 u36 36) u84 84),Z1371,Z1371⟩,⟨Z2303,Z6038,Z2303,Z2303⟩,⟨Z3097,(R Z6868 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4836,Z7773,(R (R Z617 u74 74) u108 108)⟩,⟨Z1504,(R Z5359 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2511 49),Z6406,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3244 63),(R Z6999 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3525,Z7321,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z785 79),(R Z5006 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1868 u108 108),(R Z5670 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,(R (R Z6635 u104 104) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3722,Z7582,(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),Z5136,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2104 u42 42),Z5854,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2988 u42 42),Z6783,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4081 u36 36),Z7696,(R u65 Z449 65)⟩,⟨Z1400,(R (R Z5266 u84 84) u96 96),Z1400,Z1400⟩,⟨Z2345,(R Z6095 u118 118),Z2345,Z2345⟩,⟨(R u63 Z3126 63),(R (R Z6896 u74 74) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z671,Z4889,(R (R Z7823 u104 104) u108 108),Z671⟩,⟨Z1520,(R (R Z5379 u36 36) u86 86),Z1520,Z1520⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6467 u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3264,(R Z7028 u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R Z7360 u118 118),(R u1 Z91 1)⟩,⟨Z922,Z5033,Z922,Z922⟩,⟨Z1923,(R Z5727 u96 96),Z1923,Z1923⟩,⟨Z2829,Z6664,Z2829,Z2829⟩⟩,⟨⟨(R Z294 u86 86),Z3764,(R (R Z7616 u104 104) u118 118),(R Z294 u86 86)⟩,⟨Z1271,Z5170,Z1271,Z1271⟩,⟨(R (R u106 Z2183 106) u108 108),Z5914,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3008 106),Z6819,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z524 15),Z4680,(R Z7721 u118 118),(R u15 Z524 15)⟩,⟨Z1423,(R Z5302 u84 84),Z1423,Z1423⟩,⟨(R u106 Z2380 106),(R Z6147 u74 74),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3182,Z6960,Z3182,Z3182⟩⟩,⟨⟨Z706,Z4920,Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5415 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6525 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3298 127),(R Z7076 u74 74),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z149,Z3616,Z7434,Z149⟩,⟨(R Z995 u24 24),(R Z5059 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z1940 38),(R Z5764 u36 36),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2882 u24 24),Z6699,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3826,Z7643,(R u79 Z335 79)⟩,⟨(R u82 Z1316 82),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2235,Z5999,Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z6838,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,(R (R Z4774 u36 36) u84 84),(R Z7746 u118 118),Z579⟩,⟨Z1473,(R Z5327 u86 86),Z1473,Z1473⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6256,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3219,Z6982,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z731 15),(R Z4939 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z5545 u36 36),Z1712,Z1712⟩,⟨Z2654,Z6560,Z2654,Z2654⟩,⟨Z3392,(R Z7118 u74 74),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3465,(R (R Z7168 u74 74) u118 118),(R u1 Z14 1)⟩,⟨(R u79 Z757 79),Z4977,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,Z5630,Z1812,Z1812⟩,⟨(R Z2699 u84 84),Z6608,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R Z191 u84 84),Z3686,(R (R Z7472 u104 104) u118 118),(R Z191 u84 84)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5086 u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R u38 Z2032 38),Z5824,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2953 113),(R Z6737 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3868,(R (R Z7680 u108 108) u118 118),(R u88 Z393 88)⟩,⟨Z1387,(R (R Z5247 u84 84) u96 96),Z1387,Z1387⟩,⟨Z2319,Z6061,Z2319,Z2319⟩,⟨Z3108,(R Z6879 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z630 15),(R Z4857 u96 96),(R Z7799 u104 104),(R u15 Z630 15)⟩,⟨Z1508,(R (R (R Z5363 u36 36) u86 86) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2518 49),(R Z6423 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),(R Z7007 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R Z7336 u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z791 79),(R Z5010 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1873 38),Z5700,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2768,(R Z6643 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),Z3730,(R Z7590 u104 104),(R u65 Z237 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5145 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2110 106),Z5858,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2992,Z6789,Z2992,Z2992⟩⟩,⟨⟨Z465,(R Z4125 u86 86),Z7704,Z465⟩,⟨Z1404,(R (R Z5272 u36 36) u84 84),Z1404,Z1404⟩,⟨Z2351,(R Z6108 u74 74),Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6921,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z682,Z4893,(R Z7827 u104 104),Z682⟩,⟨Z1533,(R Z5394 u86 86),Z1533,Z1533⟩,⟨(R u49 Z2544 49),(R Z6476 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),(R Z7034 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,(R (R Z7381 u104 104) u118 118),(R u1 Z104 1)⟩,⟨Z960,Z5044,Z960,Z960⟩,⟨(R u38 Z1928 38),(R Z5738 u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2841 127),Z6672,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3773,(R Z7621 u118 118),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1285 u81 81),Z5185,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z5947 u118 118),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3013,Z6823,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z544 79),Z4738,(R Z7726 u108 108),(R u79 Z544 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5306 u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u106 Z2387 106),(R Z6159 u74 74),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3194,(R Z6966 u108 108),Z3194,Z3194⟩⟩,⟨⟨Z713,(R Z4925 u84 84),Z713,Z713⟩,⟨(R Z1628 u24 24),(R Z5469 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,(R Z7096 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z162,Z3620,Z7438,Z162⟩,⟨Z1046,(R Z5068 u84 84),Z1046,Z1046⟩,⟨(R u38 Z1944 38),(R Z5774 u36 36),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u88 Z2892 88),(R Z6711 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,Z7648,(R u79 Z344 79)⟩,⟨(R u82 Z1323 82),(R (R Z5205 u84 84) u86 86),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z2240 u108 108),Z6008,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3073,Z6845,Z3073,Z3073⟩⟩,⟨⟨Z586,(R Z4781 u84 84),(R Z7750 u104 104),Z586⟩,⟨Z1482,(R Z5335 u86 86),Z1482,Z1482⟩,⟨Z2467,Z6272,Z2467,Z2467⟩,⟨Z3226,Z6986,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z737 15),(R Z4944 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u106 Z1758 106),Z5560,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2665,Z6568,Z2665,Z2665⟩,⟨Z3412,(R Z7124 u74 74),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,Z7295,(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4983,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R (R Z5653 u36 36) u96 96),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6619,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3699,(R Z7571 u104 104),(R u1 Z199 1)⟩,⟨Z1148,Z5103,Z1148,Z1148⟩,⟨Z2039,Z5829,Z2039,Z2039⟩,⟨Z2961,(R (R Z6746 u74 74) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),Z3876,(R Z7687 u118 118),(R u1 Z408 1)⟩,⟨Z1392,(R Z5256 u84 84),Z1392,Z1392⟩,⟨Z2328,(R Z6075 u104 104),Z2328,Z2328⟩,⟨(R Z3118 u108 108),(R Z6885 u74 74),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4865 u36 36),(R Z7809 u108 108),(R u79 Z647 79)⟩,⟨Z1512,(R (R Z5369 u86 86) u96 96),Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R Z6444 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z7014 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3542,Z7344,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5016 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R (R Z5709 u36 36) u96 96),Z1897,Z1897⟩,⟨Z2806,(R (R Z6648 u104 104) u118 118),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3741,(R Z7595 u118 118),Z247⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5151 u36 36),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2116 106),Z5868,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2998,Z6806,Z2998,Z2998⟩⟩,⟨⟨(R Z481 u42 42),(R Z4239 u84 84),Z7711,(R Z481 u42 42)⟩,⟨Z1408,(R (R Z5276 u36 36) u84 84),Z1408,Z1408⟩,⟨Z2358,(R Z6126 u74 74),Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6933,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z690,(R Z4905 u86 86),(R (R Z7832 u104 104) u118 118),Z690⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5405 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2569 113),Z6495,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3272 63),(R Z7057 u74 74),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,Z7423,(R u65 Z118 65)⟩,⟨(R (R Z966 u81 81) u84 84),Z5050,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u38 Z1932 38),(R Z5747 u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2850 127),(R Z6680 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3797,(R Z7632 u118 118),(R u15 Z308 15)⟩,⟨Z1291,Z5189,Z1291,Z1291⟩,⟨Z2197,Z5968,Z2197,Z2197⟩,⟨(R u63 Z3037 63),Z6828,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4747,(R Z7730 u118 118),(R u79 Z555 79)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5310 u84 84),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2401,(R Z6167 u74 74),Z2401,Z2401⟩,⟨Z3199,Z6973,Z3199,Z3199⟩⟩,⟨⟨(R Z720 u74 74),(R Z4931 u84 84),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5519,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6544 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3325,(R Z7104 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3637,Z7444,(R Z166 u36 36)⟩,⟨Z1064,(R Z5072 u84 84),Z1064,Z1064⟩,⟨Z1989,(R Z5778 u36 36),Z1989,Z1989⟩,⟨(R u49 Z2914 49),Z6719,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z357,Z3843,(R Z7653 u104 104),Z357⟩,⟨(R u82 Z1332 82),(R Z5220 u84 84),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2252,Z6019,Z2252,Z2252⟩,⟨Z3086,(R Z6854 u118 118),Z3086,Z3086⟩⟩,⟨⟨Z591,(R Z4791 u86 86),(R Z7757 u118 118),Z591⟩,⟨Z1495,(R (R Z5341 u86 86) u96 96),Z1495,Z1495⟩,⟨Z2478,(R Z6286 u118 118),Z2478,Z2478⟩,⟨(R u63 Z3233 63),(R Z6990 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4950 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,Z5573,Z1783,Z1783⟩,⟨Z2678,Z6579,Z2678,Z2678⟩,⟨Z3420,(R (R Z7130 u74 74) u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R Z7300 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),Z4998,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1860,(R Z5662 u96 96),Z1860,Z1860⟩,⟨(R u113 Z2743 113),Z6627,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3706,Z7578,(R u1 Z211 1)⟩,⟨(R u88 Z1158 88),(R Z5127 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u38 Z2046 38),Z5833,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2978,Z6769,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z423 1),Z3881,(R Z7692 u108 108),(R u1 Z423 1)⟩,⟨Z1396,(R (R Z5262 u84 84) u96 96),Z1396,Z1396⟩,⟨Z2339,(R Z6084 u108 108),Z2339,Z2339⟩,⟨(R Z3122 u108 108),(R Z6890 u74 74),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4878,(R Z7815 u118 118),(R u79 Z658 79)⟩,⟨Z1516,(R (R Z5374 u36 36) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6456,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),(R Z7019 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3557,(R Z7351 u118 118),(R u65 Z68 65)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z5020 u36 36),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1918 u102 102),(R (R Z5714 u36 36) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6656 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z263 38),Z3760,(R Z7612 u104 104),(R u38 Z263 38)⟩,⟨Z1260,(R Z5155 u36 36),Z1260,Z1260⟩,⟨(R u106 Z2167 106),Z5872,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3004,Z6812,Z3004,Z3004⟩⟩,⟨⟨(R Z485 u42 42),(R Z4565 u36 36),(R (R Z7716 u104 104) u118 118),(R Z485 u42 42)⟩,⟨Z1412,(R Z5290 u84 84),Z1412,Z1412⟩,⟨(R u38 Z2368 38),(R Z6136 u74 74),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3165 127),Z6937,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,Z4915,(R Z7849 u118 118),Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5411 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6512,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3292 127),(R Z7071 u74 74),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3604,(R Z7429 u108 108),(R u65 Z129 65)⟩,⟨Z979,Z5054,Z979,Z979⟩,⟨(R u38 Z1936 38),(R Z5751 u96 96),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2870,(R Z6688 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z320 15),Z3813,Z7637,(R u15 Z320 15)⟩,⟨Z1304,(R (R Z5194 u84 84) u86 86),Z1304,Z1304⟩,⟨Z2214,Z5988,Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6833,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z565,(R Z4758 u36 36),(R Z7739 u118 118),Z565⟩,⟨Z1455,(R (R Z5317 u36 36) u86 86),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6248,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,Z6978,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),(R Z4935 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5538 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6552 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,(R (R Z7111 u74 74) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z176,Z3644,Z7449,Z176⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5076 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2002,(R Z5782 u36 36),Z2002,Z2002⟩,⟨(R u49 Z2926 49),(R Z6724 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3854,(R Z7660 u104 104),(R Z374 u24 24)⟩,⟨Z1364,(R Z5231 u84 84),Z1364,Z1364⟩,⟨(R (R Z2266 u36 36) u42 42),Z6027,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3093,(R Z6861 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4815 u96 96),(R Z7764 u118 118),(R (R Z613 u74 74) u108 108)⟩,⟨Z1500,(R Z5350 u86 86),Z1500,Z1500⟩,⟨(R Z2503 u108 108),Z6312,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3238 63),Z6995,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4964,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z5604 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2685,Z6588,Z2685,Z2685⟩,⟨Z3451,(R Z7136 u74 74),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3462,(R (R (R Z7156 u74 74) u104 104) u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z753 79),Z4973,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1800,(R Z5615 u36 36),Z1800,Z1800⟩,⟨(R Z2696 u84 84),Z6600,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z188 u84 84),Z3680,Z7458,(R Z188 u84 84)⟩,⟨Z1086,(R Z5083 u86 86),Z1086,Z1086⟩,⟨(R Z2025 u104 104),(R Z5787 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6732 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3863,(R (R Z7671 u104 104) u118 118),(R u88 Z382 88)⟩,⟨Z1375,(R Z5243 u84 84),Z1375,Z1375⟩,⟨Z2304,Z6040,Z2304,Z2304⟩,⟨Z3099,(R Z6872 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z618,(R (R Z4849 u36 36) u96 96),(R Z7779 u104 104),Z618⟩,⟨Z1505,(R Z5360 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2515 49),Z6411,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3247 63),Z7000,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z7332,Z35⟩,⟨(R u79 Z786 79),(R Z5007 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5671 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u38 Z2756 38),(R (R Z6636 u104 104) u108 108),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3725,(R Z7583 u108 108),(R u65 Z227 65)⟩,⟨Z1171,Z5137,Z1171,Z1171⟩,⟨(R Z2105 u42 42),Z5855,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2989 u42 42),Z6784,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z450 65),Z4116,(R Z7698 u104 104),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5267 u84 84) u96 96),Z1401,Z1401⟩,⟨Z2347,(R Z6096 u118 118),Z2347,Z2347⟩,⟨(R u63 Z3127 63),(R Z6898 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z677,Z4890,(R (R Z7824 u104 104) u108 108),Z677⟩,⟨Z1523,(R (R Z5380 u36 36) u86 86),Z1523,Z1523⟩,⟨Z2541,(R Z6468 u104 104),Z2541,Z2541⟩,⟨(R u63 Z3265 63),(R (R Z7029 u108 108) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3572,(R Z7368 u118 118),(R u1 Z92 1)⟩,⟨Z926,Z5034,Z926,Z926⟩,⟨(R u38 Z1925 38),(R Z5728 u96 96),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2834 127),(R Z6667 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3765,(R Z7617 u104 104),(R Z295 u102 102)⟩,⟨Z1274,Z5178,Z1274,Z1274⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5915,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3009,Z6820,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z531 15),Z4696,(R Z7723 u108 108),(R u15 Z531 15)⟩,⟨Z1424,(R Z5303 u84 84),Z1424,Z1424⟩,⟨(R u106 Z2381 106),(R Z6148 u74 74),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3184,Z6961,Z3184,Z3184⟩⟩,⟨⟨Z707,(R (R Z4921 u84 84) u86 86),Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5416 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6527 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R Z3316 u96 96),(R Z7078 u74 74),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z152,Z3617,Z7435,Z152⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5062 u84 84) u96 96),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u38 Z1941 38),(R Z5765 u36 36),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2883 u24 24),(R Z6703 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3827,Z7644,(R u79 Z340 79)⟩,⟨Z1318,(R (R Z5200 u84 84) u86 86),Z1318,Z1318⟩,⟨(R Z2236 u108 108),Z6000,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),Z6840,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z580,(R Z4776 u84 84),Z7747,Z580⟩,⟨Z1478,(R Z5328 u86 86),Z1478,Z1478⟩,⟨Z2454,Z6260,Z2454,Z2454⟩,⟨Z3222,Z6983,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z732 15),(R Z4940 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5547 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2656,(R Z6563 u118 118),Z2656,Z2656⟩,⟨Z3395,(R Z7119 u74 74),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R (R Z7170 u74 74) u118 118),(R u1 Z15 1)⟩,⟨Z758,Z4978,Z758,Z758⟩,⟨Z1813,Z5643,Z1813,Z1813⟩,⟨Z2700,(R Z6611 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R Z192 u84 84),Z3688,(R Z7480 u108 108),(R Z192 u84 84)⟩,⟨(R Z1100 u24 24),(R Z5087 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u38 Z2033 38),Z5825,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2955 113),(R Z6738 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3873,(R Z7683 u118 118),(R u88 Z396 88)⟩,⟨Z1388,(R (R Z5248 u36 36) u84 84),Z1388,Z1388⟩,⟨Z2321,Z6063,Z2321,Z2321⟩,⟨Z3110,Z6880,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z634 15),(R Z4860 u36 36),(R Z7800 u104 104),(R u15 Z634 15)⟩,⟨Z1509,(R (R Z5365 u86 86) u96 96),Z1509,Z1509⟩,⟨(R u49 Z2522 49),(R Z6424 u104 104),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3251 127),(R Z7009 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,(R Z7338 u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R Z5011 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1885,Z5702,Z1885,Z1885⟩,⟨(R u38 Z2769 38),(R Z6644 u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3732,(R Z7592 u108 108),(R u65 Z238 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5146 u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2112 106),Z5859,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z2994 106),Z6790,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z471,(R Z4127 u86 86),Z7708,Z471⟩,⟨Z1405,(R (R Z5273 u36 36) u84 84),Z1405,Z1405⟩,⟨Z2352,(R Z6120 u74 74),Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6922,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z683,Z4898,(R (R Z7828 u104 104) u118 118),Z683⟩,⟨Z1536,(R Z5395 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2546 49),(R Z6487 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3269 63),(R Z7036 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3579,(R Z7382 u104 104),(R u65 Z115 65)⟩,⟨Z961,Z5045,Z961,Z961⟩,⟨(R u38 Z1929 38),(R Z5740 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2846 127),(R Z6675 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3774,(R (R Z7625 u108 108) u118 118),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1286 u81 81),Z5186,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5955,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨Z3018,(R Z6824 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z545 79),(R Z4740 u96 96),Z7727,(R u79 Z545 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5307 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2390,(R Z6160 u74 74),Z2390,Z2390⟩,⟨Z3195,(R Z6969 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z717,(R (R Z4926 u84 84) u96 96),Z717,Z717⟩,⟨Z1629,(R Z5470 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,(R Z7097 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3632,(R Z7439 u108 108),(R Z163 u36 36)⟩,⟨Z1048,(R Z5069 u84 84),Z1048,Z1048⟩,⟨Z1977,(R Z5775 u36 36),Z1977,Z1977⟩,⟨(R u88 Z2903 88),(R Z6712 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3831,Z7649,(R u79 Z346 79)⟩,⟨(R u82 Z1325 82),(R (R Z5206 u84 84) u86 86),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2241,(R Z6011 u108 108),Z2241,Z2241⟩,⟨Z3082,(R Z6846 u118 118),Z3082,Z3082⟩⟩,⟨⟨Z588,(R Z4782 u84 84),(R Z7751 u104 104),Z588⟩,⟨Z1490,(R Z5336 u86 86),Z1490,Z1490⟩,⟨Z2475,(R Z6276 u108 108),Z2475,Z2475⟩,⟨(R Z3227 u118 118),(R Z6987 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4946 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),Z5562,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2668 u36 36),Z6572,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3413,(R Z7125 u74 74),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3503,Z7297,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4987,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1847,(R Z5659 u96 96),Z1847,Z1847⟩,⟨(R u49 Z2719 49),Z6620,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3701,Z7575,(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R Z5104 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2040,Z5830,Z2040,Z2040⟩,⟨Z2965,Z6764,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z411 1),Z3878,Z7688,(R u1 Z411 1)⟩,⟨Z1393,(R Z5257 u84 84),Z1393,Z1393⟩,⟨Z2329,(R Z6076 u104 104),Z2329,Z2329⟩,⟨Z3119,(R Z6886 u74 74),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z648 79),(R Z4866 u36 36),(R Z7811 u108 108),(R u79 Z648 79)⟩,⟨Z1513,(R (R Z5370 u86 86) u96 96),Z1513,Z1513⟩,⟨(R u113 Z2527 113),Z6448,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),Z7015,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3543,(R Z7346 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5017 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R (R Z5711 u36 36) u96 96),Z1911,Z1911⟩,⟨(R u63 Z2808 63),(R Z6651 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z249,Z3756,Z7596,Z249⟩,⟨Z1235,(R Z5152 u36 36),Z1235,Z1235⟩,⟨(R u106 Z2119 106),Z5869,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u106 Z3001 106),Z6807,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4269 u86 86) u96 96),(R (R Z7713 u104 104) u108 108),(R Z482 u42 42)⟩,⟨Z1409,(R Z5286 u84 84),Z1409,Z1409⟩,⟨(R u38 Z2362 38),(R Z6127 u74 74),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3162 127),Z6934,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z691,Z4907,(R (R Z7844 u108 108) u118 118),Z691⟩,⟨(R Z1549 u96 96),(R Z5406 u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2570 113),Z6496,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3273 63),(R Z7058 u74 74),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,Z7424,(R u65 Z126 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z5051,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u38 Z1933 38),(R Z5748 u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2852 127),(R (R Z6683 u108 108) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3799,Z7633,(R u15 Z309 15)⟩,⟨Z1294,Z5190,Z1294,Z1294⟩,⟨Z2198,Z5980,Z2198,Z2198⟩,⟨(R u127 Z3045 127),Z6829,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4749,Z7731,(R u79 Z556 79)⟩,⟨Z1447,(R Z5311 u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6168 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,Z6974,Z3200,Z3200⟩⟩,⟨⟨Z721,(R Z4932 u84 84),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5521 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6547,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,(R (R Z7105 u74 74) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3639,Z7445,(R Z167 u36 36)⟩,⟨Z1069,(R Z5073 u86 86),Z1069,Z1069⟩,⟨Z1990,(R Z5779 u36 36),Z1990,Z1990⟩,⟨(R u49 Z2917 49),Z6720,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z360,Z3845,(R Z7655 u108 108),Z360⟩,⟨(R Z1337 u74 74),(R Z5222 u84 84),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2261,Z6020,Z2261,Z2261⟩,⟨Z3087,(R Z6856 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z599,(R Z4795 u86 86),(R Z7759 u108 108),Z599⟩,⟨Z1496,(R (R Z5342 u36 36) u86 86),Z1496,Z1496⟩,⟨Z2479,(R Z6287 u118 118),Z2479,Z2479⟩,⟨(R u63 Z3234 63),Z6991,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4951 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),Z5581,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2679,Z6580,Z2679,Z2679⟩,⟨Z3432,(R Z7133 u74 74),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,Z7303,(R u65 Z27 65)⟩,⟨(R u15 Z766 15),Z5000,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5667 u36 36),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2744 113),Z6628,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3716,Z7579,(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),(R Z5128 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2050,Z5834,Z2050,Z2050⟩,⟨Z2980,(R Z6772 u104 104),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z426 1),Z3882,Z7693,(R u1 Z426 1)⟩,⟨Z1397,(R (R Z5263 u84 84) u96 96),Z1397,Z1397⟩,⟨Z2342,Z6087,Z2342,Z2342⟩,⟨(R Z3123 u108 108),(R Z6891 u74 74),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4879,Z7816,(R u79 Z659 79)⟩,⟨Z1517,(R (R Z5376 u36 36) u86 86),Z1517,Z1517⟩,⟨(R u113 Z2532 113),Z6460,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3559,Z7352,(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5030,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z1919 u102 102),(R (R Z5715 u36 36) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2820 63),Z6659,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u38 Z267 38),Z3761,(R (R Z7613 u104 104) u108 108),(R u38 Z267 38)⟩,⟨Z1262,(R Z5156 u36 36),Z1262,Z1262⟩,⟨(R u106 Z2168 106),Z5874,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3005 106),(R Z6816 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z512,(R Z4577 u36 36),(R Z7717 u104 104),Z512⟩,⟨Z1413,(R Z5299 u84 84),Z1413,Z1413⟩,⟨(R u106 Z2375 106),(R Z6140 u74 74),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3166 127),(R Z6939 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z696,Z4916,(R Z7852 u118 118),Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5412 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6515 u108 108),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3293 127),(R Z7072 u74 74),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,Z7431,(R u65 Z130 65)⟩,⟨Z980,Z5055,Z980,Z980⟩,⟨(R u38 Z1937 38),(R Z5752 u96 96),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2871,Z6692,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z328 79),Z3814,(R Z7638 u108 108),(R u79 Z328 79)⟩,⟨Z1307,(R (R Z5195 u84 84) u86 86),Z1307,Z1307⟩,⟨Z2215,Z5991,Z2215,Z2215⟩,⟨(R u127 Z3056 127),Z6835,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z567,Z4762,(R Z7741 u104 104),Z567⟩,⟨Z1465,(R Z5323 u86 86),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6252,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3213,Z6979,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z727 15),(R Z4936 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5540 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6555,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3355,(R Z7115 u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z178,Z3647,Z7450,Z178⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5077 u86 86) u96 96),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2015,(R Z5783 u36 36),Z2015,Z2015⟩,⟨(R u49 Z2929 49),(R Z6726 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z375,Z3858,(R Z7665 u118 118),Z375⟩,⟨Z1366,(R Z5232 u84 84),Z1366,Z1366⟩,⟨(R (R Z2268 u36 36) u42 42),Z6028,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3094,Z6862,Z3094,Z3094⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4818,(R Z7766 u118 118),(R (R Z614 u74 74) u108 108)⟩,⟨Z1501,(R Z5351 u86 86),Z1501,Z1501⟩,⟨(R Z2504 u104 104),(R Z6323 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3239 63),(R Z6996 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4966,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1796,(R Z5606 u96 96),Z1796,Z1796⟩,⟨Z2687,Z6591,Z2687,Z2687⟩,⟨Z3452,(R Z7149 u74 74),Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34960 ok34960)
