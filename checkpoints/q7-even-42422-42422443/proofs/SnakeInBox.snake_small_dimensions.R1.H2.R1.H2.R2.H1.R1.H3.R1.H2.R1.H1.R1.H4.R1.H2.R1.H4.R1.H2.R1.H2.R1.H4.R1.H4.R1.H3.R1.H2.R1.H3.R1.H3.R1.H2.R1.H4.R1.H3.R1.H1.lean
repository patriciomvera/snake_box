import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s24411 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819744752043212816) (lf 90117) (lf 90117)) (node (lf 11142328850567594852366) (lf 9298023783451228373008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 647241) (lf 115454224138248) (lf 647241) (lf 647241)) (node (lf 8121147479) (lf 1098993765584617510) (lf 8121147479) (lf 8121147479))) (node (node (lf 24740957888517) (lf 7516741676) (lf 24740957888517) (lf 24740957888517)) (node (lf 135252682399922) (lf 9298059818845317169180) (lf 135252682399922) (lf 135252682399922)) (node (lf 5973401685) (lf 1098955282677268492) (lf 5973401685) (lf 5973401685)) (node (lf 139104664527069) (lf 1062960569982206008) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 1135002771931168814) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 801734195516096532) (lf 1892581) (lf 1892581)) (lf 3195157)) (node (node (lf 1564823) (lf 6420169578360718196752) (lf 1564823) (lf 1564823)) (node (lf 118760746303684) (lf 9150503900445091135552) (lf 118760746303684) (lf 118760746303684)) (node (lf 68726792233005) (lf 990885382684229668) (lf 68726792233005) (lf 68726792233005)) (lf 3244369))) (node (node (node (lf 1597579) (lf 107212048302096) (lf 1597579) (lf 1597579)) (node (lf 133602945179827) (lf 963849490866536464) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438002440724053245970) (lf 107756703383560) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515480) (lf 7305757423382114566186) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 918813498284261508) (lf 963877534318641198) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001394393267) (lf 837768490630152236) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765696388745191374874) (lf 846753699786588172) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2105595) (lf 8117513251714218213436) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 927851487487967304) (lf 3959644179) (lf 3959644179)) (node (lf 614467) (lf 7600977391653600460852) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 111055640920084) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 303139) (lf 900799095143497744) (lf 303139) (lf 303139)) (node (lf 5167996997) (lf 1117002666804641864) (lf 5167996997) (lf 5167996997)) (node (lf 16040943823) (lf 134148203675684) (lf 16040943823) (lf 16040943823)) (lf 3440993))) (node (node (node (lf 13154484357) (lf 864780749122306076) (lf 13154484357) (lf 13154484357)) (node (lf 64325524299827) (lf 900805692213264412) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076869) (lf 945863679390810120) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615675) (lf 990889780730855474) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 981883685752750132) (lf 13892968591) (lf 13892968591)) (node (lf 33539064438813) (lf 102260219002924) (lf 33539064438813) (lf 33539064438813)) (node (lf 51133398294557) (lf 8707754992490189996044) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 8707809066472044118084) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127537679366701088780) (lf 1135019269370642508) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 918844288368394372) (lf 9298276004821570879540) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892551) (lf 945863679390810132) (lf 1892551) (lf 1892551)) (lf 3522863)) (node (node (lf 32438747504683) (lf 7895990169053459496976) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625468997) (lf 136347495825492) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662515) (lf 990902974870536228) (lf 16443662515) (lf 16443662515)) (lf 3252619))) (node (node (node (lf 9597722763) (lf 100066497314860) (lf 9597722763) (lf 9597722763)) (node (lf 134153036538034) (lf 819740899725983772) (lf 134153036538034) (lf 134153036538034)) (node (lf 48934106587159) (lf 882782497342128140) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672658419772) (lf 972880879511109688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161240211) (lf 100066497790006) (lf 14161240211) (lf 14161240211)) (node (lf 103916399665309) (lf 112157702848556) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103053652125) (lf 103358119837716) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293443) (lf 8117540285406610391122) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 981902379597906006) (lf 270363) (lf 270363)) (node (lf 8486466154191170060422) (lf 864793390553235514) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 1062970465587003412) (lf 16846266603) (lf 16846266603)) (lf 3473729)) (node (node (lf 33538124898317) (lf 7379517363785671557136) (lf 33538124898317) (lf 33538124898317)) (node (lf 1062962225558880396) (lf 1062926485121237000) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104933028083) (lf 846774590507466790) (lf 139104933028083) (lf 139104933028083)) (lf 3408255)))) (node (node (node (node (lf 155659) (lf 878307490117713936) (lf 155659) (lf 155659)) (node (lf 16040452239) (lf 8043681215233716191248) (lf 16040452239) (lf 16040452239)) (node (lf 7583948817) (lf 134148203511816) (lf 7583948817) (lf 7583948817)) (node (lf 16712130803) (lf 1099008059235991590) (lf 16712130803) (lf 16712130803))) (node (node (lf 81000834017453136398098442) (lf 138549404860460) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 66524279136309) (lf 9298077833243826683932) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973385289) (lf 6567806579146423091212) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131228) (lf 1062968266563715128) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1761431) (lf 1135009371618508858) (lf 1761431) (lf 1761431)) (node (lf 1581121) (lf 7084387492795500675124) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1062942977795899412) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 4362346525) (lf 7379400270195359711248) (lf 4362346525) (lf 4362346525)) (node (lf 120410416455883) (lf 963875880890449984) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127590605) (lf 846774590507466788) (lf 139104127590605) (lf 139104127590605)) (lf 3490133))) (node (node (node (lf 1089541) (lf 1134996725959720976) (lf 1089541) (lf 1089541)) (node (lf 133602945163411) (lf 1134986279256752144) (lf 133602945163411) (lf 133602945163411)) (node (lf 1089988771729391762) (lf 118753161838600) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13872528070710259286072) (lf 8707709972986590625834) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1171471) (lf 107214061568046) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 98961684070444) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1098955282677432332) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 8707854098070271393852) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 109962102440008) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 9298077846437966217268) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 129749620293652) (lf 7852564517) (lf 7852564517)) (lf 3309863)) (node (node (lf 1400995) (lf 963849490866208784) (lf 1400995) (lf 1400995)) (node (lf 51132458688581) (lf 981896874993287244) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 1062952873400696868) (lf 16040714415) (lf 16040714415)) (lf 3162467))) (node (node (node (lf 4765048839) (lf 89620667334684) (lf 4765048839) (lf 4765048839)) (node (lf 33538930286629) (lf 1116978477548273692) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 1098987168514752520) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599003) (lf 8707709977384637136946) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 1116999922052169780) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738221977629) (lf 918839882200645676) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389369941) (lf 8117513225325939146764) (lf 8389369941) (lf 8389369941)) (node (lf 8657969217) (lf 9002983993249698086980) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736230924) (lf 113260637323342) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 864791189650931766) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 1098986069003108372) (lf 2040039) (lf 2040039)) (lf 3506487)) (node (node (lf 90068884532266470469812234) (lf 9297942718657935556624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121509793849541) (lf 1135043453861691504) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315699) (lf 1062964968028782628) (lf 16846315699) (lf 16846315699)) (lf 3449251))) (node (node (node (lf 11476787339) (lf 109962102112300) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 837755298235498524) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713690646) (lf 1062926485121302540) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 139105067245805) (lf 891820483057057848) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46731190509573) (lf 1135014320695902262) (lf 46731190509573) (lf 46731190509573)) (node (lf 139101174472885) (lf 7516880940) (lf 139101174472885) (lf 139101174472885)) (node (lf 138553297830044) (lf 118753161674772) (lf 138553297830044) (lf 138553297830044)) (node (lf 3211529) (lf 9003074072938827055186) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 1135024766928781398) (lf 221199) (lf 221199)) (node (lf 48933166964805) (lf 927843785336537146) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 103358119854116) (lf 16040943787) (lf 16040943787)) (lf 3178821)) (node (node (lf 59927477723173) (lf 819734304535265296) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 103358119706632) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 108856349229094) (lf 139104933028021) (lf 139104933028021)) (lf 102265520676922)))) (node (node (node (node (lf 1204357) (lf 918841536031588368) (lf 1204357) (lf 1204357)) (node (lf 1433745) (lf 7600977371862391160848) (lf 1433745) (lf 1433745)) (node (lf 7583932433) (lf 93462246801416) (lf 7583932433) (lf 7583932433)) (node (lf 16577880279) (lf 846770192461004842) (lf 16577880279) (lf 16577880279))) (node (node (lf 112709673787531) (lf 837765199141748782) (lf 112709673787531) (lf 112709673787531)) (node (lf 11511308769138242404404) (lf 1116978477548601372) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 14564384969) (lf 7305676342096147333132) (lf 14564384969) (lf 14564384969)) (node (lf 9335178535360133824700) (lf 1099008059235991608) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1310870) (lf 927848738507571264) (lf 1310870) (lf 1310870)) (node (lf 11806492703664705601568) (lf 7527136372163099492404) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 882803388063301652) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 532513) (lf 8043483056850111528976) (lf 532513) (lf 532513)) (node (lf 120410282221707) (lf 918844282663174216) (lf 120410282221707) (lf 120410282221707)) (node (lf 138554371817676) (lf 1098976173398310948) (lf 138554371817676) (lf 138554371817676)) (lf 3490135))) (node (node (node (lf 4630585349) (lf 107212853051420) (lf 4630585349) (lf 4630585349)) (node (lf 8929061900174174208146) (lf 9298140877041540218896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327403610195) (lf 882808885621522440) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130777) (lf 8707755008982864412714) (lf 16712130777) (lf 16712130777))) (node (node (lf 3154239499) (lf 819754099167117364) (lf 3154239499) (lf 3154239499)) (node (lf 1548349) (lf 864791188308672556) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 9002857861673805905932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 8707755023276515573828) (lf 2023615) (lf 2023615))) (node (node (lf 12550627467) (lf 927853684363739212) (lf 12550627467) (lf 12550627467)) (node (lf 46734412128261) (lf 98963563380788) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876165) (lf 909830483788398612) (lf 1876165) (lf 1876165)) (lf 3309867)) (node (node (lf 10773348923200854310916) (lf 1134986279256424464) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51132458688525) (lf 1117004865827897420) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723052) (lf 945863679390810148) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244397))) (node (node (node (lf 1188959098322862084) (lf 981891931620196380) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64325255864357) (lf 7084360458003596869660) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327672045589) (lf 1062968266563715080) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846250203) (lf 9002902918560800620594) (lf 16846250203) (lf 16846250203))) (node (node (lf 1204243) (lf 864791194952532022) (lf 1204243) (lf 1204243)) (node (lf 68723839311901) (lf 1135012667535654956) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369885) (lf 9002983962463372509196) (lf 8389369885) (lf 8389369885)) (node (lf 17249018049) (lf 8117513257211776352326) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682637) (lf 117660831105108) (lf 121506840682637) (lf 121506840682637)) (node (lf 127007486189767) (lf 981884780365381686) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876169) (lf 1098989367538040852) (lf 1876169) (lf 1876169)) (lf 3391803)) (node (node (lf 837765199679471754) (lf 7527082309176361648144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 121509793849485) (lf 990896933999181884) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867109) (lf 1062970465587003428) (lf 68727597867109) (lf 68727597867109)) (lf 3219847))) (node (node (node (lf 13624500363) (lf 10939433004) (lf 13624500363) (lf 13624500363)) (node (lf 31339772698647) (lf 7527136358968959959068) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 76969572335628) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180221) (lf 990899676335603768) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182981059645553156114) (lf 918836589504331834) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1135012671898730676) (lf 1117010363385823276) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 761945) (lf 93461307244564) (lf 761945) (lf 761945)) (node (lf 3178765) (lf 9003074078436385194076) (lf 3178765) (lf 3178765))) (node (node (lf 1319067) (lf 1135026963804553306) (lf 1319067) (lf 1319067)) (node (lf 5973286981) (lf 981886980865081402) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023324234301610) (lf 129749620146212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342661)) (node (node (lf 11068532865973856059428) (lf 837748703044780048) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 131405532684431) (lf 134148203380744) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298276040563618513076) (lf 882808885621522470) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878287698908119056)))) (node (node (node (node (lf 1204359) (lf 963877532305375248) (lf 1204359) (lf 1204359)) (node (lf 32439284441139) (lf 927820693713305616) (lf 32439284441139) (lf 32439284441139)) (node (lf 925713) (lf 97860293378056) (lf 925713) (lf 925713)) (node (lf 16577650871) (lf 990885382684344362) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479126669) (lf 927837191689322542) (lf 112710479126669) (lf 112710479126669)) (node (lf 94905178124558541550665754) (lf 1116978477548830748) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 8707628891700623392780) (lf 1794139) (lf 1794139)) (node (lf 1056879) (lf 8707746011679214305340) (lf 1056879) (lf 1056879))) (node (node (lf 1769632) (lf 105564055928896) (lf 1769632) (lf 1769632)) (node (lf 1153027620231151776) (lf 9298023803242437673012) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990851) (lf 1098976173398310932) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 1319057) (lf 783705503087034384) (lf 1319057) (lf 1319057)) (node (lf 8634004080183119200394) (lf 109958679658568) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211023) (lf 111055640920100) (lf 7584211023) (lf 7584211023)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 878300893853155356) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579237) (lf 810733698323677212) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995624981) (lf 1062952873400696840) (lf 51132995624981) (lf 51132995624981)) (node (lf 17249018073) (lf 9003074050948594499626) (lf 17249018073) (lf 17249018073))) (node (node (lf 11745222795) (lf 918841538447507508) (lf 11745222795) (lf 11745222795)) (node (lf 68723839311931) (lf 100063074762796) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241869901) (lf 7969876222341210996748) (lf 6241869901) (lf 6241869901)) (node (lf 8658067577) (lf 8707773037675025088580) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 981896882039767116) (lf 1286173) (lf 1286173)) (node (lf 97926681115943859833552900) (lf 981883682330198068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 1062952873400696852) (lf 1892455) (lf 1892455)) (lf 3359023)) (node (node (lf 10846928735012479320070) (lf 7379481334988652527632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167947789) (lf 1135020364117442638) (lf 5167947789) (lf 5167947789)) (node (lf 7718199347) (lf 1098986069003108388) (lf 7718199347) (lf 7718199347)) (lf 3482023))) (node (node (node (lf 1188989885118226436) (lf 1135014318951071772) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 64325524299797) (lf 810733702350274588) (lf 64325524299797) (lf 64325524299797)) (node (lf 102762974726246480931749908) (lf 76968230027276) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727732084845) (lf 9002983983354093436978) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5570453523) (lf 100066497560630) (lf 5570453523) (lf 5570453523)) (node (lf 68723570745373) (lf 1135017065582231596) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718491165) (lf 2550431764) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195139) (lf 9002956974950468698186) (lf 3195139) (lf 3195139))) (node (node (lf 990895282853224602) (lf 13087146068) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393151111) (lf 1116992771199991862) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742795) (lf 1098993765584617492) (lf 7315742795) (lf 7315742795)) (lf 3350935)) (node (node (lf 8633913991695749628042) (lf 8043591143241168617488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886822541) (lf 765688905285599240) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528305913909) (lf 93462246801446) (lf 66528305913909) (lf 66528305913909)) (lf 3506557))) (node (node (node (lf 15944059559941) (lf 119857706909740) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633258023) (lf 9298023790048298139676) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 945832893064970252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224719037) (lf 1062958370958917688) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237015) (lf 102265520816186) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 810743597954924590) (lf 532543) (lf 532543)) (node (lf 876645) (lf 107756703236116) (lf 876645) (lf 876645)) (lf 3326221)) (node (node (lf 1826977) (lf 138549404860528) (lf 1826977) (lf 1826977)) (node (lf 119310502125765) (lf 9298059838636526469184) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 882798990016725028) (lf 68727060930637) (lf 68727060930637)) (lf 3342663)) (node (node (lf 25841409253391) (lf 7527136352371890192400) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998018190) (lf 3758391304) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982748852) (lf 891820483057057830) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 783715955024183312))))) (node (node (node (node (node (lf 155653) (lf 837759150552727568) (lf 155653) (lf 155653)) (node (lf 11142328850567594819598) (lf 7527172381168909221904) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583948873) (lf 118753161674760) (lf 7583948873) (lf 7583948873)) (node (lf 8121147447) (lf 1062968266563715110) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217805837) (lf 13087146028) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974220161174) (lf 918820091528314908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882133) (lf 76969572352012) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104664527037) (lf 990907372917112888) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1237139) (lf 102265521045562) (lf 1237139) (lf 1237139)) (node (lf 1564859) (lf 1116988373153480750) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 93462246801428) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 1826967) (lf 6641530507245635469328) (lf 1826967) (lf 1826967)) (node (lf 1663051) (lf 927847083871420480) (lf 1663051) (lf 1663051)) (node (lf 110016382146554406048989228) (lf 1062942977795899428) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162451))) (node (node (node (lf 1335443) (lf 1116982327450206224) (lf 1335443) (lf 1335443)) (node (lf 102816485367955) (lf 981863889644453904) (lf 102816485367955) (lf 102816485367955)) (node (lf 102158438020456222074355730) (lf 108856349229064) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13872528070710259515448) (lf 7748479281151949111338) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 918820095555379338) (lf 981880387217866798) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 138001394393259) (lf 864790088797028396) (lf 138001394393259) (lf 138001394393259)) (node (lf 12765696388745191309338) (lf 882782497342423052) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105591) (lf 9002956967253887303740) (lf 2105591) (lf 2105591))) (node (node (lf 3959644171) (lf 109964249694280) (lf 3959644171) (lf 3959644171)) (node (lf 680003) (lf 918833285667848244) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 115454224302100) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 319523) (lf 918813493921415184) (lf 319523) (lf 319523)) (node (lf 6241755211) (lf 1135017065582559304) (lf 6241755211) (lf 6241755211)) (node (lf 16040943791) (lf 882808885621522468) (lf 16040943791) (lf 16040943791)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 918823944650850332) (lf 2617319431) (lf 2617319431)) (node (lf 29140480991253) (lf 918820090991181852) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672078421) (lf 990899676335603720) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255135803) (lf 1062947375842525234) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 981891933230809140) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860077) (lf 102262098051116) (lf 68723570860077) (lf 68723570860077)) (node (lf 51133398229021) (lf 8117477196528920117260) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056889) (lf 9002956971651933814852) (lf 1056889) (lf 1056889))) (node (node (lf 85837127663781805736280084) (lf 113262784577614) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 8043618185729653817398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 972885277557686292) (lf 16040911047) (lf 16040911047)) (lf 3162419)) (node (node (lf 25841543503883) (lf 8043564121643404345360) (lf 25841543503883) (lf 25841543503883)) (node (lf 51132458639373) (lf 138546787516500) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 1062960569982205988) (lf 16577880275) (lf 16577880275)) (lf 3375481))) (node (node (node (lf 10403029131) (lf 102265520603180) (lf 10403029131) (lf 10403029131)) (node (lf 16376045746) (lf 8043600157037493141532) (lf 16376045746) (lf 16376045746)) (node (lf 12618104419557713788998) (lf 909804095509004300) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 114852675792889672658288700) (lf 990895278289027128) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14161436819) (lf 107214598438966) (lf 14161436819) (lf 14161436819)) (node (lf 139100906021045) (lf 1135019264605519916) (lf 139100906021045) (lf 139100906021045)) (node (lf 138553297944780) (lf 107756703219732) (lf 138553297944780) (lf 138553297944780)) (node (lf 3318163) (lf 8707836095766389784658) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 117660831318102) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 9150449853951027707962) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 1098999263142838292) (lf 15906726091) (lf 15906726091)) (lf 3506497)) (node (node (lf 59927477723179) (lf 7527091316375616405520) (lf 59927477723179) (lf 59927477723179)) (node (lf 1062970472097464460) (lf 2416082952) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905641320629) (lf 1098976173398310950) (lf 136905641320629) (lf 136905641320629)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900809545336029200) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971407) (lf 900799097828081680) (lf 131403384971407) (lf 131403384971407)) (node (lf 630857) (lf 3758407688) (lf 630857) (lf 630857)) (node (lf 16712130791) (lf 801734195918815274) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136196747268) (lf 810743601377476654) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 66524816023607) (lf 927827292662120476) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901717) (lf 765688906225369100) (lf 8120901717) (lf 8120901717)) (node (lf 9445872513900345131196) (lf 1098997064119550008) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282159251) (lf 1135014320964337722) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 837768494254080052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 1098971775351734292) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 270365) (lf 7600761199080276983824) (lf 270365) (lf 270365)) (node (lf 129206509478091) (lf 981890279399964736) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135037413930598604) (lf 882803388063301668) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3359063))) (node (node (node (lf 872488965) (lf 1134986279256612880) (lf 872488965) (lf 872488965)) (node (lf 6863008549520194945170) (lf 963849492611383312) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089990970752647314) (lf 120952453529608) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710125068344) (lf 9002857878166480322602) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1140973579) (lf 1116988376039227438) (lf 1140973579) (lf 1140973579)) (node (lf 9224227824150620029082) (lf 98963563118636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 7969840193544191967244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 9003002003250161090620) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 109964249923656) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 927840486801653812) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 134148203675668) (lf 6778560549) (lf 6778560549)) (lf 3326247)) (node (node (lf 1466531) (lf 981863889644126224) (lf 1466531) (lf 1466531)) (node (lf 59928551710789) (lf 112157702914124) (lf 59928551710789) (lf 59928551710789)) (node (lf 1076488969238724782) (lf 1098981670956531748) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3309923))) (node (node (node (lf 13355835527) (lf 107212853379100) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286613) (lf 1134992876326191132) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610133) (lf 990907372917112840) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980598971) (lf 9002857882564526833714) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956877) (lf 1135006073083625524) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311925) (lf 105558753935404) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241820701) (lf 9002956940865608237068) (lf 6241820701) (lf 6241820701)) (node (lf 1056833) (lf 8707854102468317904964) (lf 1056833) (lf 1056833))) (node (node (lf 103914386186381) (lf 113262784806990) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217785703672605851654) (lf 864791191529979958) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 1098987168514752532) (lf 1892553) (lf 1892553)) (lf 3522871)) (node (node (lf 102816082649227) (lf 6862999522521609830416) (lf 102816082649227) (lf 102816082649227)) (node (lf 130305886871749) (lf 107756703440904) (lf 130305886871749) (lf 130305886871749)) (node (lf 16309182643) (lf 1098993765584617508) (lf 16309182643) (lf 16309182643)) (lf 3506553))) (node (node (node (lf 13624270987) (lf 109964249595948) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 837755300114546716) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 1098955282677137420) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245789) (lf 909834881834975288) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 46732801187861) (lf 864793393975787578) (lf 46732801187861) (lf 46732801187861)) (node (lf 139101174472861) (lf 136347495596076) (lf 139101174472861) (lf 139101174472861)) (node (lf 1827035) (lf 120952453365780) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 8707854113463434182744) (lf 3227913) (lf 3227913))) (node (node (lf 188431) (lf 119857707090010) (lf 188431) (lf 188431)) (node (lf 40136939708425) (lf 102262098264122) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 107756703236132) (lf 16846250187) (lf 16846250187)) (lf 3195205)) (node (node (lf 59926403915789) (lf 9297978747454954586128) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 107756703088648) (lf 5302214727) (lf 5302214727)) (node (lf 136905641205941) (lf 118753161838630) (lf 136905641205941) (lf 136905641205941)) (lf 112163272884259)))) (node (node (node (node (lf 1335429) (lf 927831143100301328) (lf 1335429) (lf 1335429)) (node (lf 1581201) (lf 918813494458548240) (lf 1581201) (lf 1581201)) (node (lf 925769) (lf 846770192460890120) (lf 925769) (lf 925769)) (node (lf 16577880247) (lf 882798990016839722) (lf 16577880247) (lf 16577880247))) (node (node (lf 112710479093899) (lf 864786796906020910) (lf 112710479093899) (lf 112710479093899)) (node (lf 1531963) (lf 1134992876326518812) (lf 1531963) (lf 1531963)) (node (lf 16711885015) (lf 7748398199865981878284) (lf 16711885015) (lf 16711885015)) (node (lf 9445872510601273245884) (lf 7305793462074738245692) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14496825494) (lf 105564055699520) (lf 14496825494) (lf 14496825494)) (node (lf 11806492703664705568800) (lf 864790090139303988) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 891810587452260372) (lf 1990891) (lf 1990891)) (lf 3408159)) (node (node (lf 1319069) (lf 702640714223419408) (lf 1319069) (lf 1319069)) (node (lf 129207314800843) (lf 927851481917931592) (lf 129207314800843) (lf 129207314800843)) (node (lf 1135037413930598604) (lf 103358120001572) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3539287))) (node (node (node (lf 1409392645) (lf 783715955829489692) (lf 1409392645) (lf 1409392645)) (node (lf 8929061901273685835922) (lf 1116971880479064080) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369429) (lf 891816085010481160) (lf 48933972369429) (lf 48933972369429)) (node (lf 17249018101) (lf 8707836073776157229098) (lf 17249018101) (lf 17249018101))) (node (node (lf 3154239495) (lf 837768497676632116) (lf 3154239495) (lf 3154239495)) (node (lf 35738222026805) (lf 900819985864507436) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956382669815962) (lf 7305793435686459179020) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 9002902928456405270596) (lf 1958111) (lf 1958111))) (node (node (lf 14698111115) (lf 927853686511222860) (lf 14698111115) (lf 14698111115)) (node (lf 97926090784102505085681668) (lf 1116991671688134708) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 945859281344233492) (lf 16443613413) (lf 16443613413)) (lf 3375405)) (node (node (lf 10773348927598900822020) (lf 6641611572038928285712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 981897974504915022) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 972885277557686308) (lf 1990771) (lf 1990771)) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 89620667564060) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864341) (lf 7379508363183486566428) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1062970465587003400) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 8707773027779420438578) (lf 16846250171) (lf 16846250171))) (node (node (lf 1543675923) (lf 918834390481076278) (lf 1543675923) (lf 1543675923)) (node (lf 33538661785629) (lf 927851479636181036) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718556749) (lf 8707854071681992327180) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304157634752) (lf 9002956972751445442630) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 121508719730829) (lf 119857706909780) (lf 121508719730829) (lf 121508719730829)) (node (lf 113812943986823) (lf 100063075008566) (lf 113812943986823) (lf 113812943986823)) (node (lf 2040009) (lf 972892974139195412) (lf 2040009) (lf 2040009)) (lf 3473723)) (node (node (lf 1053944579064422562) (lf 7600869285471334072336) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130305886871693) (lf 1004423675799896124) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867093) (lf 1098999263142838308) (lf 68727597867093) (lf 68727597867093)) (lf 3375485))) (node (node (node (lf 1155085) (lf 13086916652) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 864776895999770652) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 846753699786424332) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067049149) (lf 1062957271447273528) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10182981059645083369476) (lf 918841538850160698) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1135012671898730652) (lf 119854284357676) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 761889) (lf 97859890626580) (lf 761889) (lf 761889)) (lf 3195149)) (node (node (lf 1319063) (lf 1135026965952036954) (lf 1319063) (lf 1319063)) (node (lf 4899512329) (lf 1135009369001164858) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 801734195516096548) (lf 1941613) (lf 1941613)) (lf 3162439)) (node (node (lf 11068532865973856059404) (lf 9150422809263519252496) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1071978770998051014) (lf 2550431752) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135043461982863540) (lf 945859281344233510) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 89619861700624)))) (node (node (node (node (lf 1335431) (lf 981874338628845584) (lf 1335431) (lf 1335431)) (node (lf 32439284424723) (lf 927820695592353808) (lf 32439284424723) (lf 32439284424723)) (node (lf 12396716463577138528272) (lf 882803388063301640) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 9150697582724241866934) (lf 1062942977796014122) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112710479093893) (lf 927848737299611694) (lf 112710479093893) (lf 112710479093893)) (node (lf 94905178124558541550600218) (lf 1134992876326748188) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398278219) (lf 9002776796880513089548) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007735) (lf 9002893916859104002108) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 107215269527616) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 900818887158333492) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 103358120001556) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 1581217) (lf 810727101253910544) (lf 1581217) (lf 1581217)) (node (lf 8634058123378647646346) (lf 1135017065582329928) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 118753161838628) (lf 7584210991) (lf 7584210991)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 819744752848519196) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579221) (lf 819740897712635932) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 1098981670956531720) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315284696) (lf 846774590507515954) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13892706443) (lf 98966985932852) (lf 13892706443) (lf 13892706443)) (node (lf 33539064504365) (lf 1116992771199516716) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389369947) (lf 8117450174931155845132) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 9002920942854914785348) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 112161125695564) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907840344261) (lf 9150566944242804670516) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 1098981670956531732) (lf 6912794663) (lf 6912794663)) (lf 3408175)) (node (node (lf 10847144907794593103878) (lf 7527055287578597376016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7315628109) (lf 117655261069396) (lf 7315628109) (lf 7315628109)) (node (lf 16577896691) (lf 990900775847247908) (lf 16577896691) (lf 16577896691)) (lf 3539313))) (node (node (node (lf 2885787659) (lf 95668450738220) (lf 2885787659) (lf 2885787659)) (node (lf 64324987297813) (lf 9150395794262824747036) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 765688905285664780) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329366109) (lf 9003001997752602951730) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013723795) (lf 107214598209590) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187765) (lf 927853678659469356) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766861) (lf 93461307228180) (lf 139103053766861) (lf 139103053766861)) (node (lf 3219847) (lf 8707854105766852788298) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939724) (lf 136350381572180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8486466157489772093634) (lf 7527136375461634375738) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742763) (lf 990910671452045332) (lf 7315742763) (lf 7315742763)) (lf 3375425)) (node (node (lf 33538124898341) (lf 810727105280507920) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306960629901) (lf 76969572139016) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329169461) (lf 846770192460890150) (lf 68727329169461) (lf 68727329169461)) (lf 3539325))) (node (node (node (lf 24740957921293) (lf 119859854393388) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 900805693018800156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 972854491231846412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304224653533) (lf 1098987168514752568) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3691175955) (lf 107214866645050) (lf 3691175955) (lf 3691175955)) (node (lf 516155) (lf 837765195719196718) (lf 516155) (lf 516155)) (node (lf 876647) (lf 115454224154644) (lf 876647) (lf 876647)) (lf 3375377)) (node (node (lf 1269911) (lf 138551552344176) (lf 1269911) (lf 1269911)) (node (lf 13490512069) (lf 7600977398250670227520) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 891806189405683748) (lf 68727060930605) (lf 68727060930605)) (lf 3162443)) (node (node (lf 61026049810471) (lf 7600923328666862616592) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 103358119837704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 945863679390810150) (lf 2023543) (lf 2023543)) (lf 810727101253836816))))) (node (node (node (node (node (lf 90119) (lf 878304191582781456) (lf 90119) (lf 90119)) (node (lf 11745452175) (lf 7600959357463881646096) (lf 11745452175) (lf 11745452175)) (node (lf 925775) (lf 120952453365768) (lf 925775) (lf 925775)) (node (lf 7986798647) (lf 1062970465587003430) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000833945388945089052676) (lf 136350381572140) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135252682399894) (lf 8043699236229295472668) (lf 135252682399894) (lf 135252682399894)) (node (lf 5973401673) (lf 846753699786440716) (lf 5973401673) (lf 5973401673)) (node (lf 139104664395965) (lf 1062964968028782648) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1237127) (lf 107214866874426) (lf 1237127) (lf 1237127)) (node (lf 1564855) (lf 1135002771931398190) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 846770192460890132) (lf 1990885) (lf 1990885)) (lf 3293461)) (node (node (lf 8191210140627507527822) (lf 6862891436130552741904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291179273090748661770) (lf 105560633147456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016824868412175078228012) (lf 1098971775351734308) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3391829))) (node (node (node (lf 1597587) (lf 1116999919636250640) (lf 1597587) (lf 1597587)) (node (lf 133603213615283) (lf 79172354080784) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970954113218) (lf 111055640920072) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445950812216) (lf 7969840210036866383914) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 918820095354028164) (lf 981891932828155950) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 138001260109995) (lf 900818886352863276) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439179) (lf 972854491232010252) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 8707836083671761879100) (lf 2105583) (lf 2105583))) (node (node (lf 6107389979) (lf 963880284506996808) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 918833287546896436) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 118753161838612) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 352291) (lf 927820693310373904) (lf 352291) (lf 352291)) (node (lf 7315497035) (lf 927853679062138956) (lf 7315497035) (lf 7315497035)) (node (lf 16040911055) (lf 972880879511109668) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 918841536836894748) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412517) (lf 85767544471580) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133264076821) (lf 1062957271447273480) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599027) (lf 1098976173398360114) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187857) (lf 98966986162228) (lf 1187857) (lf 1187857)) (node (lf 68723570860061) (lf 1116994970222805036) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 8707773006888699510796) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 8117540277710028996676) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280076) (lf 963883583041880142) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 837769593765707830) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 990899676335603732) (lf 16577781959) (lf 16577781959)) (lf 3309875)) (node (node (lf 58827831894059) (lf 783705507516235792) (lf 58827831894059) (lf 58827831894059)) (node (lf 59928551661581) (lf 1117010363386036310) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 972892974139195428) (lf 16577880243) (lf 16577880243)) (lf 3408249))) (node (node (node (lf 11476770955) (lf 107214866432044) (lf 11476770955) (lf 11476770955)) (node (lf 134153036538034) (lf 7084387479601361141788) (lf 134153036538034) (lf 134153036538034)) (node (lf 12617969311018801217558) (lf 945832893064839180) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 114852675792889672121417788) (lf 1062952873400696888) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 945853788618670227) (lf 1116992774085738550) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139100906021021) (lf 113257214492716) (lf 139100906021021) (lf 139100906021021)) (node (lf 121510666272924) (lf 108856349065236) (lf 121510666272924) (lf 121510666272924)) (node (lf 3350935) (lf 9002984000946279481426) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 1117010366271782998) (lf 270351) (lf 270351)) (node (lf 1646665) (lf 900822187572265018) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 1099008059235991572) (lf 15906726059) (lf 15906726059)) (lf 3522881)) (node (node (lf 59926403964941) (lf 819734302656217104) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854107422429315212) (lf 97859890479112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576181) (lf 103358120001574) (lf 139104664576181) (lf 139104664576181)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 900827137522073616) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260750) (lf 9150485859658302554128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 925773) (lf 103358119854088) (lf 925773) (lf 925773)) (node (lf 16712130775) (lf 6936777505910978658346) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000834017453136398098436) (lf 819750800632234030) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 66524816023605) (lf 981870486714220572) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 6936741460621285212172) (lf 8120901705) (lf 8120901705)) (node (lf 9445872513900345000124) (lf 1062970465587003448) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159239) (lf 918839888039215168) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 9150422829054728552500) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 97860293378068) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 4362346513) (lf 702640712344371216) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455051) (lf 1116998268758130752) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554371817700) (lf 891810587452260388) (lf 138554371817700) (lf 138554371817700)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 1135014318145765392) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273753084066) (lf 9150548910053085855760) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133264076883) (lf 129749620293640) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130805) (lf 8117450191423830261802) (lf 16712130805) (lf 16712130805))) (node (node (lf 3154255887) (lf 1135002774548742190) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150619963546) (lf 1116991671687872556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 8117414146134136815628) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 7748524331441874059332) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 1135017068199903304) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 9150512901047276126260) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 882808885621522452) (lf 1941733) (lf 1941733)) (lf 3162411)) (node (node (lf 10773132750418740527108) (lf 79172353753104) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 1117004865827668044) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211053) (lf 891820483057057828) (lf 7584211053) (lf 7584211053)) (lf 3342691))) (node (node (node (lf 13355901063) (lf 963877533110681628) (lf 13355901063) (lf 13355901063)) (node (lf 64325524332597) (lf 783712104586002460) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045637) (lf 1062964968028782600) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315739) (lf 8707746006181656166450) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805715085) (lf 1135014320561684532) (lf 10805715085) (lf 10805715085)) (node (lf 35738221912093) (lf 105560632983596) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389369933) (lf 8117540246923703418892) (lf 8389369933) (lf 8389369933)) (node (lf 17249050873) (lf 9003002007648207601732) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506572230797) (lf 1117005970372755534) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821732469624815622) (lf 900819988549009462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16711983305) (lf 945866977925742612) (lf 16711983305) (lf 16711983305)) (lf 3277113)) (node (node (lf 129205167055019) (lf 7084360451406527102992) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 134153237331988) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056519836713138) (lf 1062968266563715108) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321))) (node (node (node (lf 11476885643) (lf 112161125400620) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796951) (lf 9150422815860589019164) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415315) (lf 765688905285795852) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245757) (lf 945863679390810168) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182836931262867980292) (lf 900822190994817082) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 139100905971869) (lf 138546787287084) (lf 139100905971869) (lf 139100905971869)) (node (lf 1827031) (lf 129749620129812) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 9003002018643323879512) (lf 3293449) (lf 3293449))) (node (node (lf 516111) (lf 119859854573658) (lf 516111) (lf 516111)) (node (lf 4899528713) (lf 1135009369000935482) (lf 4899528713) (lf 4899528713)) (node (lf 16846250155) (lf 108856349081636) (lf 16846250155) (lf 16846250155)) (lf 3227973)) (node (node (lf 59927477723149) (lf 7379535378184181071888) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532717255) (lf 115454224007176) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664461493) (lf 129749620293670) (lf 139104664461493) (lf 139104664461493)) (lf 138549404860483)))) (node (node (node (node (lf 1597573) (lf 927848735286345744) (lf 1597573) (lf 1597573)) (node (lf 12886327440) (lf 918813496337596432) (lf 12886327440) (lf 12886327440)) (node (lf 598033) (lf 882798990016725000) (lf 598033) (lf 598033)) (node (lf 16577781975) (lf 891806189405798442) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 918829992434565166) (lf 86321394720901) (lf 86321394720901)) (node (lf 67623924949035) (lf 981870488190664732) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885001) (lf 7969759128750899150860) (lf 16711885001) (lf 16711885001)) (node (lf 1056891) (lf 7453367414664683094076) (lf 1056891) (lf 1056891))) (node (node (lf 1769622) (lf 963875884313002048) (lf 1769622) (lf 1769622)) (node (lf 12953559201) (lf 864790092018352180) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 945853783786012692) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 10805813393) (lf 9150287701274697891856) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478226456770) (lf 963880277192114248) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 138554371768524) (lf 107756703383588) (lf 138554371768524) (lf 138554371768524)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 878297595318222876) (lf 2483134469) (lf 2483134469)) (node (lf 1482805) (lf 1134986279256981520) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 909830483788398600) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283609) (lf 8707854088174666743850) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5301985295) (lf 864790095440904244) (lf 5301985295) (lf 5301985295)) (node (lf 35738222026797) (lf 918834384642424876) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 7453367388276404027404) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 7748542345840383574084) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 112163272949836) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 963869283820683316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 972880879511109652) (lf 15906676933) (lf 15906676933)) (lf 3391789)) (node (node (lf 88255274414894044026257412) (lf 6862972500923845558288) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241755205) (lf 113257214541902) (lf 6241755205) (lf 6241755205)) (node (lf 7852679251) (lf 990899676335603748) (lf 7852679251) (lf 7852679251)) (lf 3375473))) (node (node (node (lf 9740205138888510980100) (lf 107212853608476) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538661720085) (lf 7527082315773431414812) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 1098999263142838280) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846119099) (lf 9002920932959310135346) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 918841538581725238) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810925) (lf 109956800512044) (lf 68723570810925) (lf 68723570810925)) (node (lf 51132995575837) (lf 9003001976861882023948) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162371) (lf 8707854103567829532742) (lf 3162371) (lf 3162371))) (node (node (lf 846764701413228684) (lf 119859854393428) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 127008023060679) (lf 1116992771199762486) (lf 127008023060679) (lf 127008023060679)) (node (lf 136354878750920) (lf 990907372917112852) (lf 136354878750920) (lf 136354878750920)) (lf 3506491)) (node (node (lf 1053937981793255562) (lf 810727103401459728) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306960629957) (lf 1098986069003108415) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727597867061) (lf 1099008059235991588) (lf 68727597867061) (lf 68727597867061)) (lf 3391869))) (node (node (node (lf 15944059559947) (lf 117658683621420) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424767508503) (lf 864776897878818844) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571270) (lf 882782497342259212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719085) (lf 1098986069003108408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840616371454885892) (lf 927843788759089210) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1135011022429913244) (lf 136347495825452) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1585337443753328672) (lf 3758407700) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3244301)) (node (node (lf 1319055) (lf 136350381572208) (lf 1319055) (lf 1319055)) (node (lf 48933166948361) (lf 7527172407557188288576) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930667) (lf 93462246801444) (lf 68727060930667) (lf 68727060930667)) (lf 3211591)) (node (node (lf 11068532865973856010252) (lf 9297996761853464100880) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 999912930287337614) (lf 93461307228168) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1117027414004498612) (lf 990895278289027110) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 79169333854224)))) (node (node (node (node (lf 1204363) (lf 981891930814890000) (lf 1204363) (lf 1204363)) (node (lf 92487031301390908245950482) (lf 9150512881256066826256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 1098976173398310920) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1098971775351849002) (lf 2039929) (lf 2039929))) (node (node (lf 702640716170477700) (lf 95668451049518) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648939) (lf 95665028186156) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374922) (lf 801717703244398604) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1007727) (lf 8117477222917199183932) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 1116998271643877440) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 900818889037381684) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 107756703383572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941)) (node (node (lf 12953329809) (lf 819734300642869264) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 963880278936961096) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927727) (lf 120952453529636) (lf 7449927727) (lf 7449927727)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 837759151358033948) (lf 4630814725) (lf 4630814725)) (node (lf 64325255864371) (lf 837755296490553372) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 891820483057057800) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 882803388063350834) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 107214463991860) (lf 11745222791) (lf 11745222791)) (node (lf 33539064504349) (lf 864793387331960876) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241869853) (lf 8707745985290935238668) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 7969939303522319876164) (lf 1056893) (lf 1056893))) (node (node (lf 51129237020685) (lf 112163273179212) (lf 51129237020685) (lf 51129237020685)) (node (lf 112713432342661) (lf 1116991671688364084) (lf 112713432342661) (lf 112713432342661)) (node (lf 1958119) (lf 891820483057057812) (lf 1958119) (lf 1958119)) (lf 3457327)) (node (node (lf 10847144912192639614982) (lf 7600842263873569800208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6241755149) (lf 119854284357716) (lf 6241755149) (lf 6241755149)) (node (lf 16846332147) (lf 1062958370958917668) (lf 16846332147) (lf 16846332147)) (lf 3277173))) (node (node (node (lf 5033271307) (lf 98966985670700) (lf 5033271307) (lf 5033271307)) (node (lf 134702859460787) (lf 9297969746852769595420) (lf 134702859460787) (lf 134702859460787)) (node (lf 1761367) (lf 76969572204556) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 9003074055346641010738) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187741) (lf 112155823800364) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510733389981) (lf 97859890610196) (lf 121510733389981) (lf 121510733389981)) (node (lf 3227907) (lf 9003002010946742485066) (lf 3227907) (lf 3227907))) (node (node (lf 990895282651873420) (lf 136352529055828) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7896134315035445444742) (lf 864793388674187322) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 1062968266563715092) (lf 7181262891) (lf 7181262891)) (lf 3408193)) (node (node (lf 24741897609229) (lf 9150395787665754980368) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062970472097464516) (lf 846753699786227720) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 112434528969722038816768052) (lf 882798990016725030) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3359103))) (node (node (node (lf 42333143965709) (lf 7516553251) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968418967) (lf 8043681221830785957916) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 990868890009763852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224653501) (lf 972888576092618808) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5838659603) (lf 963877535123947578) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 900815590502498350) (lf 516151) (lf 516151)) (node (lf 942187) (lf 129749620146196) (lf 942187) (lf 942187)) (lf 3457297)) (node (node (lf 1269903) (lf 1135043458626453624) (lf 1269903) (lf 1269903)) (node (lf 14564270279) (lf 918839882737614912) (lf 14564270279) (lf 14564270279)) (node (lf 62129722466349) (lf 945849385739436068) (lf 62129722466349) (lf 62129722466349)) (lf 3195211)) (node (node (lf 11142112669538808283150) (lf 864770298930003984) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 647245) (lf 107756703219720) (lf 647245) (lf 647245)) (node (lf 8121147507) (lf 1062957271447273510) (lf 8121147507) (lf 8121147507)) (lf 810737552788455440))))) (node (node (node (node (node (lf 155655) (lf 864780748316999696) (lf 155655) (lf 155655)) (node (lf 16040452267) (lf 900799095949033488) (lf 16040452267) (lf 16040452267)) (node (lf 647185) (lf 129749620129800) (lf 647185) (lf 647185)) (node (lf 7986667575) (lf 1098999263142838310) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017446539126980612) (lf 136352529055788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953558581) (lf 9150503880653881835548) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120901719) (lf 1062926485121449996) (lf 8120901719) (lf 8120901719)) (node (lf 139104127525053) (lf 1098993765584617528) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1499287) (lf 1116994973108994106) (lf 1499287) (lf 1499287)) (node (lf 1564847) (lf 819754093865517108) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 990885382684229652) (lf 1876163) (lf 1876163)) (lf 3326229)) (node (node (lf 2214830097) (lf 7084252365015470014480) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233316286277107722) (lf 1116998268757901376) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104127639757) (lf 97860293378084) (lf 139104127639757) (lf 139104127639757)) (lf 3424597))) (node (node (node (lf 7158066364012550996100) (lf 1134986279256350736) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602810945683) (lf 1116971880478834704) (lf 133602810945683) (lf 133602810945683)) (node (lf 981902380672499858) (lf 115454224302088) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872496543863466033208) (lf 8117414162626811232298) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 918820095555379332) (lf 95668451278894) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7010609527555859234970) (lf 918833285130780716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139083) (lf 1062926485121597452) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105535) (lf 9002983988851651575868) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 981894683016511560) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 9150503893848021368884) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 120952453529620) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 417827) (lf 79170474704912) (lf 417827) (lf 417827)) (node (lf 5167996941) (lf 927853680941187148) (lf 5167996941) (lf 5167996941)) (node (lf 16040911023) (lf 990895278289027108) (lf 16040911023) (lf 16040911023)) (lf 3539297))) (node (node (node (lf 2617368583) (lf 927848736091652124) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412501) (lf 85769423519772) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610181) (lf 1098986069003108360) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599019) (lf 8117414167024857743410) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140957193) (lf 1116991674574110772) (lf 1140957193) (lf 1140957193)) (node (lf 35738221977645) (lf 900825483422728236) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241820749) (lf 9002920912068589207564) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 8707836088069808390212) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663780156267462668) (lf 981897981551394894) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026932878448541828) (lf 7527136373262611120182) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16711999689) (lf 1062957271447273492) (lf 16711999689) (lf 16711999689)) (lf 3359031)) (node (node (lf 90068884478223274941366282) (lf 9150368766067990708240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625468941) (lf 1135026961187209306) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315731) (lf 990907372917112868) (lf 16846315731) (lf 16846315731)) (lf 3424633))) (node (node (node (lf 13624254603) (lf 105564055535660) (lf 13624254603) (lf 13624254603)) (node (lf 16376103093) (lf 7527109337371195686940) (lf 16376103093) (lf 16376103093)) (node (lf 12618104419557713788950) (lf 972854491231715340) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 114852675792886373586534460) (lf 1098981670956531768) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190509587) (lf 1135007172595253302) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115557138589) (lf 117653516222508) (lf 106115557138589) (lf 106115557138589)) (node (lf 138553297944732) (lf 115454224138260) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178761) (lf 9003002015344788996178) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 1117010368419266646) (lf 221207) (lf 221207)) (node (lf 4899528773) (lf 918836586081779770) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 3758407716) (lf 16040943819) (lf 16040943819)) (lf 3547567)) (node (node (lf 33538124849165) (lf 7896026197850478526480) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097415308) (lf 3758260232) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104933028069) (lf 107756703383590) (lf 139104933028069) (lf 139104933028069)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 918823943845543952) (lf 1138821) (lf 1138821)) (node (lf 1581231) (lf 9298059812248247402512) (lf 1581231) (lf 1581231)) (node (lf 630801) (lf 107756703236104) (lf 630801) (lf 630801)) (node (lf 16712130743) (lf 9002812842170206535722) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321394720907) (lf 878301994572759086) (lf 86321394720907) (lf 86321394720907)) (node (lf 1405158271937331252) (lf 85769423847452) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 136903762043081) (lf 7231889365801174908940) (lf 136903762043081) (lf 136903762043081)) (node (lf 9445872513899808129212) (lf 1098999263142838328) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429905047) (lf 927847087293972544) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288241696) (lf 7379562419573154644020) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 846774590507466772) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 270353) (lf 7895909104260166680592) (lf 270353) (lf 270353)) (node (lf 129207314784459) (lf 7600977402648716738632) (lf 129207314784459) (lf 129207314784459)) (node (lf 130307833233612) (lf 1062947375842476068) (lf 130307833233612) (lf 130307833233612)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 89620667007004) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 9298122862643030704144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369477) (lf 134148203675656) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775554777) (lf 8707746001783609655338) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5301739535) (lf 1135014320159031342) (lf 5301739535) (lf 5301739535)) (node (lf 9224227823600260169882) (lf 1135006070465789996) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 8707709956493916209164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 8117459212916736180292) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1135017070347386952) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 981883680853753908) (lf 55531042086981) (lf 55531042086981)) (node (lf 2007269) (lf 891816085010481172) (lf 2007269) (lf 2007269)) (lf 3195179)) (node (node (lf 10773348927599370608674) (lf 1116971880478507024) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 59929625469003) (lf 1135019264605585484) (lf 59929625469003) (lf 59929625469003)) (node (lf 8657969261) (lf 909834881834975268) (lf 8657969261) (lf 8657969261)) (lf 3178861))) (node (node (node (lf 108861718642823) (lf 981874339434151964) (lf 108861718642823) (lf 108861718642823)) (node (lf 31339638464533) (lf 6862999529118679597084) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 1098993765584617480) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315707) (lf 9002893911361545863218) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970662170764) (lf 837769597188259894) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723839311917) (lf 1116998268757737516) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241755165) (lf 8707836057283482812428) (lf 6241755165) (lf 6241755165)) (node (lf 17249050817) (lf 9003074065242245660740) (lf 17249050817) (lf 17249050817))) (node (node (lf 103914654638221) (lf 1135020368882270286) (lf 103914654638221) (lf 103914654638221)) (node (lf 118211393167559) (lf 918834387058524214) (lf 118211393167559) (lf 118211393167559)) (node (lf 2040037) (lf 1062960569982205972) (lf 2040037) (lf 2040037)) (lf 3359035)) (node (node (lf 129204361715851) (lf 7379508356586416799760) (lf 129204361715851) (lf 129204361715851)) (node (lf 130306960629963) (lf 1098983324385181746) (lf 130306960629963) (lf 130306960629963)) (node (lf 2007157) (lf 1098997064119549988) (lf 2007157) (lf 2007157)) (lf 3187075))) (node (node (node (lf 13624369291) (lf 112163272884268) (lf 13624369291) (lf 13624369291)) (node (lf 65424767508531) (lf 7379562406379015110684) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748119) (lf 801717702841630732) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067180253) (lf 972885277557686328) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182981046450943836164) (lf 900827140340645946) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864795044787683484) (lf 117655261069356) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1827023) (lf 134148203511828) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 9003074076237361938520) (lf 3326217) (lf 3326217))) (node (node (lf 10551816850932691550222) (lf 1117012565295038554) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 48933166964745) (lf 963872582355566650) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772246187) (lf 118753161691172) (lf 15772246187) (lf 15772246187)) (lf 3293509)) (node (node (lf 11068316684945203691532) (lf 837748701165731856) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131405532717199) (lf 129749619998728) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135043461982863588) (lf 134148203675686) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 734172510832263184)))) (node (node (node (node (lf 1138823) (lf 107212048072720) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 9150503874056812068880) (lf 1466419) (lf 1466419)) (node (lf 7583899665) (lf 1062942977795899400) (lf 7583899665) (lf 7583899665)) (node (lf 16577781943) (lf 972870983906426922) (lf 16577781943) (lf 16577781943))) (node (node (lf 112709673787525) (lf 918841538044854318) (lf 112709673787525) (lf 112709673787525)) (node (lf 94902964506261946789871642) (lf 9298140883638609985564) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 136354006221000) (lf 8117333081340843999244) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056887) (lf 8117450201319434911804) (lf 1056887) (lf 1056887))) (node (node (lf 14496825494) (lf 981890282822516800) (lf 14496825494) (lf 14496825494)) (node (lf 17248559293) (lf 9150449850652492824628) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 1062947375842476052) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 12953329821) (lf 9297861653864642740240) (lf 12953329821) (lf 12953329821)) (node (lf 8043708269824413548682) (lf 981894675970031688) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 108856349229092) (lf 1957999) (lf 1957999)) (lf 3391835))) (node (node (node (lf 4630618117) (lf 810737553593761820) (lf 4630618117) (lf 4630618117)) (node (lf 33538930286643) (lf 9298275985030361579536) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045651) (lf 990895278289027080) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114393) (lf 9003001993354556440618) (lf 16712114393) (lf 16712114393))) (node (node (lf 13892722831) (lf 918833290969448500) (lf 13892722831) (lf 13892722831)) (node (lf 35738222026781) (lf 100061195714604) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869909) (lf 7748515293456293724172) (lf 6241869909) (lf 6241869909)) (node (lf 9445859000902036996286) (lf 8117477227315245695044) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 963882483530252364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681115941660810297348) (lf 9150548929844295155764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 990895278289027092) (lf 16443547845) (lf 16443547845)) (lf 3457325)) (node (node (lf 56628540137479) (lf 7084333429808762830864) (lf 56628540137479) (lf 56628540137479)) (node (lf 7315497029) (lf 1117005965339525198) (lf 7315497029) (lf 7315497029)) (node (lf 7852679219) (lf 1062957271447273508) (lf 7852679219) (lf 7852679219)) (lf 3408241))) (node (node (node (lf 1188989884648439812) (lf 1134996726765027356) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325524299813) (lf 810733700471226396) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 1099008059235991560) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2072701) (lf 9002956961756329164850) (lf 2072701) (lf 2072701))) (node (node (lf 5570207763) (lf 927848737836482614) (lf 5570207763) (lf 5570207763)) (node (lf 68723570810909) (lf 109958679560236) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556701) (lf 9003074034455920082956) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 9003002008747719229510) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 10939662420) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023109831) (lf 963870383332311094) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255283307) (lf 1062964968028782612) (lf 8255283307) (lf 8255283307)) (lf 3522875)) (node (node (lf 1053944578863022218) (lf 7896017190651223769104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793800333) (lf 76968229961736) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528306044981) (lf 801734195516096550) (lf 66528306044981) (lf 66528306044981)) (lf 3416479))) (node (node (node (lf 24740957888523) (lf 117660831105068) (lf 24740957888523) (lf 24740957888523)) (node (lf 30239992635415) (lf 9150449837458353291292) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191327264458147414166) (lf 891789696731217932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719069) (lf 972886377069330488) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182981059645553156100) (lf 927848738104918074) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1135012671898681500) (lf 138546787516460) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 843877) (lf 103358119854100) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 1564833) (lf 136352529055856) (lf 1564833) (lf 1564833)) (node (lf 5973286921) (lf 900825486107148352) (lf 5973286921) (lf 5973286921)) (node (lf 68727060930661) (lf 846770192460890148) (lf 68727060930661) (lf 68727060930661)) (lf 3293511)) (node (node (lf 1433647) (lf 7379562399781945344016) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 97859890610184) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135041812513980596) (lf 1062952873400696870) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 107212047745040)))) (node (node (node (node (lf 1335435) (lf 89619862257680) (lf 1335435) (lf 1335435)) (node (lf 102816619602099) (lf 9298086833846011674640) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 103358120001544) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393785) (lf 7231970447087142141994) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 7526974222789667537028) (lf 107214061338670) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916399648923) (lf 819754091852234796) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765561280206010400794) (lf 9002812825677532119052) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 14093889000144529899582) (lf 7969939299124273365052) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 6107144219) (lf 1135012670153392192) (lf 6107144219) (lf 6107144219)) (node (lf 581699) (lf 9150485879449511854132) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 108856349229076) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 1335331) (lf 837748699420786704) (lf 1335331) (lf 1335331)) (node (lf 1679437) (lf 981894677446475848) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 129749620293668) (lf 7449731119) (lf 7449731119)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 878304192388087836) (lf 13221601413) (lf 13221601413)) (node (lf 33538661834789) (lf 864776894657429532) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 909834881834975240) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 972875381952938034) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 963877534721294388) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860085) (lf 918836583665713196) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605909) (lf 9002893890470824935436) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 8117513256112264724548) (lf 8658067521) (lf 8658067521))) (node (node (lf 85835946946058649289785356) (lf 1135019267223158860) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026932878649893058) (lf 1135006070466281524) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2023655) (lf 909834881834975252) (lf 2023655) (lf 2023655)) (lf 3506479)) (node (node (lf 1400875) (lf 783705505637187600) (lf 1400875) (lf 1400875)) (node (lf 7315496973) (lf 1135026961187029076) (lf 7315496973) (lf 7315496973)) (node (lf 16443662547) (lf 1098987168514752548) (lf 16443662547) (lf 16443662547)) (lf 3309941))) (node (node (node (lf 5033517067) (lf 107214463729708) (lf 5033517067) (lf 5033517067)) (node (lf 12617949362) (lf 7084369465202851627036) (lf 12617949362) (lf 12617949362)) (node (lf 48934106587207) (lf 846753699786293260) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419804) (lf 882808885621522488) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12013756563) (lf 981891933365026870) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472891) (lf 981896874993221676) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766813) (lf 3758391316) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 9003074068540780544074) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224588) (lf 138551552344148) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8486430125394151096454) (lf 8043645209526441345082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 1098997064119549972) (lf 16040960235) (lf 16040960235)) (lf 3440961)) (node (node (lf 59926403964965) (lf 9297969740255699828752) (lf 59926403964965) (lf 59926403964965)) (node (lf 990904631520952460) (lf 882782497342062600) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676543674628493180980) (lf 97860293378086) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3383707))) (node (node (node (lf 42334217707533) (lf 10939662380) (lf 42334217707533) (lf 42334217707533)) (node (lf 104465887019158) (lf 900805694897848348) (lf 104465887019158) (lf 104465887019158)) (node (lf 1777753) (lf 1062926485121433612) (lf 1777753) (lf 1777753)) (node (lf 141304224522429) (lf 990902974870536248) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838659591) (lf 981886984287633466) (lf 5838659591) (lf 5838659591)) (node (lf 516143) (lf 95665028497454) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 134148203528212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773)) (node (node (lf 1237135) (lf 702640709660016656) (lf 1237135) (lf 1237135)) (node (lf 14564270277) (lf 918839884616663104) (lf 14564270277) (lf 14564270277)) (node (lf 68726792429613) (lf 972870983906312228) (lf 68726792429613) (lf 68726792429613)) (lf 3293515)) (node (node (lf 11142328850567594852390) (lf 864770300809052176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583948877) (lf 108856349065224) (lf 7583948877) (lf 7583948877)) (node (lf 8121147495) (lf 1098986069003108390) (lf 8121147495) (lf 8121147495)) (lf 810727102260609040))))))
set_option maxRecDepth 524288 in
private def p24411 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13b423c427f860a09fa141c305050508ce0d58232845b06ac1164231835608c20ecc1a903b10d8e193836286bf0c9c1af435b864e0d6a1aec32706b90e6e194839a88570cac215447589da11d223bc4ed08ed0c661808318896713ac25944af89d612ba256c4eb095912c627584b09def0ca477b435589220d5210ec32b04393e260d48f889e3b06ac78e4f1f860a3c7a7e0c52f0be11c4e389816e9bff00ec19b47918f4a1e4267cccf91bfd3efe102806903a91efe38287be9f7b06ac3258645046502f605e80b9004d0cde18e83369e970c14307810705053af636584f49bf710347a54cfb99f610c422584471a81354e15b8fb899f733ec21f843b1a8533ee6a984531d7910a6195842899f333e467d84531bf533e621f843b19f13eee1668fb989963e821aac10906a93ede08e81429f6b10fc75f4fb38d863ebc20f87950f2e1f7c3eb879d0f1a3dac0b184669f631b0c24584cb1ede062c3d381430e1f1d9c3874fa183223e827d7c1250c863eb620f84a09f5706640884fa98c960aa26e3cdc71b62338c21c8db49f4f0c14083827e9f4b062c2658fa38d863dac31087a10f8f1f243e34f6f8316132c27a4cc787560f146634e019a923b242198ec2958b358c766843d1dcd29b618e803b01e63dbc19b44298b9610a2524cac514ee29b415a8a4886ab13b430a835508f537fe67f8e01087a37fa74dcd3b1d4610f474d442981c610a2543c4cb098e2a1a7d0c6cb09ea3cec2fc4f9f823e107c24f4b63865215bc28e4ac596c62b3c15b8ac485570c0c155418382e205ec088417982f2060c0884f9d9f36064c0bd8158843b13ac2768424834f069c10e4f9b832604425b1c2c1059a2d8a7ccc64b0555371e6e38ce7086a33aa6e3c44f087a371a7cbc6cf06313e5619584288ddb1e6c3764f938332045a7c8ceb307d63aea7c7c30103360ba418c4f8d815a080a156c30305593e2e181864b05593e262b7807103ad3e1e35c85d50cc53e162d385a30a390cce18e83328393069402d81c88e5b07943964f839f063e1465d83ab19a53e167c18f85075232f27c2c3af1f07331466183c119693e061de83b9074e3ada7bfc6bb0cc53df608484789ef30c0c2de85c1055d1c9e190855d0e4e3de21d8c3b1075a3b2a7bdc3030b7a17041544f79834a017c0e44f778a460ce2396c3c50a46156c18e81a500b600dc0e4872d06711dbe3cd876e9eeb05c40bd81168e0b1e6c3824f738a661a0c2f84f718d0a17ca7b7c7710e0f1d6438346ad8d561ab41a783f29edb03ac0a14f6b891613d27b4c6cf0d1d3d9e2cd82ff015a08027b2c7d50fae1eda188c6bd05f2064416783109ec71afc1874f61863a0edc29183349ebf016c7964f5d8a4219742c24f5b814e1b3435b47438f9e1d0a7acc1991eaf02dc0674119823214a42928ece823336dc2908db8822b04540b9811884f70bf413d4f5580620cd47a9c0530ed71ba43b54f3985f23ce27a8c031066908a60138f0304520a0a7a7c067072d3d360968129072d3d2e20c840514211ce63ef87389e931e7c385c7d70e153d1e0cd8f458212045a053c6470c8a1472051c0a3001e029a1ccc06707313d0e32484df0d1d3d0608f84a287ef13bc06083f69e7f019c1cd4f3d8a5a158c2c74f3b8ec61e8e3d287a29e7306441894f37820e066c08b4f358c86049414c4f3389d60c0c32a86b69e3b172c071822e82bf16ec28e860b0be905760ae817102bd0d3629d804906993c6e0d88f1980aa1f4638d86e98fa21ba2371cf190a6239bc2968e89076e1c84371876f0a6239bc18e8d9b007a147c78d4f198a6239bc6cd803d034214bc745852d1d12147c2848503036206cc0ef8f191e393cc602280569e5f1ec438e4f2d80560efc06380869e571b5c3b44f29834200d40f581b49e4b1db43d8c7c10f613c760f482451e4a385a396cf1d0e593c9e0c9819b05dd3c960eb8e61053a38fa78dcf1b06693c8e3b786e31e431c840d846df8dbe1ef42ef4f1f8c32043c1414f1d8f9e1da278dc37318513c660ef81eb1c2e019465243458042003c1a24f178b9219541184f158a52096c0da4f13831605bc27a87110fbe1e72381c71f0f661c0a788c62d0c661ada787c03f06853c3632484ae9e17019404e4f098c6218e435b4f07865215bc03883989e0b0c941bf834487ef16a41fb469389de16a41fd4341864a0d02348c6910d421a4a3bdc10702211dde27783f68e573c040c246e58dca1caa394c7290f361dda3b9c7cf0ef50d1e19283468daf1b5c3b9472f864a1cba3bec7cf0e591b6e36d877c8eeb04240c246db8db61dd2398c32506891c9e1c287270e611dfe3bd87cf0f5d1cbe29b83468e4f1b8c3bf47258e4e1f4439746fd8f9e1c922cac7b90df916462ca85030b213c0e086810b004d3c060828103004d3bfe324812d095d3bf6275838907ed05b60b681690c820a6c3328ef98e9e1f7c3e945f985f20c422f9c5f90a0a17ca510ca27090e288277bc129025a0e6a725c17502fa056a120c44d086a3a1a0d8c1a1036108de11b8ef71df236ac11c8e4a846f090412682370492364277dc41f126d1a9e35386a102560aaa77cc23d04a2362277bcef704833be412082571b0d3be66d0823f1c893bde6c98e3b048a399a77ac41914053bce2078a0a9dd710bc2208d54999b333466783c31dd533361e283c11999) (q (ReplayFast.packedGroup 6 0x1cae46387af167a1cac04c8195080a403a3efcf5109e91cae4638b3d0fbe2c5c52d87af20562ab41668091012e01cc3958b410d961f940c48413080a2c7c59680b7161a405c25e8b3b07123f5c3bb86a520011cae39588c7964e103459e472b94b61f7c58b818913ba1f9416884d117a22f4c36587af1192231c8158073019a032c04b8091202e046c395502ba0562cb42028b3ca01f3d5c59647e58fca2cf278ac2cd202d1f9678a87df162e1b243f284b514b6062426d8b3b080a047c596902b00e6403c80b502b9eb21eba3f2c7e5167940a62b78776a04f15141b047e58fca3c562068b268fcb296c3ef8b1703122d047ed87630eb20b4425a87af1f422cf425a8413080a2c7c59680b70fca3c541fa4fd78c923f5a1a9c35307e9400646488c7097a400459d83d3025e0fd41a98026a04b08440ea50238a06144c2fa4fe783aa07442b78fe6a043064c0ac501f8f1e1e8280ec52f0be9406e0b88318a0331e5c3cf50178bf205143868762a02b3fc419b5013821211f2808c5c50c353ff608e8ffc8253049c09480269ffb0b147fe500f859a2ab2806c12b1f15402e29b85f4a0131a8c354868ea00f184435b50058b8a1ada801c59f04013f6e1688fda80fb0b1403e500193ba12d425e868f0c922cea7ffc11d1ffb190414d4ffb8aca074a3bac4ed0ee93fe635f8ff78bf219943de875c9feb070414d47178df21c5a4eec9dd16793fae3248b33825a3f5a4eecb330832103420289dd164e2cb47f4c19501323d5a586c11f023a2cec58686491fd12cce59e8feb083210344ee8b2704262cca1a0c03f06813fce0d98ff18e461dc27f7c17f02213fb678182849fd70bdc3efc2130f5f277420c8b3c8c0b1954259459d8c0e0404234407d8c82047417d84d10d7a062c3ce879f0e9e1c2c3de829b0532050c0a286650cc61f7c02d855b0b6e035403e85830f5e1df43a184ff038e069c302859d0f513fa61c48fe7826a12c27f2c70f0fb53f8e09286430535325664a81eb1c653f0e39c874f1f860802251c12509453c561a78f148fcb0e0c1c487e516753f8608382848e931c343a44fdf871212b27eec535067d3f6e35f85f89fb304b42584f8d82fa033a59bc63f09452cce1588a5b162e3f1c3b1870d083210144ee8b2d16663e3452d8b1703120bbc3258b370236047c59d8fd7871212c259bc2b1028a01cc7ac4b33883227742098b1f056212d426d8b3b1666066408f8b369fab14940f58f291fa73cbc2c24fd187120fda0b6c6410cca05b43e9873904013f3e1c48fcd826a19542584fcb869e0fe47e4c6af08f53f1e0c48fc58d9217e27e1c69d05353ece36585f89f4b3d240a24b3783161b1c2028b2d016e3d5c03983d1028a0fd4385834f0f3e2cdc24084f49f4704740a24f8d89962cca3ddc7650f753dde08f863f1f593dae31f84a09ec71e3c2334f5f82fe045a7aac4f50cca3d463de879e9e830f9c1f0838909cd3c5678a8b369e371ea43ce471580161c5278ac481166538060b787ac8fcf0d3c23d47e58c7e3d023f1c6bd09a213d23f0c0e30b9608c20f8c73503e11f7e33185210cc908a618282288faf18047d947d589163e8a18ec31d1ea91f3e0178f1a8f93122c7d247c199f638023dcc6c31ed50ec61d983b08e4f017c39347a585fe3e323cdc2f91ec51e6618e8f768ecf0c747a8442183ca3d7a1c2c0391e2906b60d081ac86270be4189420185fe08020e3c1a5038d06f60d181bc8377068c0dd41b9834606e2101c2ff040507f617f81fc86430c841c241ff85fe07fa0d9c1a1036506be0d081ae836b06840da430f85f20c3a186c2f906190c2e17c830a866b0c7419a4339863a0ce2191c32308410d2e18f834a88470c8c21147118ece1c423b2c7670ec91d5e3b387568e971d9c3a547418ece1d020b7c7a502dd1e263d287888e1b1e9438647598f4a1e62391c7590e451be63ac86f88ddf1d64377400b8f36002a37bc79b0ded1cf63dc873c8e6f1ee439b47878f921e1a3c7c7c90f1d1ef63eb87d48f2f1f5c3cb47858fae1e123a8c7d70ea11cd63eb87348f531f7c3d446e18fbe1b823cac7df0f291e2e3ef878a8e9f1f7c3a747478fbe1d1a3d9c7b30f791d363d9874c8f031f043c046f58f821bd227fc7cf09fd1b563e786d48f071f3c3c1469f8fce1a7a3eec7e10d3d1eb63f2869e8f571f8c34f47a98fba1a7a27fc7a909fd1c5e3d684fe8e2b1eac27f416f8e2a05ba388c71702dd1b86388816e80171b8400546dd8dba002a36cc6d900151b5636a800a9f7f0f9c1cd429785f60a5a14cc2fb05310a6e17d829a870f0c841c34eeb88923baa7d4c1a91f7d3af60c88ebc9f330c0c7d44f0d89d63c327cbc3011f2d3df62768f7c96c706a45b14f4f86063e6279cc6cb1e713d361948f4c9e7f0ca47a74f3586523cfa794c5251e513c5e0d58f169e1f0bec79a439986520e621a6c31f06993bfe1928f0e89df137c77f420d860e08321fdc4ef07f507460d481d083ab06a40ea41d38352074a1a1c325068512ae27584aa867f0c9419f439d86520e721cbc329072d0e56194839487eb13bc1fa43f389de0fca1fcc4ef07f10a061828280850b0c14142442586561092157c303055d0aa618182a8854f0c0c15341d78352075a115c1ab045508be0d5822e884f0cac2134361864e0d8223ec4ed08f911ee276847a88f3) (ReplayFast.packedGroup 6 0x9ee301827aa0f345dc83c5183849e094c60451818a1e141c2aa517f809a0d728bec17b02e6055a8bdc567073945e62af852d0a3945de20a84130802286a8bac4dd085545ce02581849423102c20a8401142145c620a841308162852689cd13048a090c6a54d139a26096c72850a7a14e01428b7d005046145b625e84f4a0b7121c82d516b8ade01c427084df073545a62d0851c9e2b062c3658f14a2cf17042f75127807a449a8b2c06503ad458e35286ab0d114586325821f05c60aac0bd827ea2bf065c18c515d823e45628adc18b028545660c58144a0b71b0c82d41a78b6e069a841c0392105455e3778054a2ab12542fa51538a6645462b29144a29f093c0d9514d8a663dcc34185130b1941863619060976b2ed42038a24a2970a7417a4b9588be2e528a4c02d1e61451e172868ca28b1a0c2c65119807244628a1c3650e61177621f85dc8e031ba438050b3807a42ca8a0c06503a941c6017804320e141f629a803f20f944fe01f8730a27b010c856d0ad0ecd2f1e5e38a9aa2771c3c34f51398bb22f0a89bc0430f9d2f1e25e8bc6a00714cc3419002a26b0fac89551338aca075a898c1910d960c4c79d8ebca25f15942c6512d892a17ca876c03503611f9629590ec8f33422c3f287988f5718843e387aaa257012429d834aa13f00fc29a909ea17f140485f5129880a2ef2893c3391fe243b2892c0710ade0e72891c5c10461448600b809ca23f0a7417750e5807a4392801c5c10bed02d605a900280a7014c04286f50dd54476321906517a5446e021831c843b16fc10e511984b606ca88bc6bd0ccd2a4e54984bb1519445632a813505593fde35f863f1fed444e1718f4ea22303747ca4f8d82e23e32887c0490375305e0ee8c16a147428c122824717c5428e5f2825b17ed156602e8559214544362a0835ea217144c0eb4f218dee3c82884c29d1f11441e14e81d6a20b192425551038aca163a880c6150a3943fe2b7839aa1fb0efc063808ca1f7138c09684e8a1f304b425950f785ca08c20e4c55b03ca072287ac64b0d1543ce0848476a1e31aa435190ef8bda1a2a82ec61920b943b601e81b4a1d714ac01e81b2a02f062480b50e987a63cf27f9c52b007a3fca841d08301e9439e295803d036143967918338a1c714cc2fb50e181aa03b286fc7650f9942861e890a081df1dc438380eea1bb140c86dc5130bdd436629785eea1af1bf40dd50d58022007405050d386e63d4a85dc505217543460218056a14b0f4c85250cf83d606c2866cf2f0b05432e01781b08db71b6c19050c9801a1cc2863c5bf1f293c162978f04a18b06cc7f88334a18718dc2aa50c186d63cc27a9c0311ea60cda856c031215942fe2858592a17b1404285858ea177144c2c950b98a661a042f750b7807241c285ac5130be142ce80a81b2a1631f440d850af80b6021a856c77121571bbc02b50a98aba0c823e8c7d100ad429e3e881b0a14b158c79a50a38e321c8438e87730dee1ec419080870812160a850c4a51e690e1e02f855d070d427e1ec8346a13b0dfc19f509b8b7e17ba84cc37f212f14c419f509581c6172c11950938ac6162a848c53106fe3bfa847c03f068d42260d69089010d41f61ec834282ef06040bb81108f7f0c0c18390868e8b0c0c1838ffa81e716dc06a80f3034e41f43a240f3851603cc3df85dca11b1704116508b80b6022a844c6f50e39421e03281d0a10b14d41ea833ea1071c0c0d9508188d60df483fc54106c141f638280f2a0f70bec32087a8a0f341e420c8405140941e65058407172540162e49004a0ef19043324227844e03942df8262a0eb05d43bb46ff8dfe03ca0adc099032a056a839c02f0a520944838c05720df1f440d9506d808600c402b876b066541ae09a8655095d2d0635e8b40a0d3047432082989fff0b640e08ffea0cf13440a250658ea21f72831c52b066d41860c5811f097a3e967d284f4a063062c818505f8af6199a82ec10f08f9416e30086249d6f3e0c1d88eb7078a3b6a06ec0e101ba0612666cccd1d89416626684cf098e2a4a82bc12b05c2055282ac30302560612829c12b05594146363857b0c7e12ec332502983263d125dbc1d50b4240a250eca1d1466101c5db4a1d8832101450e504f8b5203041fc503da07a2bd259dc1011675413615a904b83823f8a824c3f7018216a47c4820ca08f0a6c82185f8a08b06447d9c1c1056a190c0928fb30536410e3a8875c8e6f019439b5041842a40fe0cb82eb1f2d40f620c89ae8e6f15940ea47338b360ad40e081f30e661cdc39c8761040205947e2500d85ca403281dc1911f65128e32184a2a073091470e4feb89b63faa81bc1c1056a07cc39987370e721d8410086990bf12ec61fe840f0816281250bcbb11466103450b4bb1881e10645d85035823e13047b650338c86296a818c11d0c8612f414d8aad0289403e807812f0455403e78e900f045940be2b681d6a05b18fc332502b955a050a78bc2311e2e172c257500f8b9212ba800c6a91e2e0a0a5e9c2191e1d2f46084847a968313d47a8866282db07040b64b3d86560ca42564a5b83823d9c52d829a9677181c13d439187222cb609984b0964f0e2458fc6a10d4a2c5e258817d0eed2c367f28144955b1c343aa4a5b8ea21cea4eec1090fcd232608f84a0918f05f425847e58df21dc23d7c1951ead))) (q (ReplayFast.packedGroup 6 0xdf47c18f7524363f5c0d591130e6628ec240848b12c928ee2cb8b51147629225a8c1910f763ee47d94a3b83221aac35282b10d1a173c5a8828b1476233a926c6af0abe084492181990d4a14f491285ab0bd202dc7ac863b07a60fd48d28110a4971e3c232524987120fd27d9d03b0eba1cd45358a4d148e07047d981f3152a01cc923cf8d1fad1eee36485b10f763f127a7c285240e3d3c9224b518d8a0c4c3af87630f8e1e8c3128ebd0c06298c8b68f6f16a1298e53084b714c53d3e04880971e053c860ee8f208e6721c44ab889d0e6623e251dc2b7056a28ea098cf9902623d3a922c17302fe033a921c55f23e149063008462a3e314b42c74e9d95ae0b3453f4e959d3a0ed41d18e949d3b3a741d08e9687030c9c1928380a39b18fc08f84c509411ace35982329f07150c8e64eb78bb62d0238bc11b23e117fe11785191e010a6613d816705310f1e2e9848b09922d021d8cf831d6e0ec41e383c31d7106f602481bc8bfb17f42ff8716a47f346c71d82431b2548f626591c893f327e44ff523b8d66009a4eec49113b927e620689f8a473038c2155237985e0dac73a4a03976228445015235843e4754155430f8c060a2c18752338832103c5bf51cb8baa176451449e78c02279a3efc4d10fbd1ace35a86b301b6472a918c5110a2e16aa905c32724150eb61d68d46a45f1704117520b8652482c916c0b707e90ace1598b1516c20af453a522b805e00b4671430f8d8a0c3a0d6c02f1e3206b25abc6010c062d5a914c0d50da9470609e91c0972f12f42658b96a44f14c490051af8a860d6a114d19104512dee8d78405081a2dea912c52d2401488e291831c85670acc52c82b716150ace16482b314d5482e287920a80c3018c0308184a44300fc04e429f81be0a7c115521f8ad2075290ec219167501b6036818497a312445e8521b9e0204427b1c7a1083a3d8a90bc4870202485a90cc21f23aa444a78dcf1b22d9485e25e811f1e254856195906b12e547ae8f584f4a35313448d49066a42715a40e952118be63bba81ac2c92069472614691c89543143428985aa947b28f451c82b7154128f616482b31479414e0959052a41f17c411b413182620752906c75505313f9626b8fe49f0f1ae40c58f86a41714542d550538d560b84829920502a93db608e82bd1ed948262af858ca40f06ac14052058ad245027c3c2d709a217547c384f4a40741ec32082c50fa6198a815d069058a047481552018a7a15528ffc55f0b1d45a62d291689aaf355c2178d46a3fb005401080a4a3f70b5c51f4f938212124c7c951f983560cac2e5851c910f2214443851c8c570a2c046422184420a02313c62b0d2e189a8fbc5d30cc5261e0c58986a3eb136c25851f38bb603ac22b4ae3898e13245714f878f421e7c3e387bd0c4a1a6c7c351f1883a12ca65cc3c7197147be03481d4a3db3e5425951eb8f3e020c38591d2a3d318fc08f8fe58cc63f940a151e78bb61caa389c7510e251f7e3ef9076a3cb13843474fd989be3f628f1c29d03a5478600e80190185477e3ef91169e933d248e951dd8202119a88ec2fd2239269620c8405134946a67a484f4a147428c8d451db85b608cc13151d98d7a132427a51d7843e444a8eac17b05051b6602a86e90db1474e0c58fa385823e8a689c4b1095604bc7ca47c58f7a1f12672cd1319c941be8378050a3a300f419c51cf95da133456e51cd869e16aa8e5c0df030947261648f3a821f043c14251c78f8e18828e2d0d70e31470e01e91c2a21f14ec8874403882e100c4d2512181be44823cdc18905a21e6a8e1cf23231d3c8601a8f21215d470601a8f2100012c3608f8b0d2059428e8518bf1048630728dfc29d04c505260758147828e05840a4513ba276419a877c6ab0d4a43ba8dec11d237703ac7d8512784b6114c89351b99656101c4ed51b7853a0bca6dfcbc1170a0a2c5a94d8d94ea41845c54ce59b7e33941238d8ca337466c6db83b918fd46d65d5857b175d46ce26d8688a36346c41bb837117f946c660183731b6546be5bf83fd170546b609a82ae811302246e18db7075237428d5c76b00b146a68518c089437286c1fe8a148c53101c5c1430f861e437c31451a79e762e1289cc5d522714696026847106c1448614f8230959f1b9c02a4abb801a4482558cab115760a1c567472587561d9a0ddc7250375468e604836b1b7d3d4e0228f52a34300b45fe4ab185120a34558519f82a6028a79dcebd1e763e3a78dc6431e35370600e809c811b180c3144089811236d41d78dae81130eac1e08dc0800302340008088a33b101c572439987a20e628cdc3b7077e31d28ccc0650141465e7678edf075a335a8cac0db045d44460fb81ba81eb03d4004808aa14f00bc853421d843a44422acc3a50ab103ce12980f29f7f159c7df42298a3208a287ec02b21f942de12790b6a0bf1aec82f50678316419a3ebc4870fad462e223918aa2f314f48bc516d831645b2893c52b224d457625e915ca19f00d4867514f8072453a8a2c5332289464e0cd81109eef13047bb4f9f89823e7a8c7c52b231d46460868284a0d30b148344fdb83123f6a7ebc4db1fad2cce26e8b32870b06841c24f8f8d960c32277c6cf1f1d13ae27584eea31f00f419a518d8ab6071a8c5c52706ea0cda8c4c4a50735461e1c680bb07e9461629e853f0d6d) (q (ReplayFast.packedGroup 6 0x16f62de85bb0d6d4a1e32582aea50b063416785f8a507063415a85f8a50314b42aa527f8e161d74185460b8c16182428e527d8aca459293dc6d102c949e61a787e702fe0fe293bc60f1fc149d68248214a4e71b343445271869e413a3ccc3c50f3149be01f926d8a621cc2935c563073949a62a286b6a4cf46142aa523787c60f7c73dc5350e610d7691b8e7a8097012c1ae5265831a17e2381c03903661c0c07652638a2214242aa42278a32146c1138026a1b714cc86d858ca4c30ca419285150a0e16341ee525f8b7e109286fc50d0aa921ae86f830c90d321a44358026a4bb1404285858c8bff06ac08181070bfd411e1ad836100961dda586c18705b201ec5864fc58ad60e520b4c5610b190596173915e81ef0ad40e086c90b3603dc100816502d2411a07bc73b0e721d443ad829b02c23f12078c0f7000603c292dc3cb1e79496629e90c28faf12dc3eb4f458ae63d12156c64b0559462e018918aa19f149486742218c2608827ecc6491fb1043e30c810e998b097c3418262994f33141db83bf074a32d2651cca7076e0efc6514ca79ce60ee4653525783d635d292ac6c309e932be1d28e6a81af00d406b4c8f98da32ba63acc7503d607946bc4c75991e077c63a4adb95b61014570524f92c625b420f895898db31b49274abf8ace0e52521cac9157e290a662ccc5074e0ee475c4cc5997a0e846624c6d83da078c0f48c6ca49f493c63981df1919493e0f5924ea49b104c2058401174d491629e85aa99271f0467d8449085e3562254cf8907bd01be03784a9026d2b2e5658c93248a078463c843b1901324e0f381db192610ec64d50c58a5600f48624cb7887e32da565cacb03b6079c647522ba49a48ac677524d8876114c6734c95992a4932929d2511aea07946384ad3880a2b4a928cd9f194e077470d524f83ca07b46bb5089a49e422264acc951afe079463d524f83ca07ac5fa524d9c66333c0ee8dcc96872d0c5c850a980be42a2565cd7903c231d2522cacb148a0adc5604bd983b62f62922cd851af210ec6be523b833a0ba47cb523983c22fd25d2cbab080a2e92918cf011f5540563f2852b007a4052841c043008a35b2743cd1d1a5610ec6914c41887a420a38ac71508a610f474347159cea10fc73640498092068c02f871497db37b40ef8dd897d731045f58bed08762fc2620cc4108a610f46274c41988e10fc620522b887a372a911c3b7244548966d88ce3087e36e2853c043214d486e809849696a30adc5a8520b8816104c49d52058b423cd491651ab804606ac7cc813697270ff45c9508997b2077c5eb4c1797c2305c603505380862ff264ac1df19293c660218f1880b3016408a4f198a4a2ff60178f19036524563b3803123551d4e0ed8ea48d6706ac91d40598d66084402c85e921de066404880972416044413181ab1e011cce2e5923881af016c0ee908880b343bc109819904222454359839f018a01cc0488097240a482c11a86ab0222060c5b0810302123c04156836506fa0dfc0d5851b2462414c7ca83e90e66016406b8753007a29b601c8bea81af371c6008bfd17c6035c2918a6c8ea747ac38c87210dae1dbc8c78c3d2256303a02cc7532456016437386e90dae1c6c8f58dad225635aa8f5c52503651cce3998dc723d6486c6228bef089e314a90dc02f00b147ae37386ef0dae1dc48c78eb1225637f2829c25f0d0a098a7a2c52302312ea660881df17f12dd670981df1b291d4e29180310ece488c3b8804500861c8c0d98d6c8d671d4c10882ed122a06548298f9b02fe041c35947538426245435586a50d5e1d4c2f4863b0d161a242a982b1096a2ea451dca3b081a104c5ba4ba988fe3e823a9c75321dd298e2488f448ea708443a981991542084c48a86ab0d4a04440bd81030212041c8f5868f05623e5408a84af08fe2dec7d08a630996133c543c4bd1751298e0c88a63061e2a1c54851eb82220424081817b15421aac7ca84e50966159c1cc50ef833249140884f4997420a2c5a647538422245435586a50ea61a242f685e51eb2482c7f491688ea7084448a8199016e084c7ac80730ea52dfe23f811496b71c2c3ae903a96a3047480b4753896a1d4c0888115020e11fc35982b11f422d445ad8a7117022df45648b7f0d823d247b74b51a1de062c2068b51171943be2068a7496c3044408a8109092d1d4e2d082e30ea643bc90f802116c11d4e35586a505c64454272868e855b0b8c15646b38d561a94345825f0bca1aca39ec7530e7a02d25a8c6c316a132be6578e2903ba36a255fc2b7059a2afa8adc2c116b5444e06e84269fd3004c00f80a49f67355421d8d449f27047c25e915a8e671ccc4894f838a56446a189c6c906253d5e29591c2968710145c74965823e04745a141ff838207fa48ac9650422084c2af920b248616240cc853d0b5602dc7f48b611eae0f4c048809707ea24542a98f9306c224760828110922b157c29e85ab244a0df47c18f7524363f5c48e8841122623ac48a891709961f5a5b0c2e302622d840d591689e9f09ac14b4b6185c608940984b5196fe2b3453a8b5123d62d825a8cb7f099e29d251dcb7f08162dda4b2c96505da28ec2708f9c94772594176855f0b1e17b413349658422084c2af85730d5e482c92181991e9e49342a9853d0b5602dc7ac807307a60f6c048809707ea) (ReplayFast.packedGroup 6 0xc9c195860111414ce616e931ea66f104c4bd53358baa4cb2968c6a122bd47f61cf85070a2a0c94194859323f93ede1628fb691af0c9c19588d720ba2512474c6051215228630188e8911f0c9c195888f20ba22820b8c2a7055205c43508318924b10cc75f442d885a3502349c327065210149168920890b02a43494381924a12142408380a1e70b7c27f496786524b42492c47f21e62544245848912ce154c4924381924611fc1c053338832103c49e53318b36252a997c60f0c754cb66d08e1d03ba32a2995c8fd0c0a2582994c63f0d7e198a815c187205543ce193832b21e5410e8219068a64f01ec80b532583d63692991c1eb19494c86204889e81e700cc079531f82560a9a872c52b21c94c7600a839f0042028298dd2dd1cdd4c6671f82451d1506ee01a81baa3531af48d45317883224aa98acf3704291c962918724a627126c1c341bd8a7606f2772cd5f087a3b92474c8e920ba25a2988c0210a2a0754806526ba60e008419284e1013249aa983c4db26094a9e19383292459324e194832b254d246e23f8c929013202448d50198b26329a488c2c302d920264048327065210144884809883220227bbc4d103161af42408f77203213d28fed1fd194d24469168910a6074c0c983885888130844204530f85d613fa493c58f194d23be194832b11de181449350778af641da986d03f01394c2e36186c712ed10261078408a613101c20c894aa60f12f44b94bd997ba2f645eb530586520cac882530389a212ec428530189a213244254fe581d6176c7f252ff864e0cac23bc109092211da204c80912364bec2048910a5fb0b1483b52fb8b520c9c19480c107f52cf60968b3ca5f3212c1d8d2f9064a0ca41ef85070a2a0c9419483b112694be697a809912b2103449a4693864e0ca405680af0d254bde46d905d12a11a4e4a18693113d4bd640b841912b1448e89187e101be3c321a0c34102ad4bce0cb82e702b146fe8df8266a5e30ae41e352ef9b7239d41278d488f0319ec33786b688371e0420d43b18b1e0ec2976c11d099e0b040418fa4a55b132c7d24a8d857241da263c4b9099e131c546497d92fa4ab2975c55f0ac21ada791c52b1e4546768ce89aca16b140c85a4dc59b66371421e8ce880d716fc215406980d201ac2b852e98bc2179c28e4f23807a3c8a973c40f13b53c8e7918336a1eb1b3c87a44439a92110c6a24d5da5ce35742238d64a5cf11242298eeea5cb0ee401b833488f3183423c52e380ba021a970d16704bd4b7e01d8334a5bb0edc74450b38a5642ca96dc1090c1a124c23c52d989c20f9a96bc65f1ecb3d942d852ada55a36e295fc4a50e6547960cd877a9f8b01c42b781d4894f129c7e24fc7894a10aa755ceab08a63a5a3a1c4950229199e16b85d50ccd16de15b8fc689ff1b4495f41b78d9e0bac8f241a78e5e09920d1c743034616dc06a84ff0daa06dc0d35007843238ea276c4ed200d4b5680282328f0b020c80b445b89ea116c3c2879ea5471afc08f84c5202d485e361921685330afc14c406d83a201a40364e878a4a4a8a38ac7151d0d4b4e399905ca5a30e7c19291df194d4b3e1de83bb19794b362a4854f0a394b2e28b85090b2531fe63f81db193149ae1ef926b07cd4abe0d592b504c13b061db8ec0a55b25f472782431a914a8e01a81eb254515f62be85811785477e28a85070b15471628585030aa93b8e0d4820c98eb31d47178db703ba32f2045c0330276022a0dcc6fd03713b061dc83b519a5355e6ab8d5d1d8e10f47714d579aae11242198ec0a38717a495645858ab616125d7ca8309a22eba0d2c1a500b61b527d7c63724353c860638f20919314b42c647478d7a477a311c6231a3210ec68a462388a610f472b44f98a6a424a0e3c52b06ea470a0ddc05b0c4613e427b81bb038d188e0d886230e3213ec3be81c68c4747140d842998512086430186410d72175414c87c30c450a663a3874f05311e5e268818b16811e3625f8fae8d2f130446446958d2e1a5420f846709421e5c3c645a7860e169c35b4fa583163e92099c133255d4436398800d22194b260c98156a58f141486f52c58a66162a7bfc34f08e91f163e28f7ea58304d4302842925814b0e09a92c18caa0aaa95fc19b06314af63ed87650bf14aee01f83510e614ae6306848f0fcd4ade1738214a56b142428d85ee8f8b1f1431052b38b4a0d5c1fc5101865214cc880433f86f60cfa93cc6a50d4649e2958c34f13ba1abc1f952af825e009a956c6cd0c750e3e1c784db0b0e0f7223ac47708ea05fc35783f8a5570d442d283f888fb0fcc1fa86af02fe11f2954c17d09654a9e32484b2a54b0fcc1fa86ab118d4a8e2ac8f288c0b04d430252a185d20c6294fc64d0ca214727eec37f1fb902de05b83f886b715041ad529da402155494dc54107f144062b1851c8c231844880529980ce028294bc23521894a5600c8f94a527031c5c7529187b2028a5d8c52b21592e3e01580549407280c5d88407171d4a3e2f085e722d14a36182860f0d6d43fe03890fea3cf0bb4348509d8026007c050497d92fa096c1228d10a05f185423d4d8b854640ba4becce3048e362a4aec3d5213923364ae895f12fa1764466495d8b8e25742ea88bc8b8f174c8f345c38b8e170c35b528b8c221adc2e3847c9df33be414d52899df2198a3c0c7810ed9)))) (q (q (ReplayFast.packedGroup 6 0x252c953933310410126024839f0a0e14541928329124d01261cf8021002a02940128049263a0c9c194922d004214540ec9025201907661ff88f6809301241cf88250a32141c19283290bde477c0ec85d30af23b7c1d08ece83b30e7c0108015064e0ca44b383ff129e48b405041a3870244c4145921911bd058e1d08eda828b009441282b1237605120b0c6a90d19051643282e310bd03ce08f84c3059a1e12069c409262101264ac832706520ffc4a18411245a205a012c02501a6212c0a2839f104a03cc35c85190a0e13ac2f78381099a0124466816102c6202417392f909c64b444a64163951a3d4475e4049873e0c94024816123be3b3a024c39f074201240b0c58110e5012619491df1dbd00960a280f30a32141c27585ef0526209401280210a2a0c6c192832706520cac2e984d302c208cc0b1840903b2012441280f3028a058c404839f09d6138c274894d0d4205940a2839f09d613a407988250ba6146428385ef034507168cb8cc71d760ecc65f40499dba3b9c7668ed71cb638dc70385b901b20cbc198853b0aba01220d1c39f0a0e1454192832920320c9419581531d360afc161885e82c3068c0e28b3d02c107160a2839f09d613a40838f9a8347051407984d3104a174c1cf85190a0e13ac2f78515064a0ca40d18edd1d9a0eac2c98ef0834705141cf84eb09c505160a2816181a62094079884b0ba64c0435c8641034620c416183c70cc6058477c41a381a62094079884b02c6102441a81c1106105160a280d325f2209407985190a0e13ac2f783250656174c2648ac4828b0ca419584eb028a138c87c86a1104a03cc49a8163101200940d1810702ca40020d1c329065613ac0a284e321f21a8441280f3126a058c40488d50532059445c4145896a13740a281a309aa250c20092ff1245068e25a84dd028a209407983270656068c2fd90128347068c2e986b90c820bec1c087aa8347058c204832706520cac23e93412662226a0b1c64103224bc20a2c0f3104a07140a285d30c82146428384eb0bde0c9419581a310ee23741618299078e22fc0c8880905ce3a6a0a2c82501e61ae432082fb0702220c4aa895111b61354092894302c61d8c3d6859f113e102415c8144838b209407986b90c820bec1c08327065641740e2888312aa254409284d51286058c3d6859f113e102415c8fa082c71e8c3c8875909ea2cdc0b183eb08d1135695392f4838b03cc41285d3064e0cac82e82690d7219040d18961024a21dc16183c70cc606443e984090e9e3fd444741a381e620943eb81a3058621ea0d1c7d70c02174c35c8641078e198c0c781910fa62074204907b254e22942cf894681e713ac069885901e62cf426e894103460ff44a741a389d6034c42c8329065643e4355832707e503ce2758973104a257c3eb80f312d105161458f8e81e74cdc97f892e81a7209427580d303160e04361895f099613d43ce87a70eca03cc31e83290656190c4b98183096503ce0c586c311420bec3d480f3115e102415b85f881e7166c4bd40d382724c04162864109d60e0406988cd0f2d034e11a818b01a6211c4a18883104a1ae426a81a3113e10240798599108e2562079c2c50d72190408e82fb0d3e480c38787650eae17440a28fb70f3603cc83441a3858a190408e82fb064a0ca42cf869f0fba1c3c3de8145267e4bf2069c84711060b1441286b90c82047417d831b25f64a9c44f881712b2061c056859b10aa1a7c901870f0e821d5c2e881451f6e3d9c101906900b600cc06981c503461bfa42ac3811e25211e28c850709d617bc26a8825064a0b142e9832b1d3604e4149884706120bca423c1390a0e008428a8325002a0ca4404858d042602741f047f7808a1b623edc47d129d135627584d50c821fdc4a044d589d61f6c42384d909aa257a423c94109ae24d23edc4eb104a1fdc4a089350d720b142e986630fa61f6c3a787651fb6102444b8fff10dd1fde09c91fd09d713ac3fb8855260a12d41c0821310120adc7d044eb90aa324c19584eb260e21140be832706520ff41fa88468fef1fdc195885509d61fc4983840f10891fde42a9307260a12d4412838111521fdc361818b1ede1e7c3858f6d117213bc9a147f7a6160e0420792ed0fed22a642a9307126a103c40b4883904a0c9c19592f6897312dc25c893490ab2094193832906564c2c49988d712b225b43eb84b712c64174471885511061024454859f08fa252a441c38105163cec15a888290ab0c9c19587d712c6417447186030c8612dc17d838106523c6c3d488550f3a1ee40c7847d24d6208246bc93311ae10144a392a7268924f620f91dc91af20941c08419127a4a9c4bb85990b36250c44d87d7096e102446b828b226125de9858419127a10144bb52f78c02180c97b4977a54e0bec412838112861f5c46b86031e3649ac423493d904a0c9c194832b102e1f5c40c840508fa2052499c977126624f420c881092672094193832906560ff4499840d12b225b43eb847d12c54d1620c881ca687354c4044977a54e24cc1fe8976a68316642cf88a892ef101449e493392961034499494d86520cac25990fb095520964bb8419104a1014953894ca67f15cc99f531787d64c5a99fc07307c14c5e19283271a9610ec69e480da62e203299ec4010826252a99dc2df1f2d45b6361916c9143) (q (ReplayFast.packedGroup 6 0x164a00ac5530029022e8448c1680eb1aac34640538c1e0a12024c4151019009635e84f480430b748af4015904a1b0c03a8021002a014c953926b260e0e0407e802512aa212c02484bd23921e8445e87c70c56458446d402580a6008403a80fd0322460400a92ff104a1b0c953926b260e00941c0809f1d7a1e843cf87c70e1618ac04583ff109a237481a8107117e03fe10f827e8117014c00a930700424a9c935809f00ea03f40c888250c02022c3ea40fd83324cec404408b904a014c00a930700424a9c935809f0d8601d41c085d901fa1e8404587c7118613bc404862b22c2237a07ec3811d7a3dbc40484ef1071022e20f88250c0200841c087a10f1e119c07c8faa80eb00848c0801500a64a9c9359307004a20941c088fb107e240403a88f70d863dbc97f87a10f3a23f43c787950c02118c1f58f9e8043014c00a93072302009441283250656008427083b101fa240440280750d8612dc0c792ff1d7e1ee447e87a10c02102404540fd80a6005401084e1014a014a010c053002a4c1c010809f12aa12f4425409f896e132c428402180a600549838825004201241c086c30f723dbc0c787f0809320941c0895522da212a010c053002a4c1c4128381009201d404f80210526255440b884b090a485c46d80d3101247248b088bc8043027c22e804900ea014c00a9307104a1464287841f0042176446184ef1012458430d81a281a7066c99d409fa302009497f83ff12a220948c086c3009201d43d387650f421f1c029838125fe2064426811f013e034c07588bf09de20240c191d703b22372069c18f0f3e1c2c0a0807b10ed027e0c78053104a176445f84ef1012258c8b083130516237203ac053002a4c1c8c0802511f6240420f92ff11f901263ce87950f42014c00a93072302009403a883f1202047c97f849f009223f203ad18100ea4bfc40c841912c5022e3e3808b104901d61c087a10f1e209430084670202014c00a9307004a0c9c194807512aa11f446f809f0bb2230c8eb817d07ea4c2204fc8250d861e843e3808b8702188203ac7a107021e3c412860108ce059c3ce8795093e012641283810f1e180423380f908c60c9c19483eb022205d41fa9309102900861c087a1104a180436191c6802b46041b2805300920094412838100420c6c192801506520cac47989350fd60cbc30284b925fe24dc25f860101a620440c787b90f421e3c3c384c308ce2114272809f02ce03f407f8ebf199200dc03d80750dba1b540a286f50ed23a8419a808b0a4e115a069d18100924bfc25f8937065e12e401288f300a60e0418e84c30f423af406944c380920094479812b00a60b944128601065e12e4361893507021464283832b0f1e1e1c3e3893d11aa475c2fa88b90bb23a8c312824b08ad0c768c08049018a209497f89370c0212fc19784b90d860cac194802511e618141b28381064a0c9c42284e522da3b4475f8c4b0f42011418e87c70a4e188225fc049126a3bec197449b80f6332223ec32906562074302880487ff0ca4195932a86631b0c310432f80920094194832b11e6181449c42f988ce059c7b5429385f20bfc990405380a613544a1840512b1014e197829300a6009441283290656139c24c8605107e0ffc47b840111de4bfc47e86010f910cbe02988250ba60cac194802512161814273829380a60cc4195832f052610ec204c4531aa90a4e02985190a0e17bc197832b05263b9a197c02506520cac981930111d10a4e19885190a0e17bc192832b086a2b12029c04900a610241978b3d06620a4c28c85070bde0c9c194832b09923b5c77383eb093648b423e924f08324984408449b89a6107c4a3432f897e014e0128825065e138c02985d3119a242c09582e10326055404c851480a70cbc27183310526146428385ef0092126c261803b065604e4627832706563b4c1b383eb064a01140298ccb07b63ba47b087690dae44ac67c405380ba031c02944c38a32141c2f7832b1ab2126e19783310526146428385ef087a126c26144d3864e251497f892106ce0dcc624449b864e0fac6a5432f80920094194832b065d0cc6024802506520cac198849b065e0a4c28c85070bde209419283270656134c2e9897309d63ab41f5894f254e1456416841912f513ae2e9832706520cac21f841f12d211f498b894e89a7146428385ef064a0cac7618329064e3e44261c4d3083e130c4a2933d25fe2482261c32706520cac953847d09862062269c32706520cac4a392a708fa2074261c419249d126e19882930a32141c2f78049064a0cac59e84bf1d9a3b0c24d9261127112fe02488250ba61026930894086630a4c28c85070bde2094192832706520cac1988409097e130c2e98859242a130475f8eaf083e0fac3ed896889870c941958ecd1d86126c42884d7242912fe28c85070bde00944128325121624042e984bf1d99102628c85070bde00944128325064e0ca41958605254a242c47b85d31f210cc628c85070bde0094192832706520cac1988f9109ce181447b83ffa54e201420c89048663009441283290656174c485860509cd0a4e28c85070bde0c94194832b05263ad475d843f1a7d0cbe26e860511e50a4e28c85070bde0ca4149832b1db210f46a8429386520cac21d84531a990766301828b0c49029609582e520410126024839f07fa) (ReplayFast.packedGroup 6 0x141c28485170352143c2c68e288a1f09e418584d3090b15ec48140f781ee214a153c8eb1ffe1d3c3e98485123109e60d581a9054e04ac149830b04f20aa6268866484f306ac0d482a702561454039827906160aa431e82930a0e143c0c88ff88ccb12ec42742798be206ac0d482a7025621041858293122e13143f588d1055218f428384d30a2a09e43ed85070616134c2f881a90cca38a42bd89188ccb17c40b885070616134c17f81ab03f6246435d857b0cca392440487d284f306ac0d482a702563fa403985f110820c2c1498917098a1fac468811b055218f4283817105fe0f6c7238e271bea09e40fd86bd2275145628384d30a12145c0d4858d191d141e18584d30be206ac0d482cf05b2141c98f88408617134c2f881ab0352247c18582b5059a242498f88568617134c0b885f1123e06ac0d488050382242415387eb0256046c47388570312203446582870a2a1d8c185480d835606a40b884d3100a070448482a704c24abc31b8f74900b06ac0d48ddb1c1a38441358fa711cd1fe646787f9120d14560b882ff035606a41438e3b1bca384413b81f902dd135610c88d289a706ac269825f10b9134e2f888671112145426a882f1fb61d743de81ab046e20142e78f4b09a6218443c88110526218a26ac80d10c617c4444851510ce06ac26a885d100a20447a5886090230a1c803480d835606a498f451590ce06ac0d4851505a20a9c095882e901309e43d448058a3606ac2848235241d1fe60d58f4a8a2b145443347f18b9e06ac123826511691e4635d87908fd706ac0d482a9054e1aa48ea47db9bb635a40ef8df68be3084c2f847c190ba221414c88628be306ac2f8826109fe4ad22f8c5f10f8223122f8c51b0356142411b84ff0be11f0620c87fc8f5b06ac140827f0d461e6e0b983188f233d948164785823a3f92387c83d00f6200a37fc19b1f2d1b7636e86ff10c60b4c41e46ff85760af441746dd90ba22cc16088368d2706ac7d3459f81fa21c2204cced0476363a0b8c1710422167c2048407103d102620489488cc30a5413b82791c0118ae26588708c1f122c8ec45d1a50e0bba2dcc6bf2509167e0b884090b331064202881289d724643658979120621fc28485170b1a06a41798853191e1344275453b8a32213c25b88488a3312f426589528a2b0ae4431450f8a1e214c4bc92a312d5143e364850f10ae25c408f90168a1f15ec41792a310f10ade287882f056e218a287c2b5059a20f2283c867123e0b0c475447d90fe246415a890288af0ae49324409818216a47714171914e141c22b88a702e2102410a445788ae05c44498b5b0a1e20cc039845708fa216a287c0990a1d11f68ae88a30526224423e91d28a1f05c410a4507881a225222bc85b02e2224c15a82cf058e22444568457111513ae0398b5089ab06ac12f44d3898a4ca2261c51b0a12455225cc5090a2e06a46c98e1109de077c2c68e6482e306ac0b88fa7111905c626984b902e22244261888b09de141c456883310b6190408e82130ff2135438687d9114e1aec2bd866089ab01ec83344c3898613fc0b88891043212e40d5801f0a2e06a4009885b0426229c26a8d911ae645146c7857b03ca22b49868c6e89ab216c25c81ab0a12007c28b81a900261354127850f09d616348a2903f1c1e02740ee8c9e8a1f216c0d581a903be3402275c1ab1a2d13560d5851703523914705914503be390a261c4d3097205c4448851b035606a445584c3111608641448e451c76382c6c38f7309aa390a261c507106605c444884ef115a190445588a70d82134c25c85090a2e216c2c6857b0cc21f4c3a79069098635c41358d9e8987134c45588a70d8212e40b8889109de22b4320885b0af619843e9874f0a12145c2c68507098613aa283c1ab05ce097a261c85b02e2224400f8013106641a47fe826b03ba130c64344eb89de4ad474844d583be216a269c2b102e222440d584d31116098427788ad058a20cc93d92b489a705c444882bd057e20cc81f88ac8973134c44584b9115a17544558171112206ac28485171e96223410c885b114e16342bd8e4304a2363a25cc4b9207e20ca269c4b91066173c0d582e704c112fe0d58d0d048a337a25cc4bf115612e4456813902e222440d5801f0352004c277888b1f4e223442d82890432361c70581dd193a130e109809c897f12e445685cf035612fc44584c304b6091c1298d868987173c25c88ad097e222c0b88891035649dc446821919ba094468644bf83560ba413044b98b9e06ac44e85db04c6222a242c6bb20ed05c60d581a9090a0b6c0b84485835606a40b882df115a222c0d581a9267220cc28d8509113a17dc07585db0356346467f8fa7111a09ac6954293826a0a4a23ec4cb1139115e0d581a905c63e62204c4051eb22262200c5a304190ffe35486a305b6406c155408d8d8602321d8c01524610e061758f68865f14ac1b9905286570aac15383298ada4502193c62f0c6a1ada192c44f087a3a0a18ec41913a90c6e20c840d13450c4e67d87c112363b92149c1ab0352195415741d9896612b432484e88347366c74481df1c2d05160e082191c1505065d48c2c8093181c49e40158092050441092a702820054200894a8093031400a836500910506209801481fb132c7b64015802a03f4349892a81fb0054406409f8d02))) (q (q (ReplayFast.packedGroup 6 0x146c28485170a22036414a869301ee033c433887f10c2166c364903b0eb61d3c0ca815b025a21e43218bd30f52217430180b4832b07e4067c0d9010607d404c808301ee392c06c8195019d07d60ce80f7035205c40d681c11c4e35dc0d58e0d1bb61a4c06c80c50a12145c2c78e290a4a304c021920b077613545fe40f781060a540d6819d01ee05c428d80230a1206a400984e109be0d1c21581f503f607047118e1f087a34120fdc0f7010613840fcc87f081a21b20fac17112a6244c82288708387049481941ad82e207dc0d68295042906b604180f703f206ac0d480f71f3206b20cec083035606a407b8f9901b207ec0e18099033a0ad40d6419d852a036404181c3013206720e1c1f50352020c07b80d903563e6414a87af038611f214ac21301b107d604180f703ea03620fdc0d9010607ec436809901b2020c07b81fb03ea21b20fdc40d10fd07e604c81f589c23e340ad40b5816a221a0e1c40d080a24c20d6c903081a23c20cec919081a243206cc08301ee40fc09f40b581ee06ac2f482608107020c05a81ab035203dc7cc86dd056e13bc43340b5810620bc0c581ab035203dc7cc8863023a02d40b882ff01b235a46c481fb03f221fc363866110c21eb40fa40d9810620bc0c581ab035203dc7cc8863023a02d40b8801f038603646f08295035a067443f859b0c5637d414d873f040602a418591ab10f205dc28d802310e210ac6f9841f0eea21d2185c0f70a12145c00984db1fd221b42c78347190a37dc1e28df085371d6438687a30d8e062c0d581a901ee3e64431811d081a37d40a184f510da136c438887908661a5a0d6c82f10ce05c481d875b0e721d8c38680c5031606ac0d480f71f32218c43f859b040602cc2098c0d0b3e06b206cc1ab035203dc7cc886302e20bfc0fd81f90536218410988670d9640ec330876301b205ba14dc17103f2084c0fac1ab02e20bfc433903b0ec605bc07c827e8387020c15340d984e238ea041c0b5035606a407b8f9902e2070406c808303ba0a6c0d581a901ee3e6441e85090a2e070c7f4858f191d070e0d581a901ee3e640e1830b035606a407b8f99120640ec3b184050e1a23d48ae924711fd070e0d581a901ee3e64481851b019a032c10988eb20761d8c20284130e1a23d4476915d11fe192426d8389162e2c7c34683f509561ad41a7821c810703640d581a901ee3e640b881c1107a070c00f8013010601cc04e8fe903ea40ec185c21311d507d60d581a901ee3e643b1875d0e1a1cd48ae81f511fe15cc32484db0d1e2c9c481840511e9020e0d58d891ad206a407b8f99107a1fa40cf8c730e1e01ec040808311e2240c10988eb20761d8c20284130e1a23d47c68bfb1fae010c5c788ff0dce48a47c940d9835606a407b8f9902e2070441e82cd0dba13bc47540b581b202d410982a78fe6069e20c887e81b3036405a81ab035203dc7cc8171034e0314433882f10fe0adc2cd85b71c1a35dc3ad8739040202cc7088413182608e40d641a7835606a407b8f9902e2219c41787f3056e0474056903b1f861d6a09fc17103ee085206cc0b5035606a407b8f9910c502d60d581a901ee3e640b8851b0046067c09f87e9054e23ac15b81a72076376c7068d77018a1d6c39c80b511ea240c2cd8201016602c420988ed182600bc02a86e70dae1b5489580d91c42388c1a78f94854f06ac0d480f71f32084c14dc80304f31064481413f84f2084c153827903520b0408e80c5053601cc7f49031182604fc4b589170d8e14645a8413f8352062c6bb81ab1c1a376c07b85090026136c71384cb122640ec3b1875d0e1a1cd409f81f304860cbc78c91431c3d0a6e0d482c101ee142428b8c8f0b1e0c2c48c829b122e491c202890e853706a40d58e0d023a03dc32184bd0536389c3aa86810e1a38ac3f88f92861706a416085170a12323c2c78c6d0316047407b8171207641143ad874f05361a7418592470f7625aa185c17120761d6c39c80b50f762522153c279035606a407b8f99054e0ad436e923b10810a9e0d481ab1c1a376c708826b1f4e20ea13cc01f002602740d382790fde10644294279835606a41608ddb1c1a323403d88070f5a2004135821909721ff20d3c17103ee0c2410a40f7834e03dc13c830b09a605c424281c1054d1216268883c854f069c13c85070616134c2f885090a2e06a42c68e290af613aa0d3c5171192069c2f8817103ee06a42698507191e026410a41a782e2134c0d381c10a0e06a49658c8f1c520a9c84e41a784f20c2c07b84c911f103de13c830b09a6143c24284d304f2143c28381ab0352004c07b92cb191e36a47248df7213a34e40628c3904860cbc45981a71d3103de2f882790a1e23ac07b85070616145c28a88c91d51145626e88ff03223fda287c0f70a0e134c0b8851703520704713850f119238a2287c1a90a0e05c426981c11aee06ac70681390616146c0118c6d0afe341406a8243054e42741eb91751c3e310471142a78352134c185858118da15ec04c893a81ef09e418584d30be205c41538841107a190407b42a784f2141c18584d30be205c415382790a0e0c2c269817103523f6c3b1875b0e1a1d3c7ff850f0a2a079463681df028e3fa46d383d711f2368c2248fa08a2b134c0b8830b1fb61d6c3a78fff03120c2c2838ff90d3a09e43dd89028a1f) (ReplayFast.packedGroup 6 0x1fe184885d01060ac493287630eb61c343a7807f106e0bbc03d829322ba230203fc85d02e2020c17288b3209a23047f5840f116d002e041800b00470ba409f400b82da020c005818d030e247c1738856801705b40b881f70106002c48482db0429002e0b68889003605c40568599010607040d3811b023a048c092812110ae25c4173891f00161bec2ca87390ec2080434c92828017020c173891f02e207043f680ad0562067c81d875b0eba1ce439a81fd004640dc06481ef005e010c00540238a36008c009807300fe24fc1c48b3309ba09cc91b41a782e20704056827102e20bfc0d5816f01f2069c13f88e6834f06a40d3826d04ee3762138c1710382020c158873f0eaa07c6100869d1fe9069e04182b102e20bfc0d581a9052e375c3aa816f04e2382a0b6c1a702e207dc10a81f1101e207c3f9857b0d7605c42cd801b0ffa020c15882db05ce200c13c816c83e3207c3f9857b0d7605c42cd801b0ffa020c15881f7042a0b6c17388030fde13640b641a78036020c09f81a705ce106446241a783e2006c0418279054e0b6c0b881a70832214c481807b1ffe2ab48e942a78cae020c462885d05ea20dc35d857b052613144604279803e004c04e86570b32142428b84b505520e242c683e284e712b43568f9483e3103c32b801b01060ac40b888b710da04fc16d82e703e223c44218641023a296a0f8c01b118a142428b858b02e207dc041887f213a085416d87a88017002c39091ea8037006c3ef81ab03e239146d082430fa107c600d81ab097e091c12d8d868387096c68641958c9246ca00dc1950bae166404182b102e2146c0d58509003e145c28881a90026006c1348f4b050209fc4ba86a902f60abc3fc8887038607c44b7909d1666027200dc1950fbe05c40d581a904f20a9c00d887f04e62382153c1710a3606ac28485170a2206a4472888704e708640e0833f04a235ca00dc17103ee154c10a82790bae020c00f8013003609cc175809d054e07c62eb87df01060ac40b881c1090a3d9c19f85730e7609440f842738bae105c496401b82e2166c35d801b0f6a1ce47b381c104e6218200dc6bb02e2166c011801b003e004c20b85b10af621a2139c1710e721e94139907a84f309e40b885d701060ac40fb821510fe218c3d782dd05be20bc4448187023e1aec3e0470f8c1a18ea13cc1950bae05c40fb8083042a0c5c13c8021120e240c2a9841711d909e60b881f7042a175c0418509003e145c009809d090a163416f8278890b06ac0d4848504a208f46378d7303ca363a242c7df067e12140ee864383ca3752242c7df0356190c64f41958356065424284ab84a208f41298cdc890b1f7c0ca833f051a0a24255808302e206ac28b848503821c3c46482df1f4e233a387c195051212143ef833f0356190c6c881df1cb9190e3ef823b047233ba19fc1ab0352383c11c8d84832b06542ec833f10e106563ef833f0bae05c40fb81ab1c8a36841218215046a06ac3218fa701060ac443f8861105e1b0410c818710c61ebc0ca82df1111190e30e81ab1f4e1eb219fc7df03560cfc7228da1048634aa19fc1710fbe020c0fb82150c86070418b8509003e145c00985d50fa61fac04e8c71067e1c3c16f858c8fd7020c01082eb12111f4e12d84be8c8706ac0d48e0b207235d22ebc083056205c417f81ab0352207c2cd87d310461b042eb881b0fd62004140827f0bf61aa40bd82af1006190c09287f320ca3fd23f5c5d71036207c3e988230d8205c42cd87df01060ac40fb801f0352004c1448603223a200c10a87f305ba0b7c04e93351051175e3e988230526200c3ef8171035606a47d38801051208647228e0b1bbe361c2eb81c1214e30623e9c81f0aa61f4a3d6c08305d60b743d647e99ab63bac6a247df8fd21d0c3ef47e9846a146c28485f48fbf1f4c4948415103d1f4e20c841310151f460d58cef1a3208e469545998fa2166420389488fa3166440f477f8b0a1dfc1c347c18c7e3f9443847af90c60a4c43c473d83821cf47ff47ad91121f0443047a982e206a449d890312f2160403f81c11931153602691728a8f15342a384b8898b13145864785826a19548358429055504a609481568dbb064c0c181548dab38346c481df1c911ace05f8026878f063c1e346978c821e12349c08f012a134a332c3cb0ac614d42a0837b06860034007835f06c20e6c1f6859f0b6e1adc2aa86cd03f11986298803f079a0dec1a1463d807a1f44875462b8c921a2a1ccd06b07321812308d0ab0ef1182e01680568a87150c9344015802a4ba22f8c015259916de00a929e8b3f00543084133802a04ca094c015025115fe00a860a8a3b00547f64519802a4a3a28ac0150d65143e00a91688a0f00548bc44f9802a3e12275c0151eb5057e00a815e814f005405344d5802a3c0a269c0151e01009e00a80268973005428e44ab83563e9c46844858d26218223ec5db0992198a22bc4bd1e290cfe0d49252833b062c0ce430b831646a215bc6bf08ad03f60c580fc8537284450142958a5e496207bc51b01ed08a632491f4843b1b4495041fb8a620cfa0fcc3cb09f107d629a895c835b01946c540bd802a07dc0b880bc833b1af43ef4195898a47a20add205016d03de309822881b316fc10e40cf831240d205ac1711166070442e4083835a0674041817105fe)) (q (ReplayFast.packedGroup 6 0x360244ac1e703b6325a449ce611b36079c652489190ce29441678a5c911f0b04528488d856a0b34533488b856a0b3452748899c4e32b40ee8da6910f134453d44c78d7a3d521d1c3bd07460ed465a419f898e067a3a3c4d10e8d16662cc902f0971221618181848f3700bc83743638f362e5c5404113896e2a5a026c04d02260d8a026c04d02120d8a441ce111b26077c732441b86e6106a43fcc8f18fe07840f38d828f8331ec3e08caa8a03140428685ee90f70dcc7c147538ea638ca36dc097004d15766c18d711b7a370c02fc55d00be0fac36d913490f3386c0ed8e6490ef15b40e948758ada117a3dacea50f6a3732439cbdb17f207ac6164871a4a221c40f2925690e331c40ef8c8a90df3a249918d9a90db042430d48698a7e186a433c2c705a60b5453c42818c260a02432cbeb06e62fac1b68eb31a7a10fc7564863853a08b4289916490c314b4429439987320f7241bc09701220ec2293c5270a563d146ea464f8a5e19b42c542af855e193c41b485f8c2e358a42ecce512fa428c7a98ce512fa0dac851485b94ee29441448a5e8aff159489791510afe19f431d48598a5a4a0492e867d0ce2162a358cbc709a212ec54a46538c9e194c2f8447b8d62060423d48578c9e0aba428c6a910a121561d08cc290a7198c2c642a38ada0a8a428c5710c25213e32a91ac909b14cc85a858c9097145c284858c85470a8c0e9438d871a1dda424c07b14b105e60bc83608cff13ec2fa85010c3519ce339867e908f344c21242ef85e6016417748459b42361c1238cde8227124408948199b3e206469448439b1a2e3240ac8151de1210622786fa8c2b1bec2298ac489db13b430a84b8907f134452a483d9c9a090c6a3422789a6089a41dc45319a120e64fe8a2705162792057c2fd015e485a138c271096e12ec51448378ca612e241ac405143120ce2529124906310f42298cca905f03747ca482d98c231ac21d8c648cff19fc22f43ad875a353a414cc6118d20eac6314825a09e4492411c823089e114473a48239ce2114c7474821889a349a40fc45308a23b1230bc4490896111476646138c2e184c25c481d8cda117a40dcdfb103515ae2b5845e9037103c50d48198486390a40bcd5d1d8d205622984511d9516160fb8171060e19f42c385890b0a12e2409c6710cfa117a408c81118660d9c618481186da0dcc7494473809a11ca407c19302a9164e2c98645097120365cb8a7a9017264c4f8819d14690cae032832b03a11ff6401858c83b30764272441b8a460edc20d876682a305443fe8a6e82a30b3c1668a80829b05440a681848c171bbc3054809863a2cc21ccc0650ade3e241cc839c89ef1b9c27b90d6813f14cc04f480783261dd2402ce6704b6346a401c57f0959200633a84fa8ffb0b645bc469b9542141a250c2531b55119606680cb0309118e3d0879d0f1e1e5423184650d36059c25047f989021ee480f92408447029c34440618606088c03080268fe72784506828b13ed1fc65588a9f15460a2c39547ef85ee46dc13147ed80b212b2382c24f04a6373a07ac0330e0a1bdc07a47eb8a5244623efc5250a5235923e9c56523c51bc601a92e2834b42bc0d286f08fa3131411747ad8f5a1f4466081dd1c611f460ef81eb19211f162b5839c896316dc25847c183d21ed60f38cce8f5f090c1278e3e8f5b31dc6de81e51af51ea66c08c7d03ca37423d2c1df1b2d1e6e26884bb14f911ce23990268f3305d47f74305860a041c0c241ff8b3607fa1c9d1150e65087e1c9865125520fea090c21f05b604823c0c29d0fc1062626b81888ed714ac8e840bd817a08323b0c17d1e9a3bdc2d083f88e7f3e9c39dc10f08511c762938dfe8e270ea498947038c1a124c31d46fb8df61c0c6ac844d1a811c0e21a84371a911bee7d98d628d6f192c16f868c8d5b190416287968d33065c09582dd02a9153686f85ee82f305e42a6454382f2150a332c1790cc90c9e0bc83268cc705e497545df82f21e022ebc1791e1101b60bc806c8b8705e496a45a782f2169a2dec179222516660bc928a8b2b05e48b7458b82f2499a030c17900c116160bc85c289f705e42de44eb82f24a3226cc179230913160bc9004897f05e482a40dd82f20372256c17909d512160bc8f1088bf05e435b418582f206120c4c6b923ed033e0c482c924fe033a043c57f0c7500261fb8bb6800700240018086864313ec19043ff800e1c0a1a6c54b09710cfe01790630ed60aa2155c1eb078a3d5a154c02f21a10a9e00e81d6852f07943cc429383be161213cc52b049e09e2141c45f069906be12b81e9035e1c7c38e87b30f62177c27e8f5c84f33fcc8e84277932e12ec4c84273a1d614ac7f891d084e3288c2648a3083fb44a45d941ef8e263fd20d3cb25080a2c820cfc19f09962a1a0cfca85096e2a0a0c6c5130a0a163a0b6c48b1edd04fe2ed84d70cc504d635786a50b4a1684011863a8247181c8ee412187fe48d414186a10f35032635e87c4816b335c0ee8e3880ff161c2c4857e804717ac2f184b8803f053c785401b826a195488a82ab1f8a3c74302400b8036002c3fe808302da008c414400b82da006c2cc817105fe020c0d5801f0352004c056800b10ba232c03f88b505be0bac05a88b3106e027408e818700f609c4644816f191603e4136827f116101fe03f86c91189) (ReplayFast.packedGroup 6 0x384c735805f1cd109366d08f571ce9092e12a8a1304961284670424b849a092c6774255900a09546d0825919bd28565e0840d17590ab61568232930f063c4c34a13849e09241288d3a94232984548828b14e525964b2811f023a0a2c5af4a0381b608aa1a8c3510b4a0fca4fec77707ea16941b049679346259c58e49fb8a1e1dda4e9d12102ad2746219844b1d451a8e8b886a292df11444b749cf881a103c51a49a3882610544ed499d860608aa4c8c13312c10e3601380bb071915162a2901092db25b44ff498d89be42924c5c02f00a1260e226827292f719a433a858a809f013c01347018e02015a4bcc419080e2da24bbc98308322962351c6a3081a3bca4bac6c30c4925ce018803b17c50996214826491e723cc2068b9292e315ac2fa48f588d610a240dc81b11e925be2268d2c82ab05f40ba815492db101420c89fa92d718542ea8a1c8d671b0c35e86c7179102ee05d86b28d4745c477a8b9080eb1a9403a45c381b6170a0b0c6a302c125a6202898a8c0f2d5c5ac86071789259e20c89ce8e53029c34640e19d5634da037c0e100dd06f639481bc81bf037c117439387264252474c8e91167103497345839166160a4b1c2db09fd0a9e2b682a5054e170a4b0c5b7096520c64b0895d051a0a1c5aa482d906220b24b0c95d16920a245c34831906232dc65f488d911a456c538495f802e44ca4aec72b16260a2c583468b814e1a2a027c4d3009d25663098fe092ab134c7cd4953899644c245bcb81116e2c424a8c7990419253e0088dc0929b026c04984d285972c040e08b6c82a3054416540c38032030c06d494b9e6a0eba4a4c7770fd202fc1b04941831e009241dc55b1281208e41d8c669043208c68e88211a55251e1238e3c928b07a47ab48b39e4a0cd21d7c945075e0f0445949459ce63a341d48e8092872dd473948839b2e35d46b3805f1b3121e673890c51b39078e43c81e31105229e4538266875f39c41d78e6a9283149486681b4927f30bc12d8be6927b288424584811459217e42f8caf1ce524ee7378f571b3524e606d822e8cff19fc22f493788e60fea49ac68509d10a8e18b82a308bd05e62a08178926735f463c81e51b91073e0e7820c926301f43f1492f89b212e2496c613050924ae88191ff0419246e2d4892a8ea7246c3a981e903be389248dc91b1b9924ae060820c924f08947c446439902190c6c241e383c607a46ba473b8e7642522bfc1a90afd21e643c8d9e924b036c11949238d06436a490d1bf22c922be1c188ae8e031c0407847af8f5e349248fc207243d246e6bf81e31b49246603d915c922f30ac32d8c2c900b20146c9490781b608c2468c6d122bd1fa628783f28227132c2648112885b3bac3f4844508591fa677589250fd1185e30b84428f83144c46847b58f6a241c3e0490f9d824b3c76583bf197524369159224921737f47178eb100be3ae2484c2070989185630a84050832287a483c1ed264921fe636887e920b317c1d38d30920711242178d32918343fc1fb48af823e127a428c351071612e2420c17b1181053e0a7814b030920a635788508df708c455085948c2b28d42038bb887fb0ff457240db81b622ba1d9c6150df6114442043ad90520eb41d983c51a7d240629986630cd2163247fd1890a263f1a442d22f0b82037e06f80db110a08b21cdc567073523f646b918e91431b3c450456b954213ea2b3c5670ad523ee547841913191f163e2917b09d523e68988b1291ef42d496248f59bf628542038ba691e749345a148f1a372106420289d291df0ff459548ed895a204c04148eb85b20b3458c48df91be269a474cb25083227422cccfc90b3123964728fc485970b2c56348e78d9a1a32472d04f1e0d238e26584c9150123862f4869086370c6c57048df88322ba246ec3f911b71abc35585cd0a1d235e795912a91ab10644ce483387c220cc1f348d3942610645d548d18a0a1632467d10107bd202e4c9880b058a27c2466ca8b080e264a465c50f07f1231629986750cc6163a461c6130a3923060b9815486df0dbc798469789ae47ca15fc2bf0d2d04fe16b813e88fb1af423e488b82ea3d7a0ddc1dd0375219e4458a3c8593219c164488b858e222a40fc44b103d0a4e2928292852f00dc14b47e383161f8a10fc5a1043d1ade36786b682db1b0c0b6442b894a0f24281839b003a141421548bf8d764b5a45ec2cd264d199e35c8666917339bc1d08e7c84af32941d38e7c84ab095412b8d2a90bf0edc1d08e808c2f110442f44439172185c22148b99d8a3b242288d42916322e445848a99b5e35ac6d6805f1af1217e223885e90ab170445443a387462152420c43910823b0a45cc3b5077639ca28ed2070a3922de1468289168d22d600a863a91670eac73f48b19d1a0edc73848af81be0612456c86908bd185656286151f6a1bea44cd059175e13242658a8890ab22647c088549157042408bc493022d13b6276845e85a32abc1688aa285930b248fd8ad0833b0b140ce48a98b7e0392453c26305c608ca452c4fb20390b461688a389143192422f468f8d561a3a165cad905a22902164c2cb0592292a186c6c50619227e44f88a109022bc244fc89f15d517462e882f6914741ac214884e9143122c44fc48715cd227657191ce91372d741608a7291333e0465d489783ba304a0f0cc7d03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc06580c504221cdc8a080e10a2619748f68090834f04247d5404da1de0164032891f0352032c0cc8111106e0df402640f38cf219fa04bc36521de0164032891f0352032c0cc8111106e013405b842c809b0424082810300ca45fc8d28473009a002444a850d1f123e548358f33092e1b34274404d80ca45045db850b009902460cc80c50b7a03cc5f5890d19f2010c3cd405980b214b4877819902221dec0c1897d0206024466281ab106e0ab2048c19902220424877805912fa1dec10981770a5a032c0488fe91e7a063485e91ff014e24e43bb85d711ee092c0d340918306024404b88370bfe279a0adc0830562256c48988d9061e13cc7d040598426016208cd1db04cd0386293811880b30664088810303061dec8778a1508fe102c24a837d01c214bc2a5815b00b2097c8b385c1107d01662978199022204240bb81830ef6097402c8fe9055e0bcc17780a70bca19e4456405983320444084810502ee060c3bd8091012e20dc11392b510d2016433c881c82b7102c24a847f21de28541be80e102ee066408881090196036408181830ef6407450d85f3245e130c7bc883702b612d40f182b3081a22320f1c23f1472133c0f18fa1081a22da11fd23f0fe23e843ed86d5116e09ac2068b4a82b73c340ad819f047e069a070c1990ef60ebc0418267049620dc07084e909ca18ac35280b7034d038634882c9099a038425043af86ca06640888109020605dc0c1877b019601cc2a883af04c606ac41b85d109d201642e288a68ba310a40d582b1076617441798899044a228c4658ba5081a210a2e8c2b100b20b8c78680b711610ebe1588199022204240c1877b05ee24e42e885130a3610a441b83af096a1fb438a8beb19f224340218fa120e622dc42d840d0c0e1f245c647ed906212848d3840d15062eb48e48b7c875f3c341d9815b072a20c41d78ba4881706648778a1508fe2d8431b86310c7206640bb81110212060c0bc8b610196153c2a4840b0fda099c12588ec8fdb06645b081771022098c0d588370fda0bcc11288cb08592046158819916c2044408181830ef60bdc49c85d11f7a146c9398837096a3e8451d440b8816020c40882670d160b22205c1770816098c0d588370fda0bcc92682251195102e0cc81110212060c49c85d10a3610a441b88650816104c5d54a1586fe49ba4cecdb503be38b24bec591109620da4b2c5e90b121f4248acea91d2e30dc74a8523122922c6272819f142a1b0c5d288b1142225947d2465d92fa19741d083b71339290670c8d9d03be3a3236dd11506be139a29dc53b0db6067a476ca53154a2c3c7dd8b1a8b5716ac4764a398d922aa451c8fb915451a6e29682110a921a6c3fe46739ce20c9469345c58b8a19ca51fc1ed17f528b60879277092d286e3bd8183110a174249cc77b0306037c2e8483f9f1608ca3e8c083014e239a267cfa116290b4606d87d085930b2416844cd907e1334267483f907e2ca2421cfa11085224662281df182919764be8915214508fe11f865d11de1fc2168c89105a11f4649c8aa10fa1284e3d68c9506d231d2045c08b18ea0dac3d642bd957a0af451f49e78ba2020a4d2c20d123646ba47bc8f7031a2312480c6a90d422402477ca1b0d91133e2678a5c834f069c20688ee933b3b7c6e182451ca50ab62c8818d22060ab21fecadb081a0ff2072c60313cd02ee0bf80e5017525b60ef8c9a91d70edc5f0405b9c5e016c65e489191d62242462d0bd0c3623124acd0bd031a47fc30d8812924f0d3c3f4462992da106431447d1933a1f42479cab715d62bb45548299158110e621c8e6c8d7318542e98834847f398c6ce823f1c8110be2178ce68cbf1ae432f48c98a02426c4b048a19d4e3a7c21f8d348e7f4b84133465d9b4e391c11c8e628c9f0de488641af8cba06ba30bc47f0c2d10b692688f286a711fc21640bf817e0d4a0e7c301114102e605c81ce86bf0b7c87a420b8ad2082a026c04d06bd089e28d82268a4319e43274061835601820d7c521035d0c1e1b99222846f08dc40283d307b61cfc0cd83190d4a3e7413387990eee0c1a39fc237100a0f4c10a83f704ce2902183c889106a233450e88f10bb20b4c0758d3a846f0dfc11b411382262a4a11bc805046e066c7cb8a13046e066c7cb8805079e099c12587c1001614b41be87e911e108de11b880507be158c10a800b049614b41be8a2d12d2413c4788261124e254211bc805092208541e783f70dba0c1c005852d0a961cfc2c3867b097225644648207098a098411b88f091930fdc13388f1046e3c744448835143a2b2c2ec89a519611cfe29683070f82232436984e7241244bc331820d10d205f439f89609483092c4784835976a106441a4a3d9ff61adc8974a2d8a5a0d32511cfcd0c920e4489949a59c5607746d54889934a467212cc3df06f20fca0f0c25903c22222510c2b514d125a603a9208919b233420c89691199287e91c8bfa94370b4c43382bb14c9286648f845e94270f7c4fcc563119125761208e74911b2234521492b87ee0852098c56502623fea47cd0d50146403411948c1854e117a44ac8c112350c6e18d840f081a26b2447d23313f120162c886ff0f320854296892a8d93219c584888f154503ce52b8aa916622c8c5898b2f0d9203ca105c20b23dd12864ae88f884b3225444442559bce) (q (ReplayFast.packedGroup 6 0xa7468587130e663562347c2271a9249f43f08d0b0e2635621b7c591031a435487b80a28507089c6a4839f07720e841da859118d635446b1898d0145089e5f886d506f6352c022837f1abe0d946958cef005e0dbc37386e90dae1c6c3478d650fbe47ac1138235049608e40ef80131a161e0467f82831ab11a3e34786d58f322fc408a926d007e31ac0639097001a01342989079253a124c4fe907f07960f241c483f91ac6458c138432180ba00ac0638321159d1b2611c829d00251ad67ab8cee8d270dcc5f84691849608e4685910900251a3e5f8836519de33fc15486e70dde1b5c3b8868f1a92463c1cf83a11e7a3542347c36524b60dec6a891351a9519fe06383770f9d131e31f84bb098d12b60be817502ad10ee83a81288697057419743218ee61b5c02283eb06420d2a025c91b009626921b5cecb18a60dac76a427f8c72152439484be821b043413f424184822574747424184823a0c21d8e708483090421b8e6c855b402415684ac8ccb14cc4bd44bf8a5a497432e855487831ad435286af10c10c0e24c873285370f046e2417982f20452105c3f304160fd20bcc4bf009a125409581930606124c0bc8665209e0a6a332c6390042153225fc493092a04ac1818193009a002c3cc84bf129a1a640bc8215209e41e232ec6390c622182323c04d134d188e1039244812f025c6f24613806a0774857460b846a452c12546078b3615ec48845dda1e2184a2e2c6d1265d16d632086bd09764a247f144638902107c25b84631d79164e2da85dc8abf1a0404f90bb217e157c85c8533064e149e2b08592817b007400781cb01791116229871c886714bc8614343947a08520fdc3b9018e21ea009cc1d1bc6364402181fb073e004c72783731761004e0fd839f1bc6010c6c88d19068639540098e5b07ae0f5464f8e5d018e07ac02840139a3207ec1a18e55073e378c0218d91002600e42228e59142a327c063805d027a021437986e913150d0e1cf8d9107960f341a141fb802634640fd8e550a4e393c2989097068e0dfc00780111cb211142198e5b11fe395a293cde30086364468c83730c46113c5d88e5b076e0ee42528e5d214a327a0fdcde3008636440fd8e4f06e60e845d841fb9bc6010c68c909703f60d9472891350c161de2009cd191bc636442e280131caa307402186471c9e14c41bd85271dfe327c06383a700a207ac0ee8e5d2206383a293c37b0a6239542a08527227e327a293c39f0a62378c0218d91179e031c02881eb03ba397470781a90aca44bc11f891f001e39ea009cc1d00260e7c2e28d191b22191c727853106f6149c1e583438792327c72e8e5b018e14940f591c0802717146f18d91179e307402186471c9e14c41bd85270686327c00980c70cca397429281eb0f9e0ddc30346479bc6010c6c88d190a560dcc85b8e4480a300e437886f30dd20142315c36d216d17167288d911a32378c2e28e4f1c8a3074127836d055241c437385250dae397489a925b1ca917166c88d19007214ac1b383370ee21c8c2e24607a13239622ffc37521a117460fb8fc48b8b453c722457d86e64b922b6c6f71e591536026821487b70f6c34385908a771a1c1ea85908a4f0f3477f451b89da069a27dc52f0c6e133c86c4037807600dc635415f88be0c9c811815e89e7020c36685490a9e1a2a267c6770cd613ec49744cd9c2a1e9473c44c38986435411844c393a60572111c50b0a06408c11144a19bba077c6fe447388161a22217c4f90429102e32386450be10ff69878214878705fc49b43c18782112421743c19b6210cc67143b19e3a41ac80743af823e3eb2197c04d12fe1064523432b845608b400e910a86530b9c133431f9b162862177cc5b18d2077c62c42c9a0863f6a15ec6cd00fe161c45a42a5854a3332159c52f0a990abe73790c51b350ab6352868e854b0a9465c8ec683df0bec05681ee854b0f0c1e08cce847f14b44019280844f00bc85841e395ae10644d0402d805a1c0205dc17d017506665ec8a1f03ce225a0c0c4e10d21056e2b681d481e715f48da40d9908201b442084be8133219c47782bd0d910256237882e81230c7c3fb408f8c6e0362026c04d03023eaa026c04d21de023c04a81150122020c1d84091809a43bc0a9814b0132024484b808f012a066406287991f360ec43ba81050a2e06ac28d926320fe47c441786370766098c07080f28123045402690ef0122020c3498f9a812312548778a1503320134047809502a60ec410981ab0a36024417690d904c5024628d87990ef6125423f8a63098602440ad404d809a04520d3c54306c103ce42e88ba81b34b1c80e40978086307a048c177105e0eca02cd2d31e3d01360d38213009a43bc02c8065123e1efc10883290bad0136877805900ca06a4026883711ca066448f80b7012e1efc065809101e6099c06c806503520ec412f81990222040c13385c10ef608cc1528605046a00fc0828837123e1efc06282110e6e450428585030c3617bc22f86770a7624540f18b7b07fa0b345088dc703d23b2c629832f1c09078e42f887881e7024487780590332060c3bd80cb04224504195851301bd02468778059012208448439141237e0b8c86e40918332016487780651b161dec48f87bf05ee447c07990ef00b201940d483b1007e013441b88e5033204440818183012e) (ReplayFast.packedGroup 6 0x26fa3bac309148a0b3451046fb966244e45e0446f88de0612374c5990fa909162928fd30361090e68f83211a41079617781e503d6336a0e1c8450386089c1218012838709140e14693a65a096c68181dd18b905de0bb86928d9305dc36443c382ee0f0a34dc177124919760bb865c897f05dc25f42ad82ee0ab2332c1770cc9057e0bb815e899f05dc267451b82ee146a2afc1770abd13ee0bb84fa863f05dc18f40d982ee036211fc177047d069e0bb81a68cff05dc4b8466382ee1a6a168c17705a102560bb80948b5705dc2d5463582ee280a2e1c1770b8505360bb814c854f05dc153462f82ee241a1cdc1770735036e0bb80da8c2305dc42945eb82ee24020a7c177029d159e0bb85668ad705dc2b545df82ee204a276c17709d914860bb85208baf05dc42c45bd82ee20022d9c177100d16560bb87fc88cb05dc232454382ee150a193c177064d162e0bb85de8ad305dc2eb406d82ee01b22acc1770b7913c60bb859489b305dc2c544c582ee1362260c177098903760bb80dc890b05dc242445f82ee117a0c2c1770309115e08f845688bb281c56a807b14f50e6601a83988227044c25e84cb09a22efa011c17708ba008c86e91650a5e1cfc16d85ef0b760194369831e83ab3b2c8628dd0804749dc08a86350c5e05dc011856910e9008e0bb85eb0bc601940d481d5004613e42d388c1035a097a22ec5f30c6e0452226c44f0899111e1288226818705dc37d801d0185110656b807b14fd108e0bc82f0884317942f684b886eb289c20c8bc0864721444fd429b888e1124113427f87b21ba2105c17712121f4a00ac1770a5a18cc31685490cc600544294035a09e3f14105400384fe34b4001803f009a00d4135c3cd253100d667b827f1a5a2fa40218ce1005e34c401a836506f634bc3089134806b09fc696926f0007317c5f48ce104d634e4867826b1a7233840f585250e421bdc0638f2d000a000c1b287ce80071c8437b826b1a7210846828ce103d63cb40028525006a156469883bf018e000c87e87190f0609fc69685310cfe1f3c69a836d1a5e15045b185b3219209fc696907f2102117469983230846130484b83c91a6d09fe5f48ce104fe34d41ba826b1a72148c1968d1b09e233dc0218745067e42b411c844105360eac6878d37257e34c229cc177114909fe0bb826b1a720dcc3ba827f1a6e43147ab82ab046a077c62f8d0500ca247c12586370be619dc452427f84d634e41b980311ec21dc437787690dfa1dd41968f570556077c62f8d0504fe0df47988d2e84ff09fc29786370aaa471467b85392282010c888444d889a089a3bac26b076e34e2278c26b1a720edc0e342b383c6104c4d6427f9a5a3384113824b12de09ca135c27f1a5a0acc1cf826a85672fa41b9877519ed09fe84f8c5f05660dec697827f17d201cc92d8d31120a0c82159c781056634d484284f11a6d1e06670822717d233dc021827f20e6346a13fcbe904fe0d943c082b382ee18dc33282b284ff0d945f4879b04fe0db4697479b97d21e061bb8d3484ff05dc2a09281010614b40fa827e8eeb3384295913d17d109ae1d08f3d1a6106f613581bc8b271c7c3d985928e8b1494838434787920d1a396c46b06b50a6e14d8d5703d2240a392c48724a91c76221881f0c2e113c77641559f123f14961882481b3055406c42a3a4260a8a38dcbd7147e301a1e1cfc500da21dc90983c308bd10ae4b288e08643011419042978e5a0a5c81590ae868f10ac1a3800f002223fa1b4c36917291c0602680a28de70e7c350c04d233d04c634181308c4715a431145ff806217fa1d7c4c1075d0a9e35082a68c9f14c4327415b82b63f9a1e1c6af07851ba602691988b4715947d440b98b4602e22ccc191009a261a2c1c6571015143e28789488603148c2c142a386020a8a23dc47b0b311b9e26d8a228dab150482342a78d560a9a345c0830d15127631f84bb093906f60de912a82c70edc1da8162869b15441a646c98b12162c26c82bc895349f425441318e8a20042e082070261186e0bb852d23fe440c36a86c90daa186c02693148dab186c8f885170a5a3cf41be86d523ca153236ac18d0fd2084440d461b8aa647c42b0852d23fe1b5430d8211092206344ac88c5046d186e85e818d0a9a1b3c22f84910c351b5636a867d009a201236ad0bd0aa647c42b0852d23fe063422f861b0daa3d1c2a646d58a5a47fc88186c99116083235ac1c1058240c2303c6bb0c0d1a4e2c480a709d904a60c981288d2310645bb468f83be387231ec12d07120f7425883e325764a92141c83509921852113ccef0d261a3c6af82831aca089c6a4869117e233fc69586ef00861dc431e833f0e4a08e418986171aa24afc00946938d1e357c1138d4906ea2fc2348c6b517e2434467f468f850635941138d490d261ad47b087690dae1a3c6a8869106fa352c89a8cfe8d232f341138d490d260a0c6b2869119de0aac63581df1a16019448f81e91a7606b42eb83b7218a471469586c922c91ad61138d49007a33ba348c2831aca089c6a483b70d261ad2347c2831aca089c6a483b70d2633bc7ab8d2b050635941138d49076e1a4c67790c503be1a42141c2271a921a4c6778bf11a560134141918f218a1da411a824b04721dcc009868f18d607ec67f468f844e35241ed8d6306de0f4c6a8868f1f9a))) (q (q (ReplayFast.packedGroup 6 0x14a402180c726322ff219bc7371c2d0cd60268084864b19443268546860719cc192843885df0df48d2427d87124ac2135c03d12e500e601d8039234109164cd84191555090e2b484d883cb07941778ced03ba34220fac04d1035076e0ef883a835b07ac002418d8eea226a094c59124ba1f04467410b88020852066cd0719d6077c6b0409f86fe0452042c03f04d500c63298568805700c468e802b18ba017650a811480572f9c063802b1a52337c29281eb214e33d2015c09f018e00c468e925b1a420e9c015837b048500ae92d8d2100ba337c298802b19ea010c5c786eb0dea1bc4309808503ce340c68d804d220644bc373853b141212f4693409f8062347466f853106ee0db46928d1f03ea15046938353077a193c11385291e42340c026925b07ee0d0a018cbe719be00c462e81fb19e900c666f810b1a5214b45f38373065a027c01880831a36076c6818065123e15940269103225e168c1cf83d30199042e1db8be706e6337c5f3832d0062251468d40cd8eee431412590790b7a0d3204fccdf17ce0dcc7ab8be706e6337c196839f07420ed46908d270ac60f6c850809f0e2a092c80a40cb8a8210ca018c3030216340c0d68d1d0062032c694824503be1dc439187e5076e04a2065cd1d01960e7c2c88f3d0d0e34841d48d2681973474018852b066a1da40858d03035a3d5c862823503861a4c1ed83370b22490c0c6836f0bbe448406580cd08ca09f406f43379a4e1dcc68e83d31a420e1c38984990e66348a085c1ad1a3a00c4181810b1a5214b489791030d0e0e7c25490c5053a070a181c3731a39042e68e824505561dc462e8723076e042a0d6c1ad22a60e6a0d6ccf51a3a0cdc6818d1d006206b42a987d31a52077c18141ad924606b21cdccf51a3a06b419bc1fb18b906b666f8d291a3a00f418181df1a06019448f81ad06e60edc8628235090a008c33c85388217337c68e90e7218a077c0858d028607337c87387210ede0dcc122c523066a091419b4297832e1e6a122c297048a089c1cf8537211e0efc62e4297873e091414b8d230776349c1a383a51a410a5e84b843106fe3492122c3b71a3904a666f81df044e14a40e181290e2a208412292bf1a4104a61138cdf1a3a077c01e81c3042e1dac3b8876d0df21ec4149865b052e31741138cdf1a3a042c0948d02848b176c38a83030efd04a62ad81df007a43942ed82448217092c0e18235003f0a748b2806510c6144c0948231224218bc008810b08ca007a1b5c42305ed0da61b4815f127d0da65fc918317c50d4e1be8432800b031c29290ed0f9e1c84002856c83e304740e081f0864f1a741004321833622aa182ce3719aa07746e942a582be33ac1298dd2850b2f845eb81e917b909de38f84fd0dbd088e0178a6c83ab064c5b041d184ee134425e8a3083570db4190415f849e111a0acc3c521c904ae31b8295238a4b1c27d41278e3a13c400e812901b5033e1b581d4817304ac0ac927702b2179c342866d0d06170412e822f00221cc484686790032049c78e919508f2069c16f829d07620ab402680b9019e0d4c0af8c7514261eb41b4880d140e126c53d415f95aa10544d340cf803a0a9464a84851f7e0f9406741598a5e0562093c12704ba170493b901c824f1a0c026812702bd033e1978ac915be2a9c56e844d019d057e40d85c104ba08bc00e908d05be1a141d886790cda1a8c10a83f7209e49c42d4839b064e1512093c12701721a141f341598b8209742fa41278172097434285c1035614dc0ac8231045a448c008801d0bea1cbc09383e282b3097429b86790cda06ac0ac815f022905662e082df0a6e06ac217414d91e228741468628817302e416f829d042a246c83c812b84ba17042a9901c8173170412e80b9129e08c2093c6790cda13ac28c87c4817317040d582ad01720bac17686790d0a0b948918231003a049c93a82230739049e2e080b905da0b94116823102160a1405c82e50b820bb4118801d045a042c093814f0252435434281ab105214dc1ee4129840a0742093c0b905ca170417686850462004400c81ab025102e62e080b90bda04ac11881270326203c0ac84e121a904ae095900d017217b428181931f520c1444240b99f3a19dc1fe8f430c9619ac22f903f042a1c5c2e082ad0bea138432581ab07fa435405c88f90466073426740b989c206ac2ee827d0172053410280c1072e20a238bc7171f35192e2e086a502e2457c10a44f9809a41021fec6810d063e72156c6cd0bd20ab4334864b0bc2179c0b883fc855b0ab42f385e10fda05c427c43fd809a0ff23f6c5e9055a19b4366864a89f30bac2a6417183ee05c427c471d840e484a156c0830bc2179c366862d009a0ab4335845f09f20ff2156c0830a920ab238bc8410d0a45f2325c4850a71185e0c9818302ad11ce325914685671b3423941e3856610540f14527a17a14b494085270ad1113656482871569110e30b84430e3a11346ad42fd82020bf43d0879d0f1e1b8438b81228fbf238c4438b9a83a7141c297928103a612e22afc00b0abd1f6e29986750b0e150c25c47d3a28a145c00a91c48547482419390da83a71584242406d83a60a8c036850b0a26041c43647c9985a0efc5ed47bf98423d5c5fc47b3a34636e23d2c00313a222823cdc12b05ba05623c1d04f04291e0657f804d0832) (ReplayFast.packedGroup 6 0xe7c7bd8099029a364c60f80971762397a211c553109a19d429c44178a5a47fc293440789762502201cdbf009a106441c43df823a4ab21e1c40300910ebe235929521010a6e87d829b09c50e9e4478a1705160d121bbc37b057d06ae1d381aa86b7193432885f0864f04743208e008647190c0f5896c85f30f7c30d42e581061ca215bc04d056e0be417582e524e90be636686710a860c8c1b0800d1cf61b34338854306461a1c15b82f902290c8e366870285f30d842b483ed24862aec1ef42b7857e0adc1bb92db06b50afe2a09280856f1b34387835a825b1244214411785024552080c8eb17bd0126574804d135a045c577818f09020c6c0808af723b21e743cf87a70f2a1ef43b28049065e0afc561878d0c820adc5798acd09ba04b4158847d06450afe024832f15d201344d6818f022e2bbc240810115ee47643ce87950f421e3c444831b02f22bd430082f915e601f626e8fce80932ba402689ad031e045c577848102022bdc8ec87a70eca1e843c388890636220443e80491fb62bcc566838900fa2b0c96086050786108a03ec6bd031e0afc03e4101809a222418d8417065e012457981831fad012657484cb009a22244d68407081e045c5778481031e047c1938af524ee2ae408080490d2a1e2c3ce8f6e864f047c08b8aef083e132c240816d0c021f5c3fc87a10f3a0d243c787390f2a413c233849f075e2a740b58727064d105e02688890636078c08b8aef15d212044d6818f032610ac7f584f909c22bcc82780c1083e0d242ac87f91dc2125457a42f9883e120426482f8825b13fc57a8ae9022e2bbc14b9021158604b43eb8af286472aac1738423065d086e19188ca822f10c4574821b065e132c2238117159a105c2268af5091610e41468d5315722aac90c8ac2889b49dc24991c315720a1c55541178212066c226811715e9113621884ef1556132c02689ad031e05b43cf870b1eda034c5614447899610c42fd86190c1a2ae457a816d09161e843e38439159a13bc55582890bb225d221cc28b082d10c65748af704360cbc217843915ea122c21844398212013495c8888886312443f187a70eca3f6c7a38acc885f01340f1442b899212dc57b8feb15e5108e440887d155624c416d8ac2882f44c420b8aef09022ba220bd131082e2bd42458ae8882f44c43068ae909122b5c02689dd1111100636685e90e050ffe4fc83da876b0c5410a41c3838612ac1da43e5a4b60f6e3cc83f481e703cc57480f315da15e456e43c3883a1a5a050c04d01410ef6049809b12a909ee1ff90b6843704247cd40fb843603ec13d43538f5207760ee81df03d6325a140c50505010d0e0398342844715041a9403d807a088a04ac17f012905de2c381768777137431e429ba56a23220b9c29b104502560b98094876b089c009823b038507460e88363082e1ac2140c5130b820a021d8c19b16c10d164f18419169d02de21680b70d450a167ee811483cf0a1438d81eb03ce30e212bc3451b15092612482568757094c1288cec8753104c4f443a3921e424c1d141dd99a6077471a439d902e35746a3844b1d9d0e6e39c874f03e10e1e6108387076a30aa1c3c39f184201441db8c2c80a301442c8437786fa1cb21b7c9471ce90db635f92bd26510d2e9638fc0868712d409e834a866f013483c42ef91ca21fa157c73f0be509fe1c587e884bb164c3f542118422462a12bc003247e093c11d8d88817309742e080b90bed05660f58158831b063452242378c6e0dfc21985410a7e486a108c7710dde17fa105c54105dd07ee340801521b506a634186ff0f05068e28b85090b1d02f600e80bd0461015602686870d0201542a982370229015634386ff079e013410a83f700a9021620c8ba080a3014408a80850d0e1a04062c04d046d02162a9805080ff092c133896680ab19ec33784c50a5a15543438083085a41e42c3866280a319ec33784c50a5a1554343808300aa01fc2c3858b00a216a4331907880a31a1c026805080ab19ec33784c50a5a155402a91ff0ad1015633d866f098a14b42aa868701061a04387863b0c123cf4287842c80a31bfc10a403f8a9210aa017c6cf05be0f0a00fc5f30b8e089a002cc29000a007c937801f000a366c737852b06e600bc6f5803f1d124c6c02a403f9cde0dcc00290e91172446c3b380c50ed21dcc0289078805f39bc1b98005005e3a2487488b9127500be7378373076e24ea00fc0051b3600fc744852506ca37ac0178e7d003e198404283cd018a23940d19136803f00fc1b28e6f003e068c96e893a803f39bc01f92dd007e3a241b280051b3624ec00f82ae805f00fc7448365000a366c0178e6f075624ec02ac2af0346007e0f482351cc2007c3d7402f9bd6010c0028d9b007e3a242928365005e0dec73b83a5226a017c3bc8e170dca1bbc3918065221e015486581f7018a07a4843821524420b74730403f86ca00146cd802f1bd6010c8748e7d03520dec01f827f1cee385c89a805f0ef2103c8ab41a986ca00146cd8e6f0a5643a46f58043117242b2028ce7d07d20fdc8548336800b37ac0d48d9b194a07ec737805124b63a242928005077e3c841b28e171f8a08440f14051994a366c0638043035239f412b8051005506a66cd8ca50dc621bc0ee88931c2e15fc8979153035215942eb867d1d1637ac1a683650416)) (q (ReplayFast.packedGroup 6 0xf9c09586770ace0d32065c015009a022426d83e307ce0e241bf9078816f16fc111804d001600d405b856f069a41e205bc52f0c6e426c00a804d011202dc03584db1fb219241c883dd24420f8a05bc223006a14bc31b909b002a013404480111e0a20cc1ee84e1129d028e3748a4881130134351852f06fe0df405b804d001602242af81f50196050449a84e909ca19ac33b84a5043e131425c84210b82028c8cd82ef19460924122414186fa07d4827804d042a050431b85f30a5e0b9c157414186fa01340fa904f2081032e1be81f5209e0224026800b0c6e14bc14d87e907ea16fc0be84f903b1022602680cb06fe02dc0a0852f074601342c8863700160df4051881b02ca058c3f483f50636273c2e0817d0b020224979883d11650596051876125e617ca0a0c04d016e0dfc0a0800b0a5e00542a5890f014e0e040514141809a032e10a804d06fa413c40d40b7809a18dc23f85cf016e032c50b86270f9a1d9479c888e819700541be837f019602dc00a837d207e206c18d8035014621c205bc00b0c6e14bc05b8141142e13bc474811705120d120a0c0b7002a0df41bf80cba25a03b440d831b006a032c352879907f1032e2978637213605942748899014607746e340b780160df431b852f10360e9c14087991195023e08a8015185a088c611808f016e0d941bf8c21076e302c5fc87bf11fa05041f483eb1e0e309205bc08f04460a5405b408f8c6e023c06592630255032e00a8c2d06fe032a047c01503a60dfc04741d3985610cc31b8015185a032c50a802b0a022f6c43985210685023e04783e681972fe40478bdb03d60e7c3df836503a5023e610839f002a30b40478bf921ca1dac1398115028207a43b48235044618dc60f86fd18463dc4605910f0ba20f72047c115184200546168523073e088c611808f06ca032c61583d1184a0fac01592df0ed21b5c8958c0a8197113c015408f98420e7c0478235019643145fc41d3802a30845ed8c2d01960aac5fc40cb86e20d9c00280cb184506d679781b482ef1034076415d823610642098553140d046e08d804d075e289208dc17717820574547804905b2013451284d100c2046c5c2870b0eba16e20bbcbc3009a289420a8b99009a2894207817701d905760268a25081e03b40e9815d1785074e0268a25081e03b40e9831915d20134512840f01da13745de863f106a195c0c784b500c2064c5c28311059e3fe43b1836d0ae61d640fd83e10706128c5b5817920ae1bea0fdc3c91255074e1a583190c2d05de0ae8a8f02ee12f416941779782013441a81fb02ba2a3c0308b85144a061c0e987630f463af4392817725622eea0e9cbc102ba2a3c0308b850d9601345128f39051a100c59881d3117a01220fdc15d151e01845c286cb009a289425a84db177a047c45e8ae880c30134512840f01da07ec547806102bb13841fe406183f62a3c14b8b3100c201345128415173220d42a98bc10092103c076818f1786057426e8bbd0c7e1bec16a8b410532121c5b58bbb0d320f449584297809a289420780ed05ce0c6436e415d978601840fd8a8f009a289420a8b990aa62f04024840f01da0a5c5b582c305322cc4173831902b90a665e18641009a28940c7913905322d045a9847f1e6d01860fd8a8f009a289441a8049081e03b425a83fd178612ec5de8fd100c21e020fdc1fb09a212f45e182d3877a2ef20fdc04903f6013451284151732154c5e0842b023507ee16c82d308462f0a08dc04d144a01ec8e98b6b081e03b441a818722b224640b3811b177a19540fd8389177612cc3008725090e3d8a215c70b0f3e1c243ca804d144a061c2078415106a03b45cc855317824954392847f17760d3c23a81fb256210744578bbc884713bc59841fb809a289441a841503f50ff64ab84f90c2e25347ce804d029e030441a43bd809a289420783bd01d905de1c5895708fe121c5dd810906aa3f2c1a787e724f211ec1f786a902ee14bc34443bd809a0ef41c48834877b060c114406186960c64030804d144a40fc5e1834b0dba1a6430b82e716d613740e08bbd0b6a1bec1d7c743082a2e6218cc957077901860cb891d207e2f0c1a5895705620b5416183190dba2cc45b586a701362534030434b809a289420780ec85f30d3c156c389254907ee13e8b9883a7046c08e91d716d506ee2a7817082631cec1d9412d817e10ea00fc657003d04a698782ad0d9a41e435184e108e649d2078c493022903b602688d2813320242658976812f4b1c15f87e8810b021450640838d1e3a4202bc72321d600ec38380ed000e03c421e844908a6020c87086ef065a025c04c8c032362015a04cc32d0132004c6e58c090b960ebc3d980568133032c21982950a16143428884fb1b764304602409786ca015c6018c01025a2fda041c44f01e1005604b8015009a154c2a5808321b6002c21083fd0b0e028a041c015012e152c026800b03f6020c026800b025210842b182f88107027c00ac097002a020c04c85490a01026694085e303a5020e3e98082812f14bc04b8015069618b43198610802b199434180830029025e2a990230aa601348a6884d0dfe08542118377209e0ff494881f70016152c29784b902623dec04c814d1c2237946c9809703763282211c553009a453442686ff042a0ff400583650846141c92182070b52) (ReplayFast.packedGroup 6 0x43cc5d1418d823611fc2408f471739042608d8a7f09960134505818f01fa2ddc36586a320f204847d085f908fe12043b18b9d0eb2042409a8b1d050e014c5a64135925203f496d888b083a100409a8ba31dfa47345cf41219d3a2dda07ec11b1742075453f80fd16ee122c7dd804881fb046c5d081d514fe062c265848b01fa2c742778ba30ba61ab45b28121169a180c3ea40fd809a282c08d8ba103aa29fc0b6879f0e16132c07580fd16ca034c5d182d70882051a0c4c1a3082d05f64c4841914fd05c6026899682b73f340ad8877165905a613481b8802b013400a415d833601b2096c29d1e4e041e14e8126810f14c41bf82570e6215a4007808681ff047432082c509ae1af424084f51f4a1e5c3d0879d0f3e01ec3c7874f0e1641a47db8217087e3d2c0918ab2817319040c44085809a021434889f6810f47140eb4085810e041c0268085051a259c07f8097809a49d483c4087809a1fcc04384191e91021e5bb804d08321fca03fc04d0351005603f809f20f21a8c1ea83cb0b0e002c29a80970a92005436682e5010e0fdc398815d0022085451686b705d208aa05bc415075101fe03f9079016e4214096907d03f214d49048169225e078c58b817103a202e40f0412d8b220f5429a920900fe41f40fc84ad0eee41e203fc12d0b220f641ea8535241207e40be825900fd05f62c883d907aa14d489788350c2a2224466817109ae078405c815c825b14d49048591067a0f641ea81f9001605f40b8812d111105f63a190da82e307e429a859107aa05c41ec912f241205f4256877682fb41e414183050d721d0c50e41718b220f641ea800b02ba05f483c837b02e105f62c883d50f8214d40b4920903f21fa43bb8b1706f61b541bb817f0e6612fc23c417183f20f9441a8615119a154c26b8a1d0d72335462a8ed703563b720b2c9db109201220aec04f04c6027c0aa8157809a259a05bc04d009e098c05b815512cd02de2c883d50a6a1f040b4884b03f2013c1318155009a0cf447892b1108e02da0aac04f038501fe4458776801b154c08a800d009a008c13181c312cd003608a8495001a01340058111030601fc0ab894d068101fe3cc877b022204140068115092610a40c1816502fa05540278495009a41fc03f86a320f2461c4fe83f903f20f3435786a5063e05720aac111020a1e6406d877b009e04542498495001a013436681551f7a05c4142417d81b6013c08a8493092a0034026819f02261b340aa8fbd02e30f2c0d383f520f10596257906b0b921a6a0b1c52904b905761a981e282ab49cc3bd8fbc801b154c08a84930f3249b40069097079227f419b4141921a057c38a412b8a5a152431885aa822f084c0ae40e38a7e14f42ef925c819f0e7c38040cba57e243a05dc269051d02de05d89fa814717ac29982a2813310246cf4089849e08e468b407184ce098c16d909480d70134042406586260572030c37d209d013e011811480731d4c84387b48053144c1c58926804700e42978089009a002c11180b700ca05042f2806b046e00540118041009d008e044806b046e02dc2978637009a088c032904f0016050401c85e50e7e4adc0308029004608d42e083e906ca00541cf809907a201c406580a31152038c48540cb819643145f98bff037a2fda065cc0f187a06f460d40a3a18a1574291812a81330e7c1ee83890226033c04c899d218a148c0aa4099819e237c6e38f570146310a030d1870139013e8c389551e8100e605b912d0112088c032904f009e13e401a852f009a002c0a085c107d20d940358237002a0e7c31b8215022e1bfc7b880611482032c04c80391031018627c816300c220241ba8289083227920b1cdc702c6026406790c51339058e6e3824f0472058c066404f816e14bc044804d0016088c0328141230e01ac11b8637022e1e640c183f5009e01041e88049048a237c46a903d0512032a027c4d3009d00e60158039099a2dd47b088d704d60ccc3b886ef02e205946f482791ad905c666c8cfd03be33c20b2c16504f22fb20b2d14917e5058e68a84351a2105560958c04828309fc1a6404f90aa013a095d0832159038e01e80a3a3d61c8437687451e6237e2032c0e300ca028c31b852f0bde459c107856b062e097a071c06509de028e03286370a5e17cc367820f0cfd0196032804d0c6e11fc2e78a1d0c52053444488f10d86189c163886a80e3220c862825480cb019405b806b046e0054026808900e2222411a836500160e7c7cd8835129a31d40f290c5087a24ca038c04d08fe18a446688891f7620d2032c04d00ca085400a808900d608dc0328fc507c218dc8a090dd09de408a032c015011201ac11b807107c2008c0718015011201ac11b807107c2019431b86770146247c29c40a3811202dc02680e309c219dc005852f0a96029c25a863708fe173c2f2842102e2073422f85fb041e028c7d086288147028c0c6407181c602dc2a58223011218dc2978b63224a17042dd84db0be601c40aa8f8905b61b4c18f40e380d608dc111801501120e641f340cb860600aa05bc4330a7e01ac1118fae812b00e4671406b8b7e025431b901d0a5e426c026800b011202dc0658a1501c601ac1c7834d125a14841c9825e81c7038c4a782ed04bd032e2978637213616fc00a804d00160224065925f00d611b40088f0507c2)))) (q (q (ReplayFast.packedGroup 6 0x30c08a8189097d030e08a84950312030c1a2811508fe15cc1a9833305460d0c26b86670fb21e8c3f140c3868a06243e08591002a04548718743032612441a983770666007c06280c310421c5426e84248187053411d831705ba030c0094189868a045401181890385068e33a867d0d9a03120c4c189009e092a0c4c05100aa16242c3867d20060cdc00a80e3069a154c8fc84c11542083c0a682410665030e10780c282fb12fc08a417780aa1ada0bac91b0a990596382815f19d1056e0ba80c11f2e1532084c41903b101462c8861b03120054027805108860422091c36709cd04260bb811a8203106425e81de81d31a440f440b18bc219a41ea807e812b3f140ad408d85fe02b4388406d80da04041df8c4480db0ee40804047811a011c3e687a7034602540cf806d0d86180c31281d5058e05b414082e702e1023602387cd034602540cf80b103ce123404640b1833e042436280470f9a1e4c0d180950c060ac4058847f09223cec312812103aa10dc09140b1833e01b40d180950009011e0d1809505621d940238f8f0211011e3a581a3012a067c0238281016203a40f38491024207541638b3b20b605943e5817101f71e8c0b640e9882604fa058c00500db122c0ea404785ce05c413482db04aa04740d18095033e1d2c07d819b0eae1d04158820f027e087c03681c103e207fc02381d518223ec4074828f050e083c10f813f0162104c36c416585ce0b74140821904a902560cf828905160a040848095033e0b9c0b887a702da075204ac28905020b6c12a82e702e2047409f826905620254107821e812b1d5c3a081c11e9e07fa01ec26b007a0252026c04d02f900a602681648017002c0144065809a01921fcc00b081504a6026812886b7002c1ad43eb809a11721f4c00b08410ed602683b4878701341e1414d809a053205bc04d016d0f6602691e0864b002c1924245809a0912018c00b0061042e026810a87ab002c3ed42b380160aca1e6c00b11b9030e02680c2877b002c4aa421b8016086a1a6c00b06990eee00586c8876f002c1dd43af8016146a1d4c04d09850af600582bc847f002c11f43a78016236a1d1c04d0d71039602680e4874301343144399809a237a1c9c04d12ed09c60268270871f01344d1438d809a1a8a1c2c00b07190e06005899086ff0134474437b809a22ca1bbc04d12d50dd6005859e86e301344a7436d801625321b3c00b12c10d4e02686148697013447d4345809a23c21a1c04d11990d0602685828667013441a431d8016230a18dc00b09d90c6600584b08627002c2ca4311809a0c72182c04d11110c0e00585f08603002c2db4133801604ca177c00b22010b5e02690d485a7013493a42c7809a472a15cc04d22ed0abe026903c8547013450e40a78016029a14dc00b09a90276026809c853301343ff4297809a1fea14ac04d13690a4e02687f4851f01344154287809a209a142c04d13a90a0e02689ca850301344ef427f809a273213cc04d13ad009e005802684d301344d8425f809a26ba12ec04d13e1096602689f284af01344cf4255809a27d2128c04d13d9093e00584b8849301344e14239809a260211bc04d1331088e02689b2843f01344e44215809a26ea109c04d136d07ee02689bc83f3013450341e9809a27da0f3c04d141d078e02689e083c301344d041df809a28220eec04d1409076602689b883ab013451441d3809a27ba0e8c04d127907360268a2a837b01344ff41b9809a276a0dac04d135506ae02689c0835301344e341a7809a26a20d1c04d13d5067e0268a36833301344c9418d809a26120bcc04d1329058e0268988829301345194147809a27a209fc04d146904f602689c4826b01344c74121809a28ba084c04d140103fe02689d88017013400540fd83be06d414940f584b6058a041c0831b4102666ca825b1ce9022640c8089013103c62bd807880072fec07a8c3101e230e41db8003183d03c607a8c31183e03f400183a121d230d2001c0f101ea30c4128827308a6000a07ec0f518622f741dc804f01fa30ec0cc9127000503f660f852d009e440c8978c3b00aa09444c18c3681eb03f402e8bdd03d6013c61d8003070a096c07a872081fb005461c40f58ae6000c5ee83bf1d0e30d407a8c3707920d1c0769099009e1e9207ac1e717ba04f407a845101e3013c61d40b58c860c8c05a407981fa046c084804d01fe2ddc03c8ba3025229fc4a9848101e22e7203cc10901fe2ddc79c875d0f7a1d8c3ac870d0f461d7c3c3804d01fa41e43518a0b0236103c36584c9128211fc2408b9d25b610748148a7f024204d458e80eb0bb604fc0a3911708b2155c03d8079060103fe0268a0b031e03f408d84ff031a0c840cf82b1173a29fc26581791746250407f879f16ca1c2c4b18b1d088205220bcc11b033e29fc26580fd06422e740268a0b021243cc2778b6515ae49dc2208b1d169a474c3a4921c821303f408d804d021205e40948b65174613240cf8b7705723e8423f848111163dd42d98b9c833f046c07e804d02522e8c264817916ca1904505818f09fe49ec0c682b11d6e2c72084c04d1416063c07e811b14fe04241908b9d033e2c742778963174603fc5b2419f823629fc075818d01fa13fc158811b14fe132c0268a0b031e083c56b844115fa051c05687090e160e6c3cf8b6523b2) (q (ReplayFast.packedGroup 6 0x1e54047838307ee088c2cd92b104f2180420f87f908ce0d240b583f300fe017c100408f823e12dc1a281571f3e127c13c841d069e11da02ac419050a0d140ab837f00221b0430e838900aa0f7426e84db07260a040b687a10f8e4ac4047827880ab055c1a2837f071202fc1a8848b00221874196833d067604cc1db8319070208a41c984b5083a0a040b685c70f421e1c22a405185d6014427080550c8a011480583dc811f18042e384830c41009e7588d47004e3112034c41103c1019e30e85f2808b40fc02780f102ea0044047804509be129c55f8395072e01a4085404581e205d40478f4d201a185c022806705ae3cfc0508f1701c5023e27086170136023a078d16b014a3e22071c09b03860dfa047c067011d03761fb854c81b70e8c15140c581e202e2061c1f70a9902e603c841903cd02c60248419046d02ae05680ab231902be0af83ab1ba902761e88122811f0ef404e405d80920f0c569401984b600aa00acbf9011e01745ed80af1842005405c8c2f122e30ac0588c2d00560da4228801880bb02bc02e8c208173023c617802b017202c40578c21002a30b41eb90910d4200140018bf9089606ba05ccbdb005630bc05880af184200546168bf906d23a1c61283c9068e309c21f80ec816302bc6108015185a0e943e48335184902be1968bf9070e3084047836904e6308461784530055029e13f84191629028e049809b077901fe2cb820280eb01d41748495014601fa009c01318e9028e2a685a9066d01fe1fc856880eb013c00884f280df0b1405c406380224b6202cc4911e8d0156008818080a300440db40458022479a020c60b038500fe160839a804f011431540198a4a3ca413b8fd48027079422980b48023004c08a84bf022a12440084013807e004402880190b0e162400983750a9a009c3388266807f004c0288587002216241ba80190a9a009c01f867d0082068c7be835523f20982020c03f0d9a00642a682bf03e100fe02880190a9a161c2c48011063601540098375004e1a3401f85a72502124c1dd403f8032004c1768599056215342d4855305460ccc1d083430d8617e407d8762804f19d433485a707d1006627780138022014400985870186009c1ab803f0a9a16a400c823e807f0044009803f0d061bfa01fc0510022004c0618587003216240138357014e0d6436783af022a11ac02a83ed220a0fc481f824f08e20dd40bb868d0b9a0c5406d8185026e003c0319236804f014400880130b120154061904f00fe1534367802705ca056c95940278022014400980c30b0e16241ba81150bbe1694249805100224a0400cc0130b0e16241ba805501860454247834f24e2013c2a692b105f205dc062903f00b2177c18a80270c6a0f34037846e8027030c0be834f07fd004600980110311004e00887c10032004408a80a30026125406282db033608643cc91e50d35006600881150cba125a009c54d0a5a004489783c112a1004601f80750d06045400c80b100a2162402a80110f3202bc00983150d6e479408885590c6a040c08283a7070a01043bb401380a200fc03a80190b1204543cc821b015e4aac02a868301620d9433e839f0a9a16a42c284c10766046c009831081630de41f2402787de0fc41ed40198f320062009c013044e00ac11e8d1119e641b45f24013804e004c11d836f1bde41b46174027848e094c1b78c1920da377a00cc051007e009c00c89fd079601061e98040804f00fc07185a500320d8403a80510b520ed43418589230e009c28a80dd074d0066028803f01c616a402a80750d06153435b85890d5e02c40088019232208ac21383a681c7045403a86710cfa01442c48242816301d4338867d007e01442c4858705d20b8c2a685a9209e012c4af83ae815f0ba417182d280eb00fc03a80af022901d6028815b0b12015405887d100ea4a6a057c497009e031201fc04f015e014402a80c3007e04540628496815f0ac406182e905da166402885870d06162419b855301c6093c11082e300aa004409580af0d9617e43ad874f054605840a381cd090e0c3a0b0c0150562030c4bc8263042e04c478781fc815f2e2c5c681bd17062e245a580af14e904ae06182e905da166402880c305d2153417182b100aa15cc00a83a109521eec2cb895080230044028812b048205840c481cf13f249743e08d13064a031413281fe839f0044095824100a2058492e87c10bd60bbc68941618c92013c0b0807511ce073c062804f0a9a3dd411483cb111601d4106878509510906008812b04821f041a689f90ac2344a120c12b00a2090408a80c306fa0e241ed424180a2161c095834d0d0619241318011051504ae00880510a5a09042eb80e306020e4413586310c720c7c095854d051f246c19b428b8b96060c257412b80a2004412085d704d619742c3804f041e04ac15b82ac84d70144008852d0482038c18085d7057a1f044fc8d12848314b4027801112d2090427f854906260c043e8912f0ac6231c08542418a5a0afc8e2858d0dfe15340f8d04f066d004602884db03e20044214804f0433098c0c441f180a2136c3e08f95022a028c0f8818883ff3dd42a8836683e3004402883cf0c0a136c3e084dd04c6099c11982f3062a1dea008c051079e136c92e8011003214b41c04189822a05f4061837d07fd05360c587468187) (ReplayFast.packedGroup 6 0xfd41e8807c805f015c0168001038600bc0bd8053053d00be0168057062a1b4400081c3020e008415c891b005e172c031402f80ae0c5401686d10002070c08380210022152401780df0c5e06142e28041234a022a017c30302fe014c78e822f045a01941ec85a10061005e087804b20fe005c883810c805b0084209841502910086035802f025200842a681f7018a04e4008804f0136020c01f800105c200b404480151bda00ac748804301ea1fac742871902d24252044c02f027201ac09480c5009e004404d8001007e0b8401680210a9a07dc0448c571c12010c83884f705510226017813900d604a4062804f0022026c000803f05c200b4041808917de03d439d8c4c811314a4008907104f633f2016c0830022026c6038d7119da3754021802d087e1cec6e440218da2008493d8129018a0004008927701364234044407581061e6431a402f80d6004404a804f00ea083c27f83b50126031410e835f000200bc0508371038649dc115402f876a00bc19b40a1800200444388323013b094c0f24093876a0044049821d01360002049c2b1096a01e405c81090d76166c2d887b70f7a417c04982db013a0002049c0b900f2181c049409d8bb6045a03ac04f007e01ac04e854d009e020c03a82f30fde08940dd895080eb01d408a409d8a9a013c00081c3223e0a3a04dc0af1b3e0064748409580d6004402782b3018a025427f81510fbe3aa204ac0c500f20ac404d820f0212166c04e80950fbe00446e88c531c0a3a3477880430a5242dc066409d8172031403c83630f2210640ef409b80f2031400882f305ee08d404d83631ba2314c7028ef1008614a420c8bfc813701447e6409388320942041c26303860002028c38d07120cda01dc05102a6052c81f8001142a01040e187e1076600ec04180931fbe0cca049c00100a2054c50a804103861f841d9803b054a046c81f841904e1020e2c880f3015d00ee50a805102a6010400081c30fc20ecc0a5903f032e00ec16b8591075203b478b8513129500ee02883170002070c0208197207e01440a98a150fc20ecc01580830136024c14d814f01ee08c4068839f013200ec09c809d0a3e03bc19c409d8126026c28e86af0d52065c02080010386049c07b8231063a083c1ec838b002215c2041c11b022e0004116832b0c6a23cc3e08083062e096c2608d751b3e08242bd82ca80a340fc4688050811f431444890c520e2128203fc41903a101f61d9811680c7050408b404180be015c16d800105be0b7419092770336003408b8183009e01041b88063045e3e5442784e70765018e00088570b96050202fc115142a1e640cd811100ae0b740c191e500be0b6c000870105be0044105804103860a8478e80df041e0c5c26281410a0a0b44924809d02260e641528a4080bf015c16d82df0be5015e027803e80a317cc01fc24b006f099c000403588322a6a00dc7a10f1e16741a483f507e602a435582fc80030914000854d014e01440ab834500be413c9388b3906922cd4231811a800301440dc8001081e2c92000c0350e56083c02881b9031e000437f819b167e006c307811a8037006c05186dc80371e7c385879d03722be40568a5905b200fc02b8b0b0ef6006a01ac00109fd00a60228fd8800301441a28037027200a40dc818b00020c5c158820f15f20bfc056837f02ae00d459c8057023e1ad4384870b0dc22c2c3ca879f05be2cfc8e68063080d00d609c802903720ac400883890236132c03e82f5167e181420e92b1166a10a4240884f0616250401a81670f420d24925407d87123f5c0ca84db220a04bc17c90c680bf3f441bf403780a206e40008a59207e2cfc15882dd161619042078b25006e0d141078af900be2ce425d8125209607bc3aa87a30eb2101c7b5815700c711fc20e84611efe2cd202fc1b91666046c1e3835b0e5500de0c78051037100061588001006d015e0148a5922ba2ce201bc0a720761d8c386854d00a20dfc1a2839303723f4448c8b3880030ac4053903b0ec61e8c02b872b006e0bc45bf86cb032213d4000837f068a2cfc03e84bb167100de01b805786d6154c09440558c82047417d805504ea09bc0b7920c80ab190417d869f00aa1d5c136906880ab061c193405182ae00042a9872a80171f0c19840018832055c1bf86c10c3a0a14245805501fe12dc000832d0676014414085c7001609e4300841f08aa1e243e5833080170d140ab837f069e002c1ba8bd080a3055c1bf833b065a187401b8345050a0e4c0b6879d0f2a023c1c183f70446055c1a8874f096e122c00882450a9a1b3c02880572096034c141405783160ac409d868b0b9e116a028d06105621bfa01bc34506fe0044028804501b9000620c805f00fe000402282808003000420c82850c3a007a000c07f0706017c09c841900aa03fc142848b06f60e3c1bf801105320a5c360861d0142018c2f982810c7e171c05f85ad0af615dc2ba803717aa32fc3d585fd000100de01b8f6100ae1dc205fc63f096e3b3c32f843d0fb21d6424e40a180fe017c20c828500aa03fc25b837f002218741e88245008a17cc140857b102901fe02f8419050a015407f84b7068a0dfc008861d07ee0f7411184e10b360914140857b0c7e171c45f405f88320a1402a80ff096e122c1bd8345071e055c1c9816d03161e843ce878f0e72))) (q (q (ReplayFast.packedGroup 6 0x9c0078019007a0ac410b8bdf1d0e30fc8848c15002a076a00cc15f00324bba01acc61229232ca015c03906d2057c008802b0136096c04c8ca903d60f1401a81c7009500d61e281eb02b200d447a8714809300cc8594039802200e200ac0e103661c7c3a687210dee1c643be801517962f7c6228c47182a16bc2d680fd01ae072484580ab0cb2061c83482c900aa1d44148861f0fb900e61c683e7073e00f407081b30e421dbc01c876b07c24afc01dcbeb0afa20b201cc3e1221231d4217403382e60aac1ce403185a646fc48d401380260082014c20f003d0096107800280431054010401f8016066c27780d323ca013c03a400b8aa6002c00980488017002c01280290832010402c864700620b6c16e8001003e0cba018c647034e1b7401d832f1eee06d2014c05900220d94007857b009e01fc0028e0318a23bbc02190731b99009602c80110052003c79b802508320484243819e804b010420c80470f69002e005802500531064134402580b200440078f37004a00a42438419008e00e2014c419033d009620c81208017002c009841904ad002e001800b0027003c08a400ba3ca0164014832f1f36060c00584b5113a0db4964400b913e1b1c2cd8025031e004c32380330ba641ec00540258d8e166c01280310f3900ce072825e80531b1c2068029022900c620c82af01ca41ea014c11d058a13440c582ff08fe1f8c7d2879d0f3e1e9c3a7870b20d23ff40a180d50066464c07c86e1011a02cc14981a4800715340588031000600a2018c61d0aa60032014cb03083200a2001c029000600c420c8b04806300c42778000806300a401884f900b900c601486ff01a60ac43c091bd08322bea014c1a90006087c01887810002122c0298213051a017c11c9131096e00a4124405f891648f2029c2370002034c14a82bb237a40fc11c40318006087c277854c80070044001813d035208dc2bd854d00c2018c018801705ce3a94161829500be1ed2018c13d0af6195c11c818b05b210340ce84c70e8e014c2098215052a09242e781d905b63f3c13e803080c7000c0d482370a9a018409e857b0cae004400085d505aa018c0a6823880c7005c9084061891a121c0ec80590355017620c8a4c800715340588419082a01e4001811480a7101420c81fa807f027c01f8114809b007402e804d221205d2025c165000900fe0118531007e020c025920100a625441d8854c80a70a740434051803a0172026c365003a15341fb83c280971874006842e808b003c0308304806b0d74126401d8012153200dc19b06ca2d82009c18f04bd003e001800f03261dec24a80130da6153400d90490022013c7cd87990106170c31180db03ea0db405a40138026003e001854d00364124007401b800615341be904f0036004c007401b809e000c2a6837d209e1254369801b001f003c1a1401b9f3600fc04182e1025a000400e836d03e9000e00180d300ae0b6c8968001062e01040e18001025a0072001c04f000613bc0cd91e500e9000e248801708fe1254359801b00062a6c09f811b16e601ec16083de8007124424a801b0d660d9423f803508320a1c0cf812104aa07540b68601058204743d092ad1f621e3c03b808101ce464c8f280f9008e11a40488002806b005c01a401b802e11fc00d804506961064264818d02f204d432082c30ba6180406440458af60b640c58419033a1d1c0e985d304b1006e08d84c9008a1f8c3cf87bd00360524037825c80371f8c3cf870b03160b6403d840f12323e8c4bc8b6716e22dbc1c491e500362d12022ca6b1532066432082c3078d00d601a81708063004427380310db5007e075801e80774454018cfc52581009e070809b218a009c7394017841e005c018801110fe065c06c403185ce0b740188317032e049c0aa8000806300c41738001002e0076008801c80630b9c009912d0026019c0064017809e0ca401d401389f201141fb81f50022011427083dd142a0f8a007c01308fe3eec00783a080270ccc007c54d00c20026004800f001a187402791c512420a3a004c04f001a18748e292c70012020c01f80170061003e008804f001e0004009801d90e2027405a4013801e0004027800d0c3a471496380130386005e103829d017a075a009c24b0001003e0278267001a18740078013244e2542009c20f002221c4027800d0c3a4714004808b0026005c201400f801a18748e28207040a013c9638083237e44240eb800f003a08cc00b83fb24da00441f0842c8013083c004402d85d20002004c02103d201e420281dd1236030401682cd059e0ad40b180b904a203c40e58008805b01e401681e9001a18740428f39080a077448d81bf0eba1ef439a81f3071a3f4402581df20a202e2016c0c501d200b40f6838d0097003430e8085061a1d8c3d1804b009a029404b404d802201cc006861d010a0c343b187a300960f8c2cc805300f20144080804c80a701e400684190f7207e2025c00d096a13842cc87b907d500b61c6833701d2031448d83f71fa203c401081df08ae058a010c41900f10036006802d0a9a013c0108207010649dc153856902290086006854d004200c648d82b8805f0b6c000400d80ae0c54016800d009e00b493b8057010600b4017927b05b60c543688021002201c4032919302fe082c34d85c30e3a083c0458aa10e02) (ReplayFast.packedGroup 4 0x7c2174007822a030c003803d06fa00d4182403d800e10ba004c01d002a006401582110015000e0048002803f07dc00f403b83ee057201cc2350c6900d68278002800300046bc4033800235ba018c00117e900ae0008db6804f00046d940238002300a00ec0011ae100660008c06802b00046e6400b9baa0006000804f0105001e007801c800300fc02b8115004604540088007002a000400580410032003c00680170c3a1c041b892c7073e4a5c1184019800e3c8c7ab86f30261002e2a6804500f200740348f56800300640008007002a03840138041041e0b9c17490870e02002c1cf808f085d009e0138051001e0c12013c0310a99005600a8007004e0104015803300020dcc1b44033846a0b9c067827280571cec1b98bea804f0d940264015800e0064000836501c200f40d980150e3e0074004800d002e1d3418482db0c3a0dc484392c7023202ec4a1401586ca10ba003c011000e00ac1b2801500660124791836902be026c0f5833f190500562958365007a003c0d88f231eae1c843b78015019600ea00ac3ad088a0712003c011022a038401e801903661c84376802b06ca06841be8015194e01b48848035035a031c949805b1d62001c048401580560df4070803d003206cc39086ed06ca009c00a81ad00690056015836506fa)) (q (ReplayFast.packedGroup 3 0x94200dc035028a000200cc007006a003400780010512066c3bd80158826078a009c413017100460038035001a003c000828923ca02dc0f1400f8042002e01480068013000401a800d0baa15ec008804f001500060038011004a00fc027802d006a00040078009003e003424680c4801f000401a80110066008c0218013007e009c00a83070045000600380350022013c016803f004a11fc00b800f001a187400d8057005e006401d825d027e06640e0873d068200c420d80008033001c30e802d01c24794023857b003a00ac00580190086174c869401b800e003430e8419003601e2016c007005a00da01ac007004a) (ReplayFast.packedGroup 2 0x58007006a002403c800d001e0004246800300260012001c007006a00340048079091a1874001800f0002005c0cc819b00223e1c09f86ff01a600ec12e877b0f32051c01c801a80270a248f281468013001c01a8001001a1874001800f0012004c00c819b0dfe034c01d877b0f3200e400a801b0826))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24411 : (runProg 6 (evenMask 217) (s24411,get4 s24411 0) p24411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h74 h76 h84 h86 h88 h104 h106 h116 h120
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24411 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3998,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1153 u24 24),Z4858,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z6758 u68 68) u82 82),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z3024 63),(R Z7387 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z264,(R (R Z4303 u86 86) u120 120),Z264,Z264⟩,⟨(R (R Z1389 u83 83) u92 92),Z5156,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u48 Z2243 48),(R Z6916 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3220,(R Z7665 u92 92),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5493 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R Z7069 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3413⟩,⟨⟨(R u79 Z752 79),Z4753,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5723,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2773,(R Z7198 u82 82),Z2773,Z2773⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4040 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1265,(R Z4883 u106 106),Z1265,Z1265⟩,⟨Z2107,(R (R Z6819 u68 68) u92 92),Z2107,Z2107⟩,⟨(R Z3092 u52 52),Z7435,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R Z296 u86 86),Z4348,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1480,(R Z5328 u86 86),Z1480,Z1480⟩,⟨(R Z2318 u47 47),(R Z6971 u92 92),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3248 127),Z7719,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4560,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5551,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),(R (R Z7110 u74 74) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4789 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1925 40),(R Z5786 u120 120),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2846 127),(R (R Z7237 u82 82) u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3760⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z4146,(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1295,(R Z5078 u86 86),Z1295,Z1295⟩,⟨Z2147,(R Z6842 u68 68),Z2147,Z2147⟩,⟨(R u63 Z3128 63),(R Z7574 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4402,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1508,(R (R Z5356 u86 86) u106 106),Z1508,Z1508⟩,⟨Z2355,Z7007,Z2355,Z2355⟩,⟨(R u63 Z3269 63),Z7757,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z693,Z4620,Z693,Z693⟩,⟨(R Z1760 u106 106),Z5586,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z7131 u74 74),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3543⟩,⟨⟨Z1025,Z4807,Z1025,Z1025⟩,⟨Z1941,(R (R Z5850 u106 106) u120 120),Z1941,Z1941⟩,⟨(R u113 Z2947 113),(R Z7268 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4262 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5120 u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2193,(R Z6891 u74 74),Z2193,Z2193⟩,⟨Z3199,(R Z7638 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z450 65),(R Z4458 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1532,(R (R Z5387 u86 86) u120 120),Z1532,Z1532⟩,⟨Z2394,(R (R Z7042 u74 74) u82 82),Z2394,Z2394⟩,⟨Z3325,Z7833,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4676,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1815,(R Z5660 u120 120),Z1815,Z1815⟩,⟨(R u113 Z2731 113),(R Z7168 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3617⟩,⟨⟨Z1084,Z4828,Z1084,Z1084⟩,⟨(R Z1973 u104 104),(R Z6729 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2992,(R Z7321 u83 83),Z2992,Z2992⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4008,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1165 88),Z4863,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2040 40),(R (R Z6763 u68 68) u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3045 127),(R Z7397 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z271,(R Z4310 u86 86),Z271,Z271⟩,⟨Z1398,Z5164,Z1398,Z1398⟩,⟨(R u48 Z2253 48),Z6933,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3224,(R Z7680 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4510,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1606,Z5521,Z1606,Z1606⟩,⟨(R u113 Z2529 113),(R Z7080 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3451⟩,⟨⟨(R u15 Z761 15),Z4758,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1899,(R Z5740 u120 120),Z1899,Z1899⟩,⟨Z2796,(R Z7216 u82 82),Z2796,Z2796⟩,Z3713⟩⟩,⟨⟨⟨Z35,Z4046,Z35,Z35⟩,⟨Z1277,(R Z4888 u106 106),Z1277,Z1277⟩,⟨(R Z2133 u106 106),(R (R Z6824 u68 68) u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3096 u52 52),Z7442,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z300,(R Z4360 u120 120),Z300,Z300⟩,⟨Z1495,(R (R Z5333 u86 86) u106 106),Z1495,Z1495⟩,⟨Z2339,(R Z6981 u92 92),Z2339,Z2339⟩,⟨(R u127 Z3253 127),Z7728,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4578 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5558,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),(R (R Z7116 u74 74) u92 92),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4793 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1929,(R Z5797 u106 106),Z1929,Z1929⟩,⟨(R u127 Z2852 127),(R Z7246 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4162 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1299,(R Z5086 u86 86),Z1299,Z1299⟩,⟨Z2151,(R Z6855 u68 68),Z2151,Z2151⟩,⟨(R u127 Z3153 127),Z7586,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4416,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1512,(R Z5364 u86 86),Z1512,Z1512⟩,⟨(R u48 Z2360 48),Z7023,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3273 63),Z7762,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z697,(R Z4638 u120 120),Z697,Z697⟩,⟨Z1765,(R Z5601 u106 106),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z7136 u74 74),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,Z3578⟩,⟨⟨Z1048,Z4812,Z1048,Z1048⟩,⟨Z1955,(R Z5872 u120 120),Z1955,Z1955⟩,⟨(R u113 Z2956 113),(R Z7281 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4274 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R Z5131 u106 106),Z1341,Z1341⟩,⟨(R Z2214 u47 47),(R Z6899 u74 74),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3208,(R Z7643 u92 92),Z3208,Z3208⟩⟩,⟨⟨Z477,Z4468,Z477,Z477⟩,⟨Z1539,(R (R (R Z5400 u86 86) u106 106) u120 120),Z1539,Z1539⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z7048 u74 74) u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3352,Z7842,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),Z4692,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1820,(R Z5684 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2739 113),(R (R Z7177 u82 82) u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3632⟩,⟨⟨Z1094,(R Z4835 u120 120),Z1094,Z1094⟩,⟨Z1977,(R (R Z6737 u68 68) u74 74),Z1977,Z1977⟩,⟨Z3004,(R (R Z7334 u83 83) u92 92),Z3004,Z3004⟩,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4868,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z2046 40),(R (R Z6781 u68 68) u92 92),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3056 127),(R Z7423 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z277,Z4322,Z277,Z277⟩,⟨(R Z1416 u20 20),(R Z5176 u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u76 Z2277 76),Z6937,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3228,(R Z7687 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R (R u76 (R (R Z612 u68 68) u74 74) 76) u92 92),Z4524,(R (R u76 (R (R Z612 u68 68) u74 74) 76) u92 92),(R (R u76 (R (R Z612 u68 68) u74 74) 76) u92 92)⟩,⟨(R Z1630 u24 24),Z5533,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),(R Z7097 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4763,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1906,(R Z5758 u120 120),Z1906,Z1906⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z7226 u82 82),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4128 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1286,Z4897,Z1286,Z1286⟩,⟨Z2139,(R Z6829 u68 68),Z2139,Z2139⟩,⟨(R u116 Z3105 116),Z7459,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u15 Z314 15),Z4370,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1500,(R Z5341 u86 86),Z1500,Z1500⟩,⟨Z2345,Z6991,Z2345,Z2345⟩,⟨(R u127 Z3259 127),Z7739,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4590,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1730,(R (R Z5569 u106 106) u120 120),Z1730,Z1730⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z7120 u74 74),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3524⟩,⟨⟨(R Z887 u20 20),(R Z4798 u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1933,(R Z5814 u120 120),Z1933,Z1933⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7251 u82 82),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4172,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1303,Z5104,Z1303,Z1303⟩,⟨Z2155,(R Z6876 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3164 127),Z7604,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z406,Z4426,Z406,Z406⟩,⟨Z1516,(R Z5372 u86 86),Z1516,Z1516⟩,⟨(R u48 Z2364 48),Z7030,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3297 127),Z7783,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z712,(R Z4652 u106 106),Z712,Z712⟩,⟨Z1797,(R Z5633 u106 106),Z1797,Z1797⟩,⟨(R u116 (R u84 Z2689 84) 116),(R Z7151 u74 74),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,Z3591⟩,⟨⟨(R Z1070 u86 86),Z4817,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1959,Z6518,Z1959,Z1959⟩,⟨Z2976,(R Z7288 u82 82),Z2976,Z2976⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4286 u86 86) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1349,Z5139,Z1349,Z1349⟩,⟨Z2224,(R (R Z6905 u82 82) u92 92),Z2224,Z2224⟩,⟨Z3212,(R Z7648 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R Z482 u12 12),Z4478,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1548 u86 86),(R Z5406 u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z7053 u74 74) u83 83),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3372,Z7851,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z742 79),Z4706,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1829 40),(R Z5699 u120 120),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2750,(R (R Z7186 u82 82) u83 83),Z2750,Z2750⟩,Z3641⟩,⟨⟨(R Z1098 u24 24),(R Z4846 u120 120),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2022,(R (R Z6747 u68 68) u74 74),Z2022,Z2022⟩,⟨Z3013,(R Z7343 u83 83),Z3013,Z3013⟩,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1236,(R Z4876 u106 106),Z1236,Z1236⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z6806 u68 68) u92 92),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z3063 127),(R Z7430 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z288,Z4338,Z288,Z288⟩,⟨Z1470,(R Z5190 u120 120),Z1470,Z1470⟩,⟨Z2295,Z6944,Z2295,Z2295⟩,⟨(R u63 Z3234 63),Z7695,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u92 92),(R Z4542 u120 120),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u92 92),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u92 92)⟩,⟨(R Z1655 u92 92),Z5541,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2537 113),(R Z7106 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3488⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4784 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1920,(R (R Z5771 u106 106) u120 120),Z1920,Z1920⟩,⟨(R u63 Z2814 63),(R (R Z7230 u82 82) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4136,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1290,(R Z5074 u86 86),Z1290,Z1290⟩,⟨Z2143,(R Z6837 u68 68),Z2143,Z2143⟩,⟨(R u116 Z3114 116),Z7488,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z340 79),Z4388,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1504,(R (R Z5349 u86 86) u120 120),Z1504,Z1504⟩,⟨(R u48 Z2350 48),Z6996,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3265 63),Z7746,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4604,Z671,Z671⟩,⟨Z1737,(R Z5578 u120 120),Z1737,Z1737⟩,⟨Z2594,(R Z7126 u74 74),Z2594,Z2594⟩,Z3536⟩,⟨⟨(R Z938 u20 20),Z4803,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z1937 40),(R Z5836 u120 120),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u49 Z2932 49),(R Z7256 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4188,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1307,(R Z5112 u120 120),Z1307,Z1307⟩,⟨Z2161,(R (R Z6884 u74 74) u82 82),Z2161,Z2161⟩,⟨Z3182,Z7626,Z3182,Z3182⟩⟩,⟨⟨(R u1 Z426 1),(R Z4442 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1520,(R Z5381 u86 86),Z1520,Z1520⟩,⟨Z2368,(R (R (R Z7037 u74 74) u82 82) u83 83),Z2368,Z2368⟩,⟨Z3319,Z7807,Z3319,Z3319⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4664 u106 106) u120 120),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1809,(R Z5650 u120 120),Z1809,Z1809⟩,⟨(R u49 Z2706 49),(R Z7162 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3613⟩,⟨⟨Z1075,Z4821,Z1075,Z1075⟩,⟨Z1969,(R Z6716 u68 68),Z1969,Z1969⟩,⟨Z2981,(R (R Z7295 u83 83) u92 92),Z2981,Z2981⟩,Z3878⟩⟩,⟨⟨⟨Z258,(R Z4294 u86 86),Z258,Z258⟩,⟨Z1356,Z5147,Z1356,Z1356⟩,⟨Z2238,(R Z6911 u82 82),Z2238,Z2238⟩,⟨Z3216,(R Z7658 u92 92),Z3216,Z3216⟩⟩,⟨⟨Z512,(R Z4486 u106 106),Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5428 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),(R (R Z7058 u74 74) u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3380⟩,⟨⟨(R u79 Z746 79),(R Z4726 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1846,Z5716,Z1846,Z1846⟩,⟨Z2767,(R Z7192 u82 82),Z2767,Z2767⟩,Z3651⟩,⟨⟨Z1141,Z4850,Z1141,Z1141⟩,⟨(R Z2028 u104 104),(R (R (R Z6752 u68 68) u82 82) u92 92),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3017 u106 106),(R Z7353 u83 83),(R Z3017 u106 106),(R Z3017 u106 106)⟩,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4002,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1154 u24 24),Z4859,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2036 40),(R (R Z6759 u68 68) u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3025 63),(R Z7390 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z267,(R (R Z4304 u86 86) u120 120),Z267,Z267⟩,⟨(R Z1390 u92 92),(R Z5158 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2245,(R (R Z6920 u83 83) u92 92),Z2245,Z2245⟩,⟨Z3221,(R Z7674 u92 92),Z3221,Z3221⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4502 u120 120),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5506 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z7070 u74 74) u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩,⟨⟨(R u79 Z753 79),Z4754,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1871,(R Z5729 u120 120),Z1871,Z1871⟩,⟨Z2776,(R Z7200 u82 82),Z2776,Z2776⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1267,(R Z4884 u106 106),Z1267,Z1267⟩,⟨Z2109,(R (R Z6820 u68 68) u92 92),Z2109,Z2109⟩,⟨(R Z3093 u52 52),Z7438,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z297 u86 86),Z4350,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1482,(R Z5329 u86 86),Z1482,Z1482⟩,⟨(R Z2319 u47 47),(R Z6972 u92 92),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3249 127),Z7722,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4564 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5552 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z7112 u74 74) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4790 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1926 40),(R Z5787 u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2847 127),(R Z7238 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4154,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1296,(R Z5079 u86 86),Z1296,Z1296⟩,⟨Z2148,(R Z6844 u68 68),Z2148,Z2148⟩,⟨(R u63 Z3140 63),(R Z7576 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,Z4404,Z349,Z349⟩,⟨Z1509,(R (R Z5360 u86 86) u120 120),Z1509,Z1509⟩,⟨Z2357,Z7012,Z2357,Z2357⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7758,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z694,(R Z4624 u106 106),Z694,Z694⟩,⟨Z1761,Z5593,Z1761,Z1761⟩,⟨(R u113 Z2632 113),(R Z7132 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3553⟩,⟨⟨Z1026,Z4808,Z1026,Z1026⟩,⟨Z1942,(R (R Z5851 u106 106) u120 120),Z1942,Z1942⟩,⟨(R u113 Z2952 113),(R Z7270 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4266 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u92 92),Z5122,(R (R (R Z1338 u74 74) u82 82) u92 92),(R (R (R Z1338 u74 74) u82 82) u92 92)⟩,⟨(R Z2210 u47 47),(R Z6893 u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3200,(R Z7639 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z452 65),(R Z4460 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1533,(R Z5389 u86 86),Z1533,Z1533⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z7043 u74 74) u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3326,Z7835,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),(R Z4684 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,Z5661,Z1817,Z1817⟩,⟨(R u113 Z2732 113),(R Z7169 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3618⟩,⟨⟨Z1085,Z4829,Z1085,Z1085⟩,⟨(R Z1974 u104 104),(R (R (R Z6731 u68 68) u74 74) u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2995,(R Z7331 u83 83),Z2995,Z2995⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4010,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1171,(R Z4865 u120 120),Z1171,Z1171⟩,⟨(R u48 (R u40 Z2041 40) 48),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3049 127),(R Z7411 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z272,Z4314,Z272,Z272⟩,⟨Z1401,(R Z5169 u120 120),Z1401,Z1401⟩,⟨(R u48 Z2254 48),(R Z6934 u92 92),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3225,(R Z7681 u92 92),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z550 79),Z4512,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R Z5529 u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),(R Z7081 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3452⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4760,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1900,(R Z5744 u120 120),Z1900,Z1900⟩,⟨(R Z2800 u120 120),(R Z7217 u82 82),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4047,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1282,(R Z4891 u120 120),Z1282,Z1282⟩,⟨(R Z2134 u106 106),(R (R Z6825 u68 68) u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3097 u52 52),Z7443,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z302 15),Z4362,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1496,(R (R Z5337 u86 86) u120 120),Z1496,Z1496⟩,⟨Z2342,Z6987,Z2342,Z2342⟩,⟨(R u127 Z3254 127),Z7729,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4580 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5563 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),(R (R Z7117 u74 74) u92 92),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4794 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1930,(R (R Z5799 u106 106) u120 120),Z1930,Z1930⟩,⟨(R Z2855 u120 120),(R Z7247 u82 82),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4164 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1300,(R Z5087 u86 86),Z1300,Z1300⟩,⟨Z2152,(R Z6870 u68 68),Z2152,Z2152⟩,⟨(R u127 Z3154 127),Z7587,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4418,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1513,(R (R Z5366 u86 86) u106 106),Z1513,Z1513⟩,⟨(R u48 Z2361 48),Z7026,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7764,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z705,(R Z4640 u120 120),Z705,Z705⟩,⟨Z1788,(R Z5605 u120 120),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2683 84) 116),(R Z7144 u74 74),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,Z3579⟩,⟨⟨Z1063,Z4814,Z1063,Z1063⟩,⟨Z1956,(R Z5989 u68 68),Z1956,Z1956⟩,⟨(R u113 Z2958 113),(R Z7282 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4276 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R Z5135 u120 120),Z1343,Z1343⟩,⟨Z2217,(R Z6900 u74 74),Z2217,Z2217⟩,⟨Z3209,(R Z7644 u92 92),Z3209,Z3209⟩⟩,⟨⟨Z478,Z4470,Z478,Z478⟩,⟨Z1542,(R (R Z5401 u86 86) u106 106),Z1542,Z1542⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7049 u74 74) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,Z7844,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z735 15),(R Z4698 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1822,(R (R Z5690 u106 106) u120 120),Z1822,Z1822⟩,⟨(R u113 Z2743 113),(R (R Z7178 u82 82) u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3633⟩,⟨⟨Z1095,Z4837,Z1095,Z1095⟩,⟨(R u40 Z1978 40),(R (R Z6738 u68 68) u74 74),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3006,(R (R Z7338 u83 83) u92 92),Z3006,Z3006⟩,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4869 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6782 u68 68),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3057 127),(R Z7424 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z282,Z4326,Z282,Z282⟩,⟨Z1447,(R Z5177 u106 106),Z1447,Z1447⟩,⟨(R u76 Z2278 76),Z6940,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3229,Z7688,Z3229,Z3229⟩⟩,⟨⟨(R u76 (R (R Z613 u68 68) u74 74) 76),(R Z4526 u106 106),(R u76 (R (R Z613 u68 68) u74 74) 76),(R u76 (R (R Z613 u68 68) u74 74) 76)⟩,⟨(R Z1631 u24 24),(R Z5535 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),(R Z7098 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3462⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4765 u120 120),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1911,(R Z5765 u120 120),Z1911,Z1911⟩,⟨(R Z2804 u86 86),(R (R Z7227 u82 82) u92 92),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4130,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1287,(R Z4901 u120 120),Z1287,Z1287⟩,⟨Z2140,(R Z6830 u68 68),Z2140,Z2140⟩,⟨(R u116 Z3108 116),Z7481,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z317 15),Z4374,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1501,(R Z5342 u86 86),Z1501,Z1501⟩,⟨Z2347,Z6992,Z2347,Z2347⟩,⟨(R u127 Z3260 127),Z7740,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4592,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1734,(R Z5570 u106 106),Z1734,Z1734⟩,⟨(R u113 Z2572 113),(R Z7122 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3527⟩,⟨⟨(R Z888 u20 20),Z4799,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1934,(R Z5818 u106 106),Z1934,Z1934⟩,⟨Z2912,(R Z7252 u82 82),Z2912,Z2912⟩,Z3823⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4178 u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1304,Z5105,Z1304,Z1304⟩,⟨Z2156,(R Z6879 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3165 127),Z7610,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4434,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1517,(R Z5374 u86 86),Z1517,Z1517⟩,⟨Z2365,Z7032,Z2365,Z2365⟩,⟨(R (R Z3316 u112 112) u120 120),Z7786,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨Z717,(R Z4654 u106 106),Z717,Z717⟩,⟨Z1798,(R (R Z5635 u106 106) u120 120),Z1798,Z1798⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z7158 u74 74),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,Z3594⟩,⟨⟨(R Z1071 u86 86),Z4818,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1960,Z6520,Z1960,Z1960⟩,⟨Z2977,(R Z7289 u82 82),Z2977,Z2977⟩,Z3873⟩⟩,⟨⟨⟨Z247,(R (R Z4288 u86 86) u106 106),Z247,Z247⟩,⟨Z1350,(R Z5141 u106 106),Z1350,Z1350⟩,⟨Z2235,(R Z6906 u82 82),Z2235,Z2235⟩,⟨Z3213,(R Z7650 u92 92),Z3213,Z3213⟩⟩,⟨⟨(R Z483 u12 12),Z4480,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1550 u86 86),(R (R Z5409 u86 86) u120 120),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R (R Z7055 u74 74) u83 83),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3373⟩,⟨⟨(R u79 Z743 79),Z4708,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1831 40),(R Z5706 u120 120),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2753,(R Z7189 u82 82),Z2753,Z2753⟩,Z3642⟩,⟨⟨(R Z1100 u24 24),Z4847,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R Z2024 u104 104),(R (R (R Z6748 u68 68) u82 82) u83 83),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3014 u106 106),(R Z7347 u83 83),(R Z3014 u106 106),(R Z3014 u106 106)⟩,(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1247,(R Z4880 u120 120),Z1247,Z1247⟩,⟨(R u40 Z2053 40),(R Z6808 u68 68),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3068,(R Z7432 u92 92),Z3068,Z3068⟩⟩,⟨⟨Z291,Z4340,Z291,Z291⟩,⟨Z1471,(R Z5191 u120 120),Z1471,Z1471⟩,⟨Z2300,Z6945,Z2300,Z2300⟩,⟨(R u63 Z3237 63),Z7696,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R Z4544 u120 120),Z618,Z618⟩,⟨Z1659,(R Z5544 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R (R Z7107 u74 74) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3489⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4785 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1922,(R Z5773 u106 106),Z1922,Z1922⟩,⟨(R u63 Z2815 63),(R (R Z7233 u82 82) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1291,(R Z5075 u86 86),Z1291,Z1291⟩,⟨Z2144,(R Z6838 u68 68),Z2144,Z2144⟩,⟨(R Z3120 u92 92),(R Z7567 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4394 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1505,(R Z5350 u86 86),Z1505,Z1505⟩,⟨(R u48 Z2351 48),Z6997,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3266 63),Z7747,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,(R Z4610 u120 120),Z688,Z688⟩,⟨Z1750,Z5579,Z1750,Z1750⟩,⟨(R u49 Z2610 49),(R Z7127 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3538⟩,⟨⟨(R Z940 u20 20),Z4804,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1938 40),(R (R Z5840 u106 106) u120 120),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u113 Z2940 113),(R Z7261 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4254 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1308,Z5113,Z1308,Z1308⟩,⟨Z2162,(R Z6886 u74 74),Z2162,Z2162⟩,⟨Z3194,Z7629,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z446 65),(R Z4444 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1527,(R Z5382 u86 86),Z1527,Z1527⟩,⟨Z2382,(R (R Z7038 u74 74) u82 82),Z2382,Z2382⟩,⟨Z3320,Z7813,Z3320,Z3320⟩⟩,⟨⟨Z721,(R Z4666 u106 106),Z721,Z721⟩,⟨Z1812,Z5654,Z1812,Z1812⟩,⟨(R u49 Z2707 49),(R Z7163 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3614⟩,⟨⟨Z1081,(R Z4823 u120 120),Z1081,Z1081⟩,⟨Z1970,(R (R Z6719 u68 68) u92 92),Z1970,Z1970⟩,⟨Z2984,(R Z7296 u83 83),Z2984,Z2984⟩,Z3879⟩⟩,⟨⟨⟨Z261,(R Z4296 u86 86),Z261,Z261⟩,⟨Z1364,(R Z5150 u106 106),Z1364,Z1364⟩,⟨Z2240,(R Z6912 u82 82),Z2240,Z2240⟩,⟨Z3217,(R Z7659 u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z524 15),(R Z4488 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5451 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z7062 u74 74) u83 83),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3392⟩,⟨⟨(R u79 Z747 79),(R Z4728 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 Z1847 116),Z5717,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2768,(R Z7193 u82 82),Z2768,Z2768⟩,Z3661⟩,⟨⟨Z1142,Z4851,Z1142,Z1142⟩,⟨Z2029,(R (R Z6753 u68 68) u82 82),Z2029,Z2029⟩,⟨Z3018,(R Z7356 u83 83),Z3018,Z3018⟩,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4004,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1158 88),Z4860,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z6760 u68 68) u82 82),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3036 63),(R Z7393 u83 83),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z269,(R Z4306 u86 86),Z269,Z269⟩,⟨(R (R Z1392 u83 83) u92 92),Z5160,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u48 Z2247 48),(R Z6921 u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3222,(R Z7676 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4504 u120 120),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5507 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R Z7071 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3418⟩,⟨⟨(R u79 Z757 79),Z4756,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1894,(R (R Z5735 u106 106) u120 120),Z1894,Z1894⟩,⟨Z2778,(R Z7201 u82 82),Z2778,Z2778⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1268,(R (R Z4886 u106 106) u120 120),Z1268,Z1268⟩,⟨(R Z2130 u106 106),(R (R Z6821 u68 68) u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3094,Z7439,Z3094,Z3094⟩⟩,⟨⟨(R Z298 u86 86),Z4352,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1491,(R Z5330 u86 86),Z1491,Z1491⟩,⟨Z2326,(R Z6977 u92 92),Z2326,Z2326⟩,⟨(R u127 Z3250 127),Z7725,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4568,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5556 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),(R (R Z7113 u74 74) u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4791 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1927 40),(R Z5789 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2849 127),(R Z7243 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4156,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1297,(R (R Z5081 u86 86) u106 106),Z1297,Z1297⟩,⟨Z2149,(R Z6846 u68 68),Z2149,Z2149⟩,⟨(R u127 Z3151 127),(R Z7577 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z353,(R Z4410 u120 120),Z353,Z353⟩,⟨Z1510,(R Z5361 u86 86),Z1510,Z1510⟩,⟨Z2358,Z7014,Z2358,Z2358⟩,⟨(R u63 Z3271 63),Z7759,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z695,Z4628,Z695,Z695⟩,⟨(R Z1762 u106 106),(R Z5595 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2634 113),(R Z7133 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩,⟨⟨Z1038,(R Z4810 u120 120),Z1038,Z1038⟩,⟨Z1943,(R Z5860 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2953 113),(R Z7278 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4268 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1339 u74 74) u82 82),Z5127,(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨(R Z2211 u47 47),(R Z6895 u74 74),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3201,(R Z7641 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R Z455 u74 74),Z4462,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1536,(R (R Z5394 u86 86) u120 120),Z1536,Z1536⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7044 u74 74) u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3328,Z7836,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z728 15),Z4686,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1818,(R Z5669 u120 120),Z1818,Z1818⟩,⟨(R u113 Z2733 113),(R Z7172 u74 74),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3619⟩,⟨⟨Z1086,(R Z4831 u106 106),Z1086,Z1086⟩,⟨Z1975,(R (R Z6735 u68 68) u74 74),Z1975,Z1975⟩,⟨Z2998,(R (R Z7332 u83 83) u92 92),Z2998,Z2998⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1181 u83 83),Z4866,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z6768 u68 68) u83 83),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3050 127),Z7412,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z273,Z4318,Z273,Z273⟩,⟨Z1407,(R Z5173 u106 106),Z1407,Z1407⟩,⟨(R u48 Z2259 48),Z6935,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3226,(R Z7683 u92 92),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z555 79),Z4518,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),Z5530,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),(R (R Z7095 u74 74) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u15 Z766 15),(R Z4761 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1901,(R Z5750 u120 120),Z1901,Z1901⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7218 u82 82),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1283,Z4892,Z1283,Z1283⟩,⟨Z2137,(R (R Z6827 u68 68) u92 92),Z2137,Z2137⟩,⟨(R u116 Z3099 116),Z7449,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z308 15),Z4366,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1497,(R Z5338 u86 86),Z1497,Z1497⟩,⟨Z2343,Z6988,Z2343,Z2343⟩,⟨(R u127 Z3255 127),Z7735,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4586,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z5564,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z7118 u74 74),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3517⟩,⟨⟨(R Z885 u20 20),(R (R Z4796 u86 86) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1931,(R Z5800 u106 106),Z1931,Z1931⟩,⟨(R u40 Z2862 40),(R Z7248 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1301,(R Z5099 u120 120),Z1301,Z1301⟩,⟨Z2153,(R Z6872 u68 68),Z2153,Z2153⟩,⟨(R u127 Z3162 127),Z7595,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4420,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1514,(R (R Z5370 u86 86) u120 120),Z1514,Z1514⟩,⟨(R u48 Z2362 48),Z7027,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3291 127),Z7765,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z706,Z4644,Z706,Z706⟩,⟨Z1789,(R Z5614 u120 120),Z1789,Z1789⟩,⟨(R u116 Z2687 116),(R Z7146 u74 74),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3585⟩,⟨⟨Z1064,Z4815,Z1064,Z1064⟩,⟨Z1957,(R Z6166 u74 74),Z1957,Z1957⟩,⟨Z2961,(R Z7285 u82 82),Z2961,Z2961⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4278 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1344,Z5136,Z1344,Z1344⟩,⟨Z2218,(R Z6902 u82 82),Z2218,Z2218⟩,⟨Z3210,(R Z7646 u92 92),Z3210,Z3210⟩⟩,⟨⟨(R Z480 u12 12),Z4474,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1545,(R (R Z5402 u86 86) u106 106),Z1545,Z1545⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7051 u74 74) u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z7845,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z738 15),(R Z4700 u120 120),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1825 40),(R Z5692 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2744 113),(R (R Z7179 u82 82) u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3635⟩,⟨⟨Z1096,Z4839,Z1096,Z1096⟩,⟨Z2015,(R (R Z6742 u68 68) u74 74),Z2015,Z2015⟩,⟨Z3009,(R (R Z7341 u83 83) u92 92),Z3009,Z3009⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4020,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R Z4873 u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6783 u68 68),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3061 127),(R Z7425 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z284,Z4334,Z284,Z284⟩,⟨Z1465,(R Z5184 u120 120),Z1465,Z1465⟩,⟨(R u76 Z2288 76),Z6941,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3232 63),Z7689,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u92 92),Z4530,(R (R u76 (R (R Z615 u68 68) u74 74) 76) u92 92),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u92 92)⟩,⟨(R u88 Z1646 88),(R Z5539 u120 120),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2535 113),(R Z7101 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3465⟩,⟨⟨(R u79 Z786 79),Z4766,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1918,(R Z5768 u106 106),Z1918,Z1918⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7228 u82 82) u92 92),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1288,(R Z4902 u120 120),Z1288,Z1288⟩,⟨Z2141,(R Z6831 u68 68),Z2141,Z2141⟩,⟨Z3109,Z7484,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z320 15),Z4378,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1502,(R Z5343 u86 86),Z1502,Z1502⟩,⟨Z2348,Z6993,Z2348,Z2348⟩,⟨(R u127 Z3261 127),Z7742,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4596 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1735,(R Z5574 u120 120),Z1735,Z1735⟩,⟨(R u113 Z2573 113),(R Z7123 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3528⟩,⟨⟨Z889,Z4801,Z889,Z889⟩,⟨(R u40 Z1935 40),(R (R Z5820 u106 106) u120 120),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2920 49),(R Z7253 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3826⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4180 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1305,Z5106,Z1305,Z1305⟩,⟨Z2157,(R Z6880 u68 68),Z2157,Z2157⟩,⟨(R u127 Z3166 127),Z7611,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4436,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1518,(R (R Z5375 u86 86) u106 106),Z1518,Z1518⟩,⟨Z2366,Z7033,Z2366,Z2366⟩,⟨Z3317,Z7792,Z3317,Z3317⟩⟩,⟨⟨(R Z718 u74 74),(R Z4656 u106 106),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1799,(R Z5636 u106 106),Z1799,Z1799⟩,⟨(R (R u116 Z2694 116) u120 120),(R Z7159 u74 74),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3595⟩,⟨⟨(R Z1072 u86 86),(R Z4819 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1967,Z6565,Z1967,Z1967⟩,⟨Z2978,(R Z7292 u82 82),Z2978,Z2978⟩,Z3874⟩⟩,⟨⟨⟨Z249,(R Z4290 u86 86),Z249,Z249⟩,⟨Z1351,(R Z5145 u120 120),Z1351,Z1351⟩,⟨Z2236,(R Z6907 u82 82),Z2236,Z2236⟩,⟨Z3214,(R Z7651 u92 92),Z3214,Z3214⟩⟩,⟨⟨Z484,Z4482,Z484,Z484⟩,⟨(R Z1551 u86 86),(R (R Z5415 u86 86) u120 120),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R (R Z7056 u74 74) u83 83) u92 92),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3375⟩,⟨⟨(R u79 Z744 79),(R Z4722 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1833,Z5708,Z1833,Z1833⟩,⟨Z2755,(R (R Z7190 u82 82) u92 92),Z2755,Z2755⟩,Z3644⟩,⟨⟨(R Z1102 u24 24),Z4848,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2025 u104 104),(R (R Z6749 u68 68) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3015 u106 106),(R Z7349 u83 83),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z3987 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1259,Z4881,Z1259,Z1259⟩,⟨Z2083,(R Z6817 u68 68),Z2083,Z2083⟩,⟨Z3071,(R Z7433 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R Z294 u86 86),(R Z4342 u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1478,(R (R Z5324 u86 86) u120 120),Z1478,Z1478⟩,⟨(R Z2316 u47 47),(R Z6959 u92 92),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3238 63),Z7708,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4546,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5548 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z7108 u74 74) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3491⟩,⟨⟨(R u79 Z792 79),(R Z4786 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,(R Z5776 u120 120),Z1923,Z1923⟩,⟨(R u63 Z2824 63),(R (R Z7234 u82 82) u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4142,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1292,(R Z5076 u86 86),Z1292,Z1292⟩,⟨Z2145,(R Z6839 u68 68),Z2145,Z2145⟩,⟨Z3124,(R Z7568 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),(R Z4396 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1506,(R Z5352 u86 86),Z1506,Z1506⟩,⟨(R u48 Z2352 48),Z6999,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7754,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z689,(R Z4612 u120 120),Z689,Z689⟩,⟨Z1751,(R Z5584 u120 120),Z1751,Z1751⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7128 u74 74),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3540⟩,⟨⟨(R Z941 u20 20),Z4805,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1939 40),(R (R Z5844 u106 106) u120 120),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2943 113),(R Z7263 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4258 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1321,Z5114,Z1321,Z1321⟩,⟨Z2189,(R (R Z6889 u74 74) u92 92),Z2189,Z2189⟩,⟨Z3195,Z7632,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4448,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1529,(R (R Z5383 u86 86) u106 106),Z1529,Z1529⟩,⟨Z2383,(R (R Z7040 u74 74) u82 82),Z2383,Z2383⟩,⟨Z3321,Z7814,Z3321,Z3321⟩⟩,⟨⟨(R Z722 u74 74),(R Z4668 u106 106),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1813,(R Z5656 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2719 49),(R Z7165 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3615⟩,⟨⟨Z1082,Z4824,Z1082,Z1082⟩,⟨(R Z1971 u104 104),(R Z6720 u68 68),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2989,(R Z7297 u83 83),Z2989,Z2989⟩,Z3880⟩⟩,⟨⟨⟨Z262,(R (R Z4301 u86 86) u120 120),Z262,Z262⟩,⟨Z1383,Z5152,Z1383,Z1383⟩,⟨Z2241,(R Z6913 u82 82),Z2241,Z2241⟩,⟨Z3218,(R Z7662 u92 92),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z525 15),Z4492,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5470 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z7066 u74 74) u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3395⟩,⟨⟨(R u79 Z748 79),Z4732,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 Z1852 116),(R Z5718 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2769,(R Z7196 u82 82),Z2769,Z2769⟩,Z3663⟩,⟨⟨(R Z1150 u24 24),(R Z4852 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z6754 u68 68) u82 82),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u63 Z3019 63),(R Z7360 u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4006,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1159 88),(R Z4861 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z6762 u68 68) u82 82),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u63 Z3037 63),(R Z7394 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z270,(R Z4308 u86 86),Z270,Z270⟩,⟨Z1395,Z5163,Z1395,Z1395⟩,⟨(R u48 Z2248 48),(R Z6930 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3223,(R Z7677 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4506,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5514 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),(R Z7078 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3420⟩,⟨⟨(R u15 Z760 15),Z4757,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1896,(R Z5736 u106 106),Z1896,Z1896⟩,⟨Z2787,(R (R Z7215 u82 82) u92 92),Z2787,Z2787⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4045,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1271,(R Z4887 u106 106),Z1271,Z1271⟩,⟨(R Z2131 u106 106),(R (R Z6823 u68 68) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3095 u52 52),Z7440,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4358 u120 120),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1494,(R Z5331 u86 86),Z1494,Z1494⟩,⟨Z2329,(R Z6980 u92 92),Z2329,Z2329⟩,⟨(R u127 Z3252 127),Z7726,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4572,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5557,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z7114 u74 74) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4792 u86 86) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1928 40),(R Z5793 u120 120),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2850 127),(R Z7244 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1298,(R (R Z5085 u86 86) u120 120),Z1298,Z1298⟩,⟨Z2150,(R Z6847 u68 68),Z2150,Z2150⟩,⟨(R u127 Z3152 127),Z7584,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4414,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1511,(R Z5363 u86 86),Z1511,Z1511⟩,⟨(R u48 Z2359 48),Z7015,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7761,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z696,Z4632,Z696,Z696⟩,⟨(R Z1763 u106 106),Z5599,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2681 116),(R Z7135 u74 74),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3572⟩,⟨⟨Z1046,Z4811,Z1046,Z1046⟩,⟨Z1944,(R Z5867 u120 120),Z1944,Z1944⟩,⟨(R u113 Z2955 113),(R Z7279 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4270 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u92 92),Z5129,(R (R (R Z1340 u74 74) u82 82) u92 92),(R (R (R Z1340 u74 74) u82 82) u92 92)⟩,⟨(R Z2212 u47 47),(R Z6896 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3203,(R Z7642 u92 92),Z3203,Z3203⟩⟩,⟨⟨Z466,Z4466,Z466,Z466⟩,⟨Z1538,(R (R Z5397 u86 86) u106 106),Z1538,Z1538⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z7047 u74 74) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3351,Z7839,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),Z4688,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1819 40),(R Z5677 u120 120),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2738 113),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3620⟩,⟨⟨Z1093,Z4832,Z1093,Z1093⟩,⟨(R Z1976 u104 104),(R (R (R Z6736 u68 68) u74 74) u92 92),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3002,(R (R Z7333 u83 83) u92 92),Z3002,Z3002⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4014,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4867,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z6769 u68 68) u83 83),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3051 127),Z7422,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z275,Z4320,Z275,Z275⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5175 u106 106) u120 120),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2276,Z6936,Z2276,Z2276⟩,⟨Z3227,(R Z7684 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z557 79),Z4522,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1629,Z5532,Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R Z7096 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4762,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1905,Z5753,Z1905,Z1905⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z7225 u82 82),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4126 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1285,Z4893,Z1285,Z1285⟩,⟨Z2138,(R (R Z6828 u68 68) u92 92),Z2138,Z2138⟩,⟨Z3100,Z7451,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z309 15),Z4368,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1499,(R Z5339 u86 86),Z1499,Z1499⟩,⟨Z2344,Z6990,Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z7737,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4588,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1729,(R Z5567 u106 106),Z1729,Z1729⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7119 u74 74),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3519⟩,⟨⟨(R Z886 u20 20),(R Z4797 u86 86),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1932,(R Z5801 u106 106),Z1932,Z1932⟩,⟨(R u40 Z2873 40),(R Z7249 u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4170,(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1302,Z5103,Z1302,Z1302⟩,⟨Z2154,(R Z6873 u68 68),Z2154,Z2154⟩,⟨(R u127 Z3163 127),Z7596,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4422,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1515,(R Z5371 u86 86),Z1515,Z1515⟩,⟨(R u48 Z2363 48),Z7029,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3294 127),Z7768,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z711,Z4648,Z711,Z711⟩,⟨Z1796,(R Z5622 u120 120),Z1796,Z1796⟩,⟨(R u116 (R u84 Z2688 84) 116),(R Z7150 u74 74),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,Z3589⟩,⟨⟨Z1065,Z4816,Z1065,Z1065⟩,⟨Z1958,Z6446,Z1958,Z1958⟩,⟨Z2965,(R Z7286 u82 82),Z2965,Z2965⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4280 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1345,Z5138,Z1345,Z1345⟩,⟨Z2219,(R Z6904 u82 82),Z2219,Z2219⟩,⟨Z3211,(R Z7647 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R Z481 u12 12),Z4476,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1547 u86 86),(R (R Z5405 u86 86) u120 120),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7052 u74 74) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,Z7848,Z3359,Z3359⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4702,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1827,(R Z5695 u120 120),Z1827,Z1827⟩,⟨(R u113 Z2745 113),(R (R Z7183 u82 82) u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3639⟩,⟨⟨(R Z1097 u24 24),(R Z4842 u106 106),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2019,(R (R Z6746 u68 68) u74 74),Z2019,Z2019⟩,⟨(R Z3012 u106 106),(R (R Z7342 u83 83) u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4024 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,Z4874,Z1235,Z1235⟩,⟨(R u40 Z2049 40),(R Z6791 u68 68),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3062 127),(R Z7429 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z286,Z4336,Z286,Z286⟩,⟨Z1468,Z5186,Z1468,Z1468⟩,⟨(R (R Z2289 u106 106) u112 112),Z6942,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3233 63),Z7693,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4534,(R (R u76 (R Z616 u68 68) 76) u92 92),(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨(R u88 Z1647 88),Z5540,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2536 113),(R Z7105 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3467⟩,⟨⟨(R u79 Z787 79),Z4767,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1919,(R Z5769 u106 106),Z1919,Z1919⟩,⟨Z2806,(R (R Z7229 u82 82) u92 92),Z2806,Z2806⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4134,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1289,Z4903,Z1289,Z1289⟩,⟨Z2142,(R Z6835 u68 68),Z2142,Z2142⟩,⟨(R u116 Z3111 116),Z7485,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z335 79),Z4386,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1503,(R (R Z5345 u86 86) u106 106),Z1503,Z1503⟩,⟨(R u48 Z2349 48),Z6995,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3263 127),Z7744,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,Z4600,Z669,Z669⟩,⟨Z1736,Z5575,Z1736,Z1736⟩,⟨(R u113 Z2575 113),(R Z7124 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3531⟩,⟨⟨Z937,Z4802,Z937,Z937⟩,⟨(R u40 Z1936 40),(R Z5835 u120 120),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u49 Z2921 49),(R Z7255 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4186,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1306,(R Z5108 u106 106),Z1306,Z1306⟩,⟨Z2159,(R Z6883 u68 68),Z2159,Z2159⟩,⟨Z3177,Z7622,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z415 1),Z4440,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1519,(R (R Z5379 u86 86) u120 120),Z1519,Z1519⟩,⟨Z2367,Z7036,Z2367,Z2367⟩,⟨Z3318,Z7793,Z3318,Z3318⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4662 u106 106) u120 120),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1808,(R Z5640 u120 120),Z1808,Z1808⟩,⟨(R u49 Z2705 49),(R Z7161 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3596⟩,⟨⟨(R Z1074 u86 86),Z4820,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1968,(R (R Z6714 u68 68) u82 82),Z1968,Z1968⟩,⟨Z2980,(R Z7294 u83 83),Z2980,Z2980⟩,Z3875⟩⟩,⟨⟨⟨Z255,(R Z4292 u86 86),Z255,Z255⟩,⟨Z1355,Z5146,Z1355,Z1355⟩,⟨Z2237,(R Z6908 u82 82),Z2237,Z2237⟩,⟨Z3215,(R Z7655 u92 92),Z3215,Z3215⟩⟩,⟨⟨(R Z485 u12 12),Z4484,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R Z1552 u86 86),(R (R Z5416 u86 86) u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2509 49),(R (R Z7057 u74 74) u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3378⟩,⟨⟨(R u79 Z745 79),(R Z4724 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1836 40),(R Z5714 u120 120),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2764,(R Z7191 u82 82),Z2764,Z2764⟩,Z3649⟩,⟨⟨Z1129,Z4849,Z1129,Z1129⟩,⟨(R Z2027 u104 104),(R (R Z6751 u68 68) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3016 u106 106),(R Z7351 u83 83),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z3988 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4038 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1262,Z4882,Z1262,Z1262⟩,⟨Z2084,(R (R Z6818 u68 68) u92 92),Z2084,Z2084⟩,⟨Z3075,Z7434,Z3075,Z3075⟩⟩,⟨⟨Z295,(R Z4344 u106 106),Z295,Z295⟩,⟨Z1479,(R Z5327 u86 86),Z1479,Z1479⟩,⟨(R Z2317 u47 47),Z6970,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7718,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4550,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5549,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R (R Z7109 u74 74) u92 92),Z2541,Z2541⟩,Z3493⟩,⟨⟨Z811,(R Z4787 u86 86),Z811,Z811⟩,⟨Z1924,(R Z5780 u120 120),Z1924,Z1924⟩,⟨(R u63 Z2826 63),(R (R Z7236 u82 82) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4144,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1293,(R Z5077 u86 86),Z1293,Z1293⟩,⟨Z2146,(R Z6840 u68 68),Z2146,Z2146⟩,⟨(R u63 Z3127 63),(R Z7573 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4400,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1507,(R Z5354 u86 86),Z1507,Z1507⟩,⟨Z2354,Z7000,Z2354,Z2354⟩,⟨(R u63 Z3268 63),Z7755,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z692,Z4618,Z692,Z692⟩,⟨(R Z1759 u106 106),(R Z5585 u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z7129 u74 74),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3542⟩,⟨⟨Z1023,(R Z4806 u106 106),Z1023,Z1023⟩,⟨(R u40 Z1940 40),(R Z5846 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2946 113),(R Z7264 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4260 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u92 92),Z5116,(R (R (R Z1335 u74 74) u82 82) u92 92),(R (R (R Z1335 u74 74) u82 82) u92 92)⟩,⟨Z2191,(R Z6890 u74 74),Z2191,Z2191⟩,⟨Z3198,(R Z7633 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z449 65),Z4452,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1530,(R Z5385 u86 86),Z1530,Z1530⟩,⟨Z2384,(R (R (R Z7041 u74 74) u82 82) u92 92),Z2384,Z2384⟩,⟨Z3324,Z7817,Z3324,Z3324⟩⟩,⟨⟨(R Z723 u74 74),(R Z4672 u106 106),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1814,Z5658,Z1814,Z1814⟩,⟨(R u113 Z2727 113),(R Z7166 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3616⟩,⟨⟨Z1083,Z4825,Z1083,Z1083⟩,⟨(R Z1972 u104 104),(R Z6721 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2990,(R (R Z7320 u83 83) u92 92),Z2990,Z2990⟩,Z3881⟩⟩,⟨⟨⟨Z263,(R (R Z4302 u86 86) u120 120),Z263,Z263⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5154 u120 120),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2242,(R Z6915 u82 82),Z2242,Z2242⟩,⟨Z3219,(R Z7663 u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z530 15),Z4494,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5491 u106 106) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z7067 u74 74) u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩,⟨⟨(R u79 Z751 79),(R Z4752 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u116 Z1858 116),(R Z5722 u120 120),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2771,(R Z7197 u82 82),Z2771,Z2771⟩,Z3668⟩,⟨⟨(R Z1151 u24 24),(R Z4856 u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2033 40),(R (R Z6755 u68 68) u82 82),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3023 63),(R Z7361 u83 83),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24411 ok24411)
