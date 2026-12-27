import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s11694 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 64327135158341) (lf 13087408144) (lf 136347764326496)) (node (lf 10182728842672787832836) (lf 16040911047) (lf 1080977173353726030) (lf 882780298319101960)) (node (lf 1035927981531652230) (lf 16577781943) (lf 1116976278525181976) (lf 1044942872669356080)) (node (lf 11806492703664705568800) (lf 3260715) (lf 954876376337989672) (lf 11806492703664705568800))) (node (node (lf 9597689991) (lf 16644751512) (lf 113262784528412) (lf 122610311200788)) (node (lf 10268893321) (lf 16846250187) (lf 79169132494864) (lf 127550328602636)) (node (lf 61026184060971) (lf 68727329366109) (lf 95660598951964) (lf 1044942872669356088)) (node (lf 1035941177349128326) (lf 3227973) (lf 11677728814) (lf 1035941177349128326))) (node (node (lf 10201669766) (lf 53332555767837) (lf 6442778659) (lf 12818743344)) (node (lf 1319067) (lf 16040911023) (lf 136349106503696) (lf 1044943972181000212)) (node (lf 62126769446929) (lf 9445859000902036996286) (lf 786460) (lf 62126769446929)) (node (lf 1695823) (lf 3440993) (lf 786496) (lf 1695823))) (node (node (lf 13892968591) (lf 106994141370981130044981282) (lf 1116999922186387510) (lf 74770012012552)) (node (lf 4362346521) (lf 16846315731) (lf 1116976278524985368) (lf 3758489642)) (node (lf 35737953443865) (lf 3293453) (lf 1116992771199516712) (lf 35737953443865)) (node (lf 6510223377) (lf 3252619) (lf 136353669906516) (lf 6510223377)))) (node (node (node (lf 1597579) (lf 51132995510293) (lf 107212048400400) (lf 105012487716872)) (node (lf 3691192343) (lf 1908841) (lf 116561319559252) (lf 1044909887320358920)) (node (lf 31338833174537) (lf 113643749955258445950943288) (lf 117657945423896) (lf 945870276460675120)) (node (lf 565315) (lf 3309875) (lf 116556554731560) (lf 565315))) (node (node (lf 11208351879) (lf 138003542139035) (lf 131954482479132) (lf 105014500933670)) (node (lf 3959644171) (lf 1957999) (lf 1080943082922639376) (lf 115454224236564)) (node (lf 130854635823270) (lf 1056879) (lf 6442778652) (lf 990906273405468728)) (node (lf 4765294601) (lf 3424585) (lf 12214337590) (lf 4765294601))) (node (node (lf 13624369291) (lf 14832845012) (lf 13087244328) (lf 120959097602104)) (node (lf 1269911) (lf 111225898279995991999184976) (lf 83567178907672) (lf 120954064437268)) (node (lf 65424767508531) (lf 8658067521) (lf 1080980466318344220) (lf 65424767508531)) (node (lf 113813078204559) (lf 3539297) (lf 1080980466318344256) (lf 113813078204559))) (node (node (lf 114909770817673) (lf 133056612319426) (lf 1597504) (lf 74770012078088)) (node (lf 10805780625) (lf 68727597867093) (lf 8855220865286147522584) (lf 107756703383600)) (node (lf 67623924949035) (lf 3326229) (lf 116553870213160) (lf 67623924949035)) (node (lf 16107839694) (lf 3187075) (lf 14630748250) (lf 16107839694)))) (node (node (node (lf 1409359877) (lf 120960574963908) (lf 107212584779800) (lf 105014500835340)) (node (lf 10268893319) (lf 8121032745) (lf 1117010368419266646) (lf 891787497708126216)) (node (lf 57728186064937) (lf 16712130793) (lf 8855392002071987912728) (lf 990907372917112880)) (node (lf 1663171) (lf 3522875) (lf 100067235512366) (lf 1663171))) (node (node (lf 13356032135) (lf 9224371956382669815962) (lf 107214597963816) (lf 105014501474342)) (node (lf 15944730714125) (lf 7449731119) (lf 8855220860888101011472) (lf 107756703383572)) (node (lf 26941189333009) (lf 2105595) (lf 1080959575597105180) (lf 8117504248913009967172)) (node (lf 7047094341) (lf 3440975) (lf 136351656640566) (lf 7047094341))) (node (node (lf 5301985295) (lf 778327) (lf 963877534318641198) (lf 891820491177246788)) (node (lf 1237135) (lf 132507192074449) (lf 1116976278524887064) (lf 936839987327270950)) (node (lf 135252682399894) (lf 8657969249) (lf 95661806960680) (lf 135252682399894)) (node (lf 8781650092566125265038) (lf 3244397) (lf 8322285632) (lf 8781650092566125265038))) (node (node (lf 114359947894920) (lf 7315693637) (lf 14362894422) (lf 747672308155727880)) (node (lf 1368103) (lf 8121147479) (lf 819738701508034584) (lf 120952453529648)) (node (lf 532543) (lf 3359007) (lf 8322023464) (lf 532543)) (node (lf 133605361361107) (lf 3359103) (lf 136355548954736) (lf 133605361361107)))) (node (node (node (lf 4630683653) (lf 14430150809) (lf 1116999920173121560) (lf 122610311200780)) (node (lf 1253401) (lf 16644964585) (lf 9663905808) (lf 3221389324)) (node (lf 10994736874783047434250) (lf 16846315739) (lf 1116976278525444120) (lf 127551134302256)) (node (lf 14228693186) (lf 3506497) (lf 963865983540789294) (lf 14228693186))) (node (node (lf 2751668233) (lf 53332555816989) (lf 113262784528424) (lf 12818202672)) (node (lf 10478164982626875817996) (lf 16175194287) (lf 1080943082922835984) (lf 945863679390810132)) (node (lf 62125695688721) (lf 2056439) (lf 131948912050204) (lf 990906275016179792)) (node (lf 12175328513094792527882) (lf 3473751) (lf 13825065024) (lf 12175328513094792527882))) (node (node (lf 13892722831) (lf 1827023) (lf 13087719478) (lf 107764958199876)) (node (lf 2214830105) (lf 140753663541456) (lf 83567179005976) (lf 891803990382542886)) (node (lf 66524816023607) (lf 3162371) (lf 95665833492520) (lf 66524816023607)) (node (lf 7583965263) (lf 3506545) (lf 13825212494) (lf 7583965263))) (node (node (lf 5570207763) (lf 16040927463) (lf 1597564) (lf 8560036922513145774088)) (node (lf 100067236438150) (lf 16712130775) (lf 1116976278525132824) (lf 891820483057057840)) (node (lf 1564855) (lf 3309863) (lf 786472) (lf 1564855)) (node (lf 1744981) (lf 13086556195) (lf 1080980467123880020) (lf 1744981))))) (node (node (node (node (lf 1138823) (lf 46734814781461) (lf 927848735286345744) (lf 105014501302310)) (node (lf 10182981044251920580612) (lf 16040911015) (lf 1117005970372755534) (lf 891787497708060680)) (node (lf 31339370061863) (lf 16577650871) (lf 83571205734424) (lf 107759924707376)) (node (lf 11806492703664705503264) (lf 3309867) (lf 963886874261880872) (lf 11806492703664705503264))) (node (node (lf 10134560903) (lf 16644735128) (lf 116561319460892) (lf 12818677780)) (node (lf 10805780617) (lf 68727060930667) (lf 9664004112) (lf 91262686642196)) (node (lf 61026049777679) (lf 14020102025499227619420) (lf 4295295004) (lf 107759924707384)) (node (lf 1035945575395639430) (lf 3260741) (lf 131953073193006) (lf 1035945575395639430))) (node (node (lf 10201727113) (lf 68725987057693) (lf 13087014952) (lf 122610311200818)) (node (lf 1319063) (lf 16040714415) (lf 9664692240) (lf 990906273405468692)) (node (lf 11289920813158002606098) (lf 8658067577) (lf 16107044892) (lf 11289920813158002606098)) (node (lf 100949364644900102929432590) (lf 3473761) (lf 16107044928) (lf 100949364644900102929432590))) (node (node (lf 1187857) (lf 1925351) (lf 1597498) (lf 74770548883464)) (node (lf 6509830169) (lf 137455464243410) (lf 783709902341521432) (lf 3758506032)) (node (lf 66524816023593) (lf 3178773) (lf 4295442472) (lf 66524816023593)) (node (lf 7583965201) (lf 3424633) (lf 14228095060) (lf 7583965201)))) (node (node (node (lf 1597587) (lf 64327672045589) (lf 107212584583192) (lf 882810539452432392)) (node (lf 5838675991) (lf 8121098345) (lf 1080980471888609364) (lf 74774038839304)) (node (lf 57728185999399) (lf 13872496543863466164280) (lf 10201333784) (lf 990906273405468720)) (node (lf 614467) (lf 3424567) (lf 136347495694376) (lf 614467))) (node (node (lf 13355835527) (lf 138003407855771) (lf 136352529055772) (lf 105014500982822)) (node (lf 14698111123) (lf 7584211023) (lf 783705504295010320) (lf 120952453464084)) (node (lf 130854635823246) (lf 1007727) (lf 131948911853596) (lf 1044949469739221048)) (node (lf 7047094343) (lf 3162443) (lf 1080963973643763766) (lf 7047094343))) (node (node (lf 1206973497100812292) (lf 1810650) (lf 878301994572759086) (lf 122610311200824)) (node (lf 1269903) (lf 111225344864161882050265136) (lf 10200776728) (lf 91262820941862)) (node (lf 93696104730989123407855638) (lf 8658034801) (lf 131948912312348) (lf 93696104730989123407855638)) (node (lf 8781650092566125297862) (lf 3162467) (lf 116556554731584) (lf 8781650092566125297862))) (node (node (lf 87970662170760) (lf 7315726437) (lf 136352529055808) (lf 882780298318872584)) (node (lf 319523) (lf 13724918087124272316500) (lf 783709906368053272) (lf 108856349229104)) (node (lf 11585104751532957909018) (lf 3424537) (lf 6442975272) (lf 11585104751532957909018)) (node (lf 14027440272) (lf 3219847) (lf 16107044960) (lf 14027440272)))) (node (node (node (lf 4630585349) (lf 12618104422856248573974) (lf 13087473688) (lf 12818202636)) (node (lf 12282175639) (lf 136905372803303) (lf 117660831416406) (lf 936823494652919816)) (node (lf 57727649128457) (lf 17249018089) (lf 981868288093667352) (lf 115456506216496)) (node (lf 1728707) (lf 3350935) (lf 95661807058990) (lf 1728707))) (node (node (lf 1122313) (lf 1810525) (lf 13086703656) (lf 12818202666)) (node (lf 18143888187405) (lf 16175194347) (lf 9664151568) (lf 120952453529620)) (node (lf 62125695688745) (lf 2105591) (lf 100059853537308) (lf 8117513256112264724548)) (node (lf 5436383241) (lf 3457359) (lf 1080963973644025910) (lf 5436383241))) (node (node (lf 9731956875) (lf 778319) (lf 107214061436974) (lf 909834889686761540)) (node (lf 1564823) (lf 141303419314385) (lf 83571205439512) (lf 1044926379994775590)) (node (lf 1107989974220062870) (lf 8657969217) (lf 11677319208) (lf 1107989974220062870)) (node (lf 8781650092016033906830) (lf 3285391) (lf 1117024657037197376) (lf 8781650092016033906830))) (node (node (lf 1204243) (lf 7852564549) (lf 1597536) (lf 747672308289945608)) (node (lf 30239724216359) (lf 8121147447) (lf 8855256894083166552088) (lf 127550328602672)) (node (lf 516155) (lf 3490079) (lf 13825065000) (lf 516155)) (node (lf 8929206034056162730178) (lf 3383707) (lf 16107143280) (lf 8929206034056162730178)))) (node (node (node (lf 1006706695) (lf 16711868569) (lf 13086556188) (lf 105014500835348)) (node (lf 10330428900450345598996) (lf 7315742795) (lf 954842291477118992) (lf 3758489612)) (node (lf 1433647) (lf 16846250203) (lf 83571205996568) (lf 891820483057057848)) (node (lf 5839118407) (lf 3522881) (lf 1080959575597252654) (lf 5839118407))) (node (node (lf 84122371432583) (lf 51133398294557) (lf 116553870016547) (lf 12818251824)) (node (lf 221207) (lf 16040943823) (lf 113259361976336) (lf 990899676335603732)) (node (lf 35737416572945) (lf 2056431) (lf 136347495432220) (lf 990907374527807570)) (node (lf 1053962173398212802) (lf 3318163) (lf 14227767360) (lf 1053962173398212802))) (node (node (lf 11745222795) (lf 12987084341976450695200) (lf 927848737836482614) (lf 1044943978019749958)) (node (lf 2214830097) (lf 140753663492304) (lf 10200875032) (lf 990883183661088806)) (node (lf 31339772715033) (lf 3285391) (lf 100059853537320) (lf 31339772715033)) (node (lf 5436465169) (lf 3178869) (lf 131955220676686) (lf 5436465169))) (node (node (lf 14161207443) (lf 16577798375) (lf 954876383787122766) (lf 747672312719130632)) (node (lf 126456052433063) (lf 16712130743) (lf 10201071640) (lf 936856480001851440)) (node (lf 1564847) (lf 3424553) (lf 16107044904) (lf 1564847)) (node (lf 51132995625029) (lf 878285499884830736) (lf 1080981565830070358) (lf 51132995625029))))) (node (node (node (node (lf 1204359) (lf 64327135158293) (lf 963877532305375248) (lf 105012487356424)) (node (lf 10182981046450943836164) (lf 16577781959) (lf 113262784905294) (lf 909801896485978120)) (node (lf 26940786663433) (lf 2039929) (lf 113259898847256) (lf 936857579513495600)) (node (lf 96718788228421268019740704) (lf 3440943) (lf 116554675683368) (lf 96718788228421268019740704))) (node (node (lf 11208302727) (lf 121510733439131) (lf 117660831105052) (lf 105014500868134)) (node (lf 87971199107208) (lf 68727060930661) (lf 954842291477217296) (lf 107756703318036)) (node (lf 91277957943850287122137102) (lf 14020102025499227553884) (lf 327708) (lf 936857579513495608)) (node (lf 5436399685) (lf 3293509) (lf 8855392014166615818286) (lf 5436399685))) (node (node (lf 2885787659) (lf 68725718556701) (lf 131954482479144) (lf 12818677810)) (node (lf 1319055) (lf 1974385) (lf 954842292282884112) (lf 990907372917112852)) (node (lf 31339772796967) (lf 8658067569) (lf 16643981340) (lf 31339772796967)) (node (lf 114912858300615) (lf 3490145) (lf 16643981376) (lf 114912858300615))) (node (node (lf 26939175837705) (lf 1990887) (lf 524323) (lf 882780298318807048)) (node (lf 6509830161) (lf 68727597867123) (lf 95667712540696) (lf 114354578407472)) (node (lf 66524816023577) (lf 3277077) (lf 116553870164008) (lf 66524816023577)) (node (lf 62128917192721) (lf 3449251) (lf 14362083414) (lf 62128917192721)))) (node (node (node (lf 106662426919046) (lf 64327135043605) (lf 878297595049787416) (lf 891817738707189768)) (node (lf 5838921751) (lf 66528037642281) (lf 117660831187030) (lf 74774575710216)) (node (lf 57727112241161) (lf 13872528070710259417144) (lf 136349643374616) (lf 1044949469739221040)) (node (lf 1614019) (lf 3359035) (lf 8322285608) (lf 1614019))) (node (node (lf 11208417415) (lf 138003407790235) (lf 13087244316) (lf 882810541465698342)) (node (lf 14698111115) (lf 7584210991) (lf 95667175669776) (lf 127550328537108)) (node (lf 1071961176664227982) (lf 974959) (lf 95661806960668) (lf 1044956066809086008)) (node (lf 5436399625) (lf 3293515) (lf 1116992771199598646) (lf 5436399625))) (node (node (lf 1206980094170578948) (lf 1810644) (lf 13087653934) (lf 12818677816)) (node (lf 1564827) (lf 111225898279995991730552880) (lf 981868287690506264) (lf 91263223595046)) (node (lf 93696104730989123407757334) (lf 8658034785) (lf 8322285596) (lf 93696104730989123407757334)) (node (lf 8191291231262545068174) (lf 3309923) (lf 131948912312384) (lf 8191291231262545068174))) (node (node (lf 114358941237384) (lf 7047258181) (lf 13826023502) (lf 891787497707831304)) (node (lf 352291) (lf 13724936101522781798484) (lf 819738699360550936) (lf 111055640920112)) (node (lf 11585104751532957843482) (lf 3391773) (lf 131948912050216) (lf 11585104751532957843482)) (node (lf 16107839632) (lf 3391869) (lf 16643981408) (lf 16107839632)))) (node (node (node (lf 1409392645) (lf 9076798001593970114710) (lf 107212585041944) (lf 12818251788)) (node (lf 14429659287) (lf 16108036326) (lf 131954482479200) (lf 990866690986672136)) (node (lf 57728185999369) (lf 140754200477928) (lf 981868289972715544) (lf 1044956066809086000)) (node (lf 11953940565910645915652) (lf 3440961) (lf 11677466670) (lf 11953940565910645915652))) (node (node (lf 1677860873) (lf 53332555817045) (lf 13086752808) (lf 12818251818)) (node (lf 51129237020685) (lf 16175194343) (lf 9664200720) (lf 7785086996)) (node (lf 35737416622097) (lf 2105583) (lf 524316) (lf 945863681672626244)) (node (lf 7046995977) (lf 3359063) (lf 524346) (lf 7046995977))) (node (node (lf 9731956871) (lf 1827035) (lf 1116999921649516590) (lf 1004423676336767044)) (node (lf 1564815) (lf 140753663541480) (lf 783709901133512728) (lf 91267250126886)) (node (lf 35737953558569) (lf 8657838145) (lf 954858784151683112) (lf 35737953558569)) (node (lf 1712209) (lf 3457393) (lf 131949717749824) (lf 1712209))) (node (node (lf 1812111379) (lf 7449944167) (lf 16107724912) (lf 747672308692598792)) (node (lf 88859811084653856798556166) (lf 7986798647) (lf 9150404799263056248856) (lf 7248216112)) (node (lf 516151) (lf 3522847) (lf 14227767336) (lf 516151)) (node (lf 8043744303020015894674) (lf 3506559) (lf 16644014200) (lf 8043744303020015894674)))) (node (node (node (lf 2617319431) (lf 16711852185) (lf 107214597963804) (lf 12818186260)) (node (lf 10330428900450345598984) (lf 7315742763) (lf 783705503087001616) (lf 107756703318028)) (node (lf 26941189349415) (lf 138004951548122) (lf 9150666008041444212760) (lf 936856480001851448)) (node (lf 1035945575865442498) (lf 3547567) (lf 95665833639982) (lf 1035945575865442498))) (node (node (lf 83572548509830) (lf 68725718605853) (lf 116553870237736) (lf 107764957872176)) (node (lf 188431) (lf 16040943791) (lf 9664462864) (lf 1044942872669356052)) (node (lf 62126769446953) (lf 2023663) (lf 14227767324) (lf 62126769446953)) (node (lf 1053955576127045770) (lf 3375457) (lf 14362001472) (lf 1053955576127045770))) (node (node (lf 11745222791) (lf 106390194929471084095471648) (lf 107214598307894) (lf 122610311397468)) (node (lf 4362346525) (lf 7852679251) (lf 83569326489624) (lf 1044926379994841126)) (node (lf 66524279136297) (lf 3318163) (lf 12214255656) (lf 66524279136297)) (node (lf 53331750412305) (lf 3277173) (lf 119860995244116) (lf 53331750412305))) (node (node (lf 14161240211) (lf 15638257863) (lf 963883583041880142) (lf 74770146525192)) (node (lf 126455515504774) (lf 16577880279) (lf 83569326686232) (lf 945863679390810160)) (node (lf 35737953509409) (lf 3162411) (lf 16643981352) (lf 35737953509409)) (node (lf 64327672045651) (lf 107212047712272) (lf 1117024657037197408) (lf 64327672045651))))) (node (node (node (node (lf 1597575) (lf 64327672045637) (lf 1080971122617221136) (lf 105012487651336)) (node (lf 1237015) (lf 15503777959) (lf 963886881576763476) (lf 936823494652854280)) (node (lf 57727649128487) (lf 66528306077753) (lf 116558433779736) (lf 1044943972181000240)) (node (lf 1597507) (lf 3162419) (lf 1080980466318344232) (lf 1597507))) (node (node (lf 13355786375) (lf 138003542139083) (lf 13087014940) (lf 105014500917286)) (node (lf 3959660571) (lf 1639371844329750628) (lf 79171279978512) (lf 114354578391060)) (node (lf 104465350049934) (lf 1056887) (lf 116553870016540) (lf 1044943972181000248)) (node (lf 7047012421) (lf 3342661) (lf 1116988373153349678) (lf 7047012421))) (node (node (lf 5033271307) (lf 14832845012) (lf 136352529055784) (lf 107764957872184)) (node (lf 1564833) (lf 62129722695729) (lf 954842294161932304) (lf 115456506216468)) (node (lf 31339772796951) (lf 8658067553) (lf 1015836) (lf 31339772796951)) (node (lf 114912858300559) (lf 3514795) (lf 1015872) (lf 114912858300559))) (node (node (lf 114908697059465) (lf 1892547) (lf 548928) (lf 747672307484491784)) (node (lf 6510092321) (lf 68727597867109) (lf 783709904489005080) (lf 127550328553520)) (node (lf 66524279021593) (lf 3293461) (lf 524328) (lf 66524279021593)) (node (lf 132505178595473) (lf 3539321) (lf 14630518874) (lf 132505178595473)))) (node (node (node (lf 872488965) (lf 14832804051) (lf 878301993096364056) (lf 1044940126038065160)) (node (lf 10268893331) (lf 7584161833) (lf 1080981571400237142) (lf 882780298319167496)) (node (lf 31339370061833) (lf 13872528070710125199416) (lf 10201563160) (lf 114356994572336)) (node (lf 1630403) (lf 3506491) (lf 1117024657037197352) (lf 1630403))) (node (node (lf 13355901063) (lf 9224371956933029609626) (lf 107214061027368) (lf 105014501408806)) (node (lf 119857170497674) (lf 7449927727) (lf 7822203192758487072784) (lf 7785021460)) (node (lf 35737416622121) (lf 115457138689183988937637950) (lf 11677319196) (lf 120954064437304)) (node (lf 7047012361) (lf 3359055) (lf 12214599734) (lf 7047012361))) (node (node (lf 5301739535) (lf 794719) (lf 927848737299611694) (lf 12818743352)) (node (lf 1826971) (lf 111225898279994892218925104) (lf 83569326391320) (lf 882796790993518630)) (node (lf 135252682399910) (lf 8658034753) (lf 819750793317302312) (lf 135252682399910)) (node (lf 8781650092566125297806) (lf 3178861) (lf 136347495694400) (lf 8781650092566125297806))) (node (node (lf 114359947894926) (lf 7852630117) (lf 14228676692) (lf 1044909887320129544)) (node (lf 417827) (lf 8121147495) (lf 100065759117336) (lf 114354578456624)) (node (lf 1564735) (lf 3490077) (lf 136347495432232) (lf 1564735)) (node (lf 120410953392339) (lf 3416479) (lf 1015904) (lf 120410953392339)))) (node (node (node (lf 4630618117) (lf 16711868629) (lf 1080971123154092056) (lf 107764957872140)) (node (lf 14429905047) (lf 16644907238) (lf 136352529088632) (lf 1044909887320424456)) (node (lf 89464347826477860678582280) (lf 8389615675) (lf 1080947480969609240) (lf 120954064437296)) (node (lf 1614018) (lf 3473729) (lf 954858784151830574) (lf 1614018))) (node (node (lf 2751602697) (lf 68725987057755) (lf 1597480) (lf 107764957872170)) (node (lf 10478164982626875818004) (lf 16175194319) (lf 954842291477413904) (lf 891820483057057812)) (node (lf 62126769446959) (lf 2105535) (lf 6442975260) (lf 990899677946413124)) (node (lf 1477237857751449608) (lf 3424599) (lf 136347495432250) (lf 1477237857751449608))) (node (node (lf 11745239183) (lf 1827031) (lf 107214598045750) (lf 1044942878508122180)) (node (lf 8191210140627507527822) (lf 132507124957392) (lf 819738698689347608) (lf 882796790993584166)) (node (lf 35737953558553) (lf 17249018097) (lf 1080959575597105192) (lf 35737953558553)) (node (lf 6510223439) (lf 3482023) (lf 136347764326464) (lf 6510223439))) (node (node (lf 3422724115) (lf 6912794663) (lf 16644595832) (lf 7231871349203642138632)) (node (lf 100617059360903) (lf 7986667575) (lf 83567179153432) (lf 7785087024)) (node (lf 516143) (lf 3211559) (lf 14362001448) (lf 516143)) (node (lf 8929188018558074372242) (lf 13086515228) (lf 1080980466318442580) (lf 8929188018558074372242)))) (node (node (node (lf 4765048839) (lf 16644751572) (lf 13086703644) (lf 12818251796)) (node (lf 10330428900450345582600) (lf 16040943819) (lf 819734300642836496) (lf 107756703383564)) (node (lf 26941189349391) (lf 70926889558125) (lf 1116976278794076184) (lf 990899676335603768)) (node (lf 963883583311200390) (lf 3178821) (lf 113261375242286) (lf 963883583311200390))) (node (node (lf 9664798854) (lf 68725987057749) (lf 117660831105064) (lf 127556167467056)) (node (lf 86441664369572614215221262) (lf 16040911055) (lf 131951059927056) (lf 107759924707348)) (node (lf 62125695639569) (lf 1958079) (lf 14630469660) (lf 62125695639569)) (node (lf 1053962173196812426) (lf 3408225) (lf 14630469696) (lf 1053962173196812426))) (node (node (lf 13892706439) (lf 12987084341976450596896) (lf 1080971125167358006) (lf 12818743404)) (node (lf 6509830173) (lf 7852679219) (lf 1080947480969150488) (lf 8117504232420335550502)) (node (lf 66524279136281) (lf 3260685) (lf 954863182198259752) (lf 66524279136281)) (node (lf 7584096337) (lf 3309941) (lf 14227865684) (lf 7584096337))) (node (node (lf 46731190542357) (lf 15638257831) (lf 113262784675918) (lf 74770549178376)) (node (lf 126456052375686) (lf 16577781975) (lf 1080947480969347096) (lf 990899676335603760)) (node (lf 70922862534705) (lf 3195179) (lf 1015848) (lf 70922862534705)) (node (lf 51132995624981) (lf 878297594512916496) (lf 131949717749856) (lf 51132995624981))))))
set_option maxRecDepth 524288 in
private def p11694 : Prog := (q (q (ReplayFast.packedGroup 6 0xee430580b3035e1942090c1a7036a183208fc6570166196c1dc81a90c1d04061ba82ea817f05e40bd80fa816705e40bd828700620402058c02703450136308861b002a189c31586290c6218bc312826f009a18b416f8077016203bc1c4807106ce0f6c041816505d502c60ac81570101013613780770c220054301816f02f205ec02680b1016618b416385630ab615442b88169028e0524090811f063e02fa163c2df00ee0b1c077838900e20d9c1ed839301050b1e0ad815d0103020c1ef82ea809b00540bc804d0a4614cc1af815b06ca0202135c26b058e0a9a026c045009918b60fc820d032e18b21e9c2df05d50ee60bc817b076b009407c437383ce0f4a0b9c173062e0dca1d9c333067a0b52194c04f07720ed41d983bd03860ca43b843a5868e0e9202ac05300aa00323b9c03b001905ae053831702d50c0618081528ee303940f0825e81eb0bdc04680f48edf1c1c0d487008edb057c04482f301e91dae04b821489a708dc269407d81c6027203dc07d00f6035a3b4c1ef0441143e287824309951d4e00180408e9b038c3a640f7858601840e8405d80ba03dc09643d785860f5a2a2c5ed04861512276c3b307850e9612d83a506450f561a383d487af018409643b18ea60ec2055c0ab01ad09460b98251010e054204fc06107ad01fe06f807f013e13b21f6c0e707d91d9e029806e86d7022404e409f86d6027a17ec2fd0681036e06d82610ecb090c1a3814c82db029c18b816c8ea70edc109474d84be0dac04e432581a2029217ac05103850abe0cd82f7011a084a130c317014e05cc121834701be093c1de83bf071a0db41e5816d02d602dc05c832506460e1c022829d05be01dc15383cf06fa01c413080ed01de0bd415783728e7b03a403544e183ca05041f644d781260542255c09302a50f561ea814c87eb09fc07e43f3850e068a167c07f016d0b2e16783290595060e0c183c587320f1412f43f180ae04aa0c1c35503050fbe02b83dc87db0d540c1874b02990fa61e682cc87b30f6412f41b7833606da1f2c32f007d0f661e283d887bb0ae409543d7858604aa092c2b10249050e13f814287ab0c941d2c3cb077d0dc61d28370865f008401180d6817f02fc19743d3856e07421e3c3470486096a1ddc2010d490e3e1c7834704860f1412d4129857204a21c8c39107910e1e191826f064905c60b8874c815b0954056425d89ae13820ddc13f095506e60b88386830b06243a94177832206ea08cc171030903b60768118829b093c12e40f582ea0532075c0eb01e904960bb81248317062c0dc439d82e21cf20c0c171030106560c4819486b30e741ac439b873a0e6a1c8c39d072102fe1e380be86df0f1c1b7436187760d821e6c3d707a90ece1eb83b2876f0f941db43a987ca0ea21e5c3ef07d90dce1f9837284a30fcc12843b587e60ed21d7c3f3075d0e361f9838c86eb0f4c1ee426187d20982000c3e900010cbe1fa832e86e70fc41974261879609821b8c3cd04c102fe1b980be86b30dd405f425186e202fa000c359000105ae0b9816a82db05cc0b6421384a2084a0e1c2530385096e127825a8ebb039c3ae474986aa1d223a1c1890e850fae0bd83ea825305ec09441d384b2074a0e6c2590399072e12c81ca83a309640e8414f82f2053a0a9c17902a507ce0c981f283eb064c0fa41a3831e068a10ac257042905460bc81508343063c0d0419d831e06720cfc18f033d06f60c881bc837f06440df423184aa08c2117c255045d1d160bc874486d70f04093c3e506d500f6093805d00ae00f21bdc3e506f50e2e1f2838a8ec70ae416a43df86ce0f7a02dc05d00b600323b0c267000e03f23afc17905f6024c0a8475d849e0d5412d475b8482158239dc17b00ae0faa39bc0a7016d1cce1028732815b02b402980d68ac3039c2b0471381d2029212fc24f04bd1c0e13f82968d5f0ad4159826889eb0f041f1c3e507c513b612780df0482096a26bc4ed09ea13640ac84d689eb05940af855a89db059c0ae816309d9080e364873704061cea270c4f509c116b638186af04061c4a2b0c24f06aa096c3a5818289eb13d40b081570ac113d62b7815b0b59138627a84e102aa14023acc0070079050e01280fe81df03bc0a141f7832607da3abc41302c211a2160c18f04fa068207dc27f01f504b60bd812c857b0b0415e82688eab0d14191475384e206521d2c3bb07490d9e1dd83668727059c175436987260da218ec26304ca0c7239fc2870e7d1d4602b806e870f0d240c0407187d20e1a036c071018a01b2255c133027a12aa0a5c17502951d260b8874886db0fbc1b641bb854206ec18c82688e9f0ab409982cc839f096403081ce8e9b093c073874904ba1d2e1cc83c5878e0f123a4c0e703091d1e0b0815b0b510f8615c82d887a30a6c15343a1853a0a9a1adc3a107c20f42176c35b07ba0bb23a2c303012e05423a1c273003208340ca436587a60d923a0c2b705b10fae15c812c85b70c44189834085af0b5c19a82da839f0b0c0e7412b82f604aa1d6c2590586074a1d5c259039d0df61f4837c86ef0eac1f483ce86bb0fac1bb412782f6049a0ccc35d0759065e0c68198812306340cb408f8122023c006473f806203fa0c1c17103051136226846888eb11d40ecc1df03b2176223ac5eb03c212fa226c44d026e11d239ec0e70301) (q (ReplayFast.packedGroup 6 0x1e616e807901010bae1a58395072e0f8c1e6830e858304f41c8417582ea02241ac400d88d20032135c4130019066619e840f02a5047e09782ea80cb01942b385950266170a032c5370b4615ea025c16309a5011e28e81610ba5007e17d8150801f185c31e804d001e040c323400f8c6e196431e8375008a0dfc1ae804d003e194402386530c6e196431e8375008a0df41e7829d067e09ac32b800f06d20714160400f8c6e196431e8375008a0e0c1b0811f0c16003c032804a808f18dc32c863d06ea01141be83cf070606641b0829d02d209ac0e086570582182c007804686eb013408e863686d309f414a829706ae0b62118c2b104610bae0aa80f30d9903be29e85e30486177a041c0910caa154431085330742197413983890e860e7c1d383a300e20da41ba808305d6190c325815f01dd14ce299865c8aa3024432a80170c3114ce1068620874301dc321438985be190a018c4bb00c200c20cec27d03390c2613e80b082430484184431b879e0e8218cc319063609a2143c027008106861218388806300c414381a08953098c14b412586ae0f82028c05102490c3e187832d06190e461a980e703be0e421ecc3d90e9d12760b28748827304e42ab84a9026a15b209cc139028204dc24e41398aa204e4250405b801a016c012812c861f0d2c187452b8df61c2c10486a6834700fc010802703a100ae0d1802b0755148e013803e8677039c1c8433186760cc416c45218a4214ac09b8522869b0d441a385d4835714cc0d58721034a1c9a1a1c34d06850f6e1a583da8297057c0a540978606025a25dc287097516c637986e9034e1baa266c0410507009c266415982b216c414185c48b6305540b185b0850705742d4428185060a0229bc13d026e154a286c5370c3614342e2461b82c6059c27d450d82c214322edc005008116b608b837b072907662d681d903ae176a2d6c1d90bd5168e09785a2881f009407e43bb881e0eec2d645a5825e04f42d2461185a201b228cc1630a31056e2d5815b09fd183e26f84d9026e1352306c67f0de604343664605807213fa2fac4db0ace055c2ae41598afa159c0ac855c8bbb198c0da869e8b7f1bcc37481b50cfd161e01c809c8a8b15542b481370b0d14de26d857d02ca159a1c0c375070110d6223843102b210d207ec28301f9103e2d68205041a1bf20d6c40f0df606b4340440f881e06b40d28682881f103c34341ad835a06cc37c451581221182267c13309c511ae0a3822088c311843448683034e1a02230c76f035e06d437c40958446087c04a821488330a4414785f0881f06a438243b18dd21bac0d4867e86df0dbc1d28701034a1c1a1b7c6fb0e0a069c386434f869e0dba0d8c2390bb906ae29981b103561c6a1b7c3b106dd01ee03d81f4861f0a2c16642e9861e0ba2100c6c504021aea1e2c35302310c3e2078165061d0eee1dd86a8874b06ac0d886f887230f143a4418381ce0d540c1434f8762038406e84ce82db0dcc1c8816c85d3118420c41f183e20932167c2e9047e0e92122c245059d0d0e1a78342873b039c12f401d869a0072072c0e5069a07841ce43df869a075c1ef42f785ee142a207c30f02b2103a1a1c3430ba11186235815708c113b611c85be88af15142fa441180b207321edc34d069e17321d8c0e701be038c264439981860f6a1b7c4fd01b214da076c0ed094502f6178819b017a084a047c08f01490c9e2e081d70b710afe06182be861f10440af8456803b1454178801c85eb075c0cd82f504bd09e613c829485eb13b417a408d80a2075c04640b781b206041ca8399024e0dbc05b42bf81a201ba05bc0b7013505c615f817086170c3c193830a86b702241ad423180a20236046823085ef075c282423183360bdc1d8420f841e08c2301c0890ac70d1c3a645338e561c940d3871c8a370adc0f54515869a097a289c231041e09321d8c3b1038513d61218364829702240a540bd817a070a13bc7690445025e04b8152803f09dc00f41b981ba06e205bc0bb016d0a0625d803105860a02270c2230442083c10a44d382ce13fa089c1130d2e041c33a41138226041436e44cd8046085225dc03101f90fce012802302a50fa61a680e304bd0f9e044874c87bf037c1ce43b981ce0ee21edc0d100d50d963ae874b06c90ee61aa83c506c90e7600e825e86e30dc43a142c1804e0b02060c0c1019601aa1c9c07701dd0ca60ed832887130394270437381be1d921b2c35507390d7e02c837283bb0304065806e81db15cc0ee8578808b011414e80ec82970bcc0a5435b8072056c03e42e3867a0cec17186ae85030a040d0431f8056035a15dc2bb097a076c2ec42bb83c2075c25d41e383c607840ef84be83c712f40f185ea84b3096402c80d682e30aec13440ad86aa05c2055c0e9015a1dcc12a80aa85db1d7409e83c907361d22077c2df01dd0a9e0128040803b13d41864001803a000214dc2ed074505260a483a684df0954125416f82de09bc28982430a2909be11c823d0a35065608c83e9072d02ce13880b2831700c41f9416f899a134c267401f803e03aa023c065008e012a0b4c0470536062a0a4c3690105051e181876a82430e6c1f340b3832a0d6c153400f8166004c00786168167182c00b8604809b01340bc817b01f602ca08fc0450c6d02ce048804d023e0ee40598121023e) (ReplayFast.packedGroup 6 0xabc2284051811a0214019800700120034028803f01110146003826701fe063c1af873b00a21174030845a80a3021c0798050810f114c227806183ae0182028c08700a2114a043c01d031a063c0308749072a0dec1d2811680a30074000818f032611fc0288385024e0e2c07a848d04360be410a8415010e038404e408d80c6101c0068495031e064404d80608113007433f4063800e018c01f8085003a06340c783b10276003202cc01d031a063c34780590d21021601980070012099c07f8445086202341fe808503aa076c1ea8438810b022404284428113034420580890886007405d40d18002086c21f8443001a0f3c0278438811b1cec217808d081602240c7835f0872007422181d70177158c224408d831e0d7c21c82b10002086c21f808d088500ce019843681530ac40464085801a018600e800a80670024003826701fe063c019801d031a018408283b080c300740c6818f0db206a436b404f832201841ac83ac80170d5419d4009809e00242228417003a001c0c68267031e010414a8039010a1a3a004c00d009e00040c78193028e002405480e50ec2018400540a981a20eac0c78193028e002e3ac801d031e002c054840b07fa0ffc05d40a9803a063c09d840507f602a4201400b8eb200740c6818f0761002602780070082063c1af8193028e00740058007001210dc207826b00721a42054c039015102ee01a86908153066c34840858d22069c34b4059834a1a4a027c75f0001007623980a900020f6410e800d009e06340c7835500b2021423081ad051207541ce83c3079a02ec00e82a9059a122c3ad84288177013c0c6818f010a02ec0d640858152099c14a83d9014201640068355009e06340c7836f03aa0e741e183cd021a007404282a902460b341478436824702a4006844502aa117a086c04f031a063c1b780bb815207b202cc00d06aa02a400083d90436013c02c839d07860f3405d848f08fa0aac166828f087d02ee00083d9043a013c0c6819301760eec23d40bb809e02a402c818f033607a438240a980020f6410e81930436013c0c6818f01520f541dd848908f6121c0cd81d70e0902a623981d5001a013c0c1409b83aa104402c404f801a026c08680a900c2094c0bf817d000204ec20584390436076c02783ff087e110c19483cf04be10c41de82fb075e070c196821301760944219409b81361002054c3ad013705fc0be810d000202a409181530436057421f84390886026c217415d82461d84000810d02a60bf4097837c82a7102c097840c8247048c00083f102970cf419a83148247099c1f78294821b02641ec40eb80c210e2072c2fb02a500060008462817b0b9c1728370800302f423b8479084e0004211800d062e039c16740bd88f20c5c23b800108e611e423780df059d01f6148815d01c901660eb81df090100760c7819100b1000603e849700020864249847308920a44216801d02c6003204dc2b105e9007606f82f1031e06441ef80e5003a121420481d5082102160c7819100c20d64208819908d901f6239800100fa106c2158219084a003414880e702c60b0400e842903aa075c1ea842080eb0a3c03a407d88e6090c000821900fa124422380850906018422a800d012704bc2b0408584860d1c06f825b07820ea423484f50ac20444087809a80fb000410c847304860d1c06f825b077e0f2c1de83af07820edc1d4807d087e003427a8561086a024c04283fd0e2600cc054843903ae02f404d832b060e0c8a054c18f00c20d7c226409b83ae06da042c3f904860d1c06f825b030e0684130843280fb006c006407583be1d3a00dc16309e90006239841308f2000400684f502ca11da000c00b000e0024135842b01c611e41a3818d0326000409383c104b608cc108400188f2063c0c9846b05d2038c1a3818d03260844119825b07820f8c000807d08b100061c580e30002026c044841c8003038c1a3824f03f206340c98011042208cc12d83bd0792006c03a808506c6061c20f83f7083a02a4000876c803700440fc841f058610740b9830d029605d43b6812304ea01dc00d810d01d602141b383788587063c0c982f105e60b0a238c13d015911b60c7819103d207b402cc05903a5104e0058007001209aa067c0cf0681053e17d814e86fb0554225431b86fa0c6a207c471033611b21ffc43f033610e21ecc757086d0f560c78191074d0036005800700120032129c24f04a611fa161c41d028e1092030c2c300c10f3e0cd8329055d01860c7819100c2074a1d6c3ad027604bc1ff43ad87fa04d421743ab831e064415b81d2874f0adc0e542e180c20eb20f9c2e103e50c0e1818578825700c40954383897a04ec2e0436b870615ea098c36b0b2a04c425a43898712128a181c52509ea15fa142c1e705ad02c6142830301610e8612180df07a901f6044815f00f90e262b381350aa50e0e162813f0282128a1bfc5490b9217dc27a85f886eb04f409d84be827f12d409f856686d316942cb81330b910d861b08131025e12da1b0c597027612ba0ddc1bb06d20d8209fc13f0b850dae09d812f09590da6098812f09710d86258813b0b350d7602c805303790d6602c82b703ce0eaa187c28f06a2077c1ec42278542089c0df42fd85f612aa16ec241015902e605380b884af055c1b5411d823a0112040c25705f9))) (q (q (ReplayFast.packedGroup 6 0x37e06f83c6805b05ec0164079840a01e2082c1310711034e1b08569094a04d42aa408f834a1bba034c5f50e8e034a02ec05d00d2023c1cc801e811f01a402e82fb0ebe023a080c2d105a6026a054c5c7048614d2049c0a90125023e1f9804080bb023c034839900ba0ecc0a8408f811e01a402e83b309ad023e02e806900820ecc1f9405d80d201741cc808f052d0176034805d03fa04040b9405d80d20174080808680bb041403482d100ba0102082c2bf00d207f40808301052d02d60ff81a10e6902a60da816102ce173a049c56b0b16059426e4081809a0424081860680df013431d81050c1101a605a806900da01bc25482d30c220e64035829704fa014c040406f87de01a403680b501f6079c149861100d60524037800103aa0e64054821701e61c4c07a874702be13ec04984e4815302a40d7406f87de02d407d806900da079c149861100d605240bb800105a60c440ea818b038604fc10b80f30d2a1bc408286da80d301a40ac8069016a050c39d835702a603d43a3806f03aa02a410d80d389f6055427740a98e8e02a409c81fb043a076c0aa80930b2101be05a806902861cec1ab815301ea1d1c14980910662077403781f102e2034c10d821705ee141c0b787310d86083439c40d38e8e02a410e80f301a60c9c08f81550b5d034e06986de823f0c9c0eb8561025e167a054c50902be141427780a909c903d62ae8567035e055c0c640d3835e04e40fd8103030501be0a982d9056601ba05dc5830b02157c054855480d302d404881430e7602ec0ea81e700d2047c14b827b040e04fc09181990376084410c81ef01a603d40c886488247093412581ef0432133208fc0b50176079c0ea809102861cec09f8217049a066407785bb06ca177a05dc0b501760a5c13e835f0952077419881430e7601bc0f8822f023e03d410340bb816a050c39d83570526054c16c82b3017603440ee81c3034e01bc0b880f5023f170419381230e5103d607a85a1023e16ba037c35d00de06f20c6c21b09b502d60d8818f016a014c12e40b5831e0e6438981b1031e081c16b8091073207541d981130e7e13841f781a9040608040c68195052202d4396418f836205640c783ef076908062f683b90b89063e0d882d700ce01a40ea83b3031e0a1439d80d3014202ac125813f043203cc37886db0e5a041c0e1413f840204e2069c7530bb60104110813f050609dc05740818442020419c80d28227044c306405381d2014c39e420782b2070a101c5350a4a04bc297418b8316026c114824a84030ee40fd41fd8e061cea058c20301621ccc04141fb8b5216542de82310b7107c6289824a83b703bc11f82410a8d035e034806701ad0206040810c834b1ba40d286ea81bb037408c40f381e6179c2ef823b0a81070e18185668377178c00e85bb0a7a178400d85de836f059c0b0853a836b146427e406f80de1d4a0d8c35707660c520d7c55d0af215cc2a980a90aed06ae2bc81830acd06a61cc871304ba16fa09cc5af0bca168411885d881a70c7413b8214818f083409c40a5818e034c05241a783e2092a047c7030601014e029808e833f0d2c186406b818e035403541878006061a017c02f033d068610480828163020c10682028103020417f80b08337126c25b84c509ea131a07ac0f506c906660cc819b0412082c391419b8e3e083439741998d6a1ac410386b2832b065435e866f03521b020cac195036a069c33641958cd606bc35b4193854204320c8c1230b81063e19b833f05a906362ee86a08317092c1268001041d061e002805a80df03a403741858142028c06b417f818e0354037417d827a04cc2ce41758456026a0b9c2fd052e09ec2554171800208ba0afc4fd09e2137408f84e682bb0adc13c415383ce1d02062c0c50649015e1f4874b093900b6074805701ad00a6016802901ad04ae140812b0975020e04181530d8e081c35c415383f607f435f408384021b22017c083005d052604182da80f7020c03d414781060f9209fc083065d0436041834081af020c06b4101804a0fd2041c10d04de020a03bc265052901c63a1839f00e201dc16f839304e61d0c09c83a302be040209cc74300320522091c4ed0a69045e001803e821b095407fc0f50bde179c11e854081eb03d42a382370a7d03d611c82430bd103ce0798241036103ce29f82350a7903ae139820706420a6c0c240e7855a0022017c02f063d038e13f82948003000418c405b8002016a047c001011d036600081708157000405540d180020b8a02ac00100a9033e00082bc8177000435740b1800209a204ec28d05d5026e06680ce80fb0bcc03e409781c60c3a046c3550699022606c8244810f025c1104085851a0b32031c163051a0022030c00101d201b43b3877280b303641c7816a80a3006413982c6809f062c05884aa806706ec09c401d8b0a149c2b484f50b11003609f837506d500261a98194800311cc000801d001a04f4004401d801a002400e80eb00020b14226401d83820004162801d031a099c0c781e9052a06aa004c001003a0e42003c3570ec50006031800900660214028804f080e001c13380ff00020a542268057029604b2027c061001a013c003803f03d60162030c001000e099c07f801d031e0d7c39d800d025e112c227845301ce0d540eb825f07ce0f040a983b70436) (ReplayFast.packedGroup 6 0xefc1e5836d077a0e342da8317014e022c0b6816b01720e1c3aa8089008a0e041e9401f805a060400f8068810f021c2e3406b816600ec0358243010d00ee01d8524816704fc2bc40878be604f42bf406b81521702003c57d000e02ec0434007800e15f40358087898204ec2e2406b800e15f402e85f1027a171201dc03b0a85001e003814b07e20182003c00d000e01860998064804f02440134055801e00b40518146804f018402a8023005a009c29185b080c30154011802d007e0084069405580aa0184088811280c3018402a86790206044a030c055021e044a02ac0550226045408486d280ab19c4344810b022500ce03b80cf0065013e15b80f7024500c6071803107ba12ea015c2b700560e9a026c06103d9003e048800f009a013c03580bf058a035c059805504e2021a059c06b0c2602cc30a40d78c6602cc31a40558c46193432f80550c8902fe0bd8032816701340bc817b020605142ad80b3093d013e027800e80d7019c0354029817e00a200ac35301b9004600a80110032199206ac13b0965034e08283eb001902161a58084819b00b401940c984e20f42058c749016100ae13e802a818f017415d406d805a01b2055c0ab06a60d242f940ab8b860d142e340a1830e00fa040c0670102010a04dc09b02c2059c2db409b89f2058c27b407b807203841a9828f0b5a01ea03fc03900fd004e14c870300250096012803e812b0244009408b862e0e82041c0670a45020601681ec80f704f40b0811880e7022c2c3406d804601b2033c02d0045018602e851a807f008c016803e80b704bc0f44005800a00fa029c211012901462a181df0a8100ee09e8534805b00ec0bf803b01d21d440168053032e028401d80e9013201740ee825903b2018403980650df61a9c063870e807700b402e81d5032e00ec0bd800f00ce016c31d86410c3a014431c406780ca06aa01dc05d03d2027c02e803b03d2014c05080e904b2019c10d807b02a60c44189830904f2012203dc05d0076014c05080e9005a065c033821b060a0264055807b048e03cc041815101021bfc38a87170d561c44136807880b701340bd810302a2187c106864e809f18ec02d8640807700ec0168745043d00ee029803b0142019c02e81e9013e03e40168299009e026c055811f00ca18fa04dc299048e03cc0ac872d0de2041c36d404f83aa0174016815900ca04c2024c1d30092013c04d40c185160c2a05dc05d0531013e11681be805f02ec2c2402d80a6030401780a102f2035c10c804f005a017410e8091019900be02980c1014200b402e821d0432024407480c901aa019c01780cd80ca0332064c05301820284016805d043a061403280c8819b0a641b740c982b218ea060c1dd01920174060821d0532033406580ab03d203fc125809f023e019438a40bd85160baa059c1350a9d01d61a88074814b062405e40718dde01c437d406f86960b2202fc1cf0976017a017c259005d017e0e681cb00be03f201ac51f0486134200ec28d0595005e146874e8027005c0d88035002e004c00e82fd00de0adc15c80f480df005c1498013006a08741ab82d903aa02cc10e821b014a052400081f300dd02ce02e82c50a4e10f4252843b0b0a162406d8564806b00d400ec013018a0fac00b821d00ba00741268198803b00740cd80d3006e19fa00bc017002602cc0ac8013002e02cc089820681670ecc255406f8492020a00bc01302e6056400980c507d6005a01ac0eb0165005e02e8297020a09f41d84013802606c400b4013802e053c02e8013001e01a4037817b0c7618240d98035028503ae09c810f02bd02ce09c815702120472009c069002e0a4c05982d102920004009805d02520412009c6f50dd219fc37b86e300260b7c075824b0de102ce00b805d024a01a408280b282bf040c333867300a219ea08ec68d0cfa014433440878636047200bc017010e0972038c6a70dca01c4387414389420ee425340178252088c0fc805d058a041400b40b38dd219fc0d986ee802f1ba437a869b0dc2005c14e80b2826315d42bc856705ba149201ac035026104e609c8103021e19da09cc68102121b3a099c05d020904c626c813509a900ae015819c825f01740f540df84c2037a091c1d1016b017c1fa402980520fd2058c3c502320f6c2fe404b8c1e012c274812f09fd020e0588083041602d2025c13d099d01060258040823f10642bd828b0af9023e0df829f0325020609c8019002e1a62025c2910262174a020c1310ad900f6091811f027a1482013c15f0e021c6435680510dcd008e01185db0ea602040a180230bb61d4c01e808100960192011c091007a009c02082a70045016e30e863900ab083403840278086176c3a9803d01021bd434d86e9002e010402a8027011e1ba431d85b106260c4413c86f7021a1b8c16f80eb0de207a411381d28097052c02d403d8102012c03282a70079012e048850d01020a6414385b0808f011c26f81330ad9011e025804682bf042c0abc6cb0d9e1a8c02886d482a7098c14a415186d21512091c1230a7104de09b8570828709e402d8064826f04dc2ac402380460394034413f8bd604f42e040d981b20742067c0cf025904e634e80150d4904ce0b2858e82630a3c145856e824714840978530823f1484099852c810301740214051841a0142037c08100dd)) (q (ReplayFast.packedGroup 6 0x1bb4374869b01561bd2005c0030016017c00a400b80020252001c001012a005400184bb03920f72001c0150016013c0e383dd00160054048827f00020adc1fa8003005e004a005c0910002002c00a81c505ad002e0038460800b001c00485c100160b1400281e108ca119c2da80db0b8d0026004801a80230024026400d80121302002c009096900060118001004a001416b8027002100160008025004e001c033802100090006051808301220004033806b05320a5c15a801700ce00ac0d1800c802f09ec15a82d30202005c18e4001804a000400c401b83c6001200bc06102ea08a40294015801a016c015400980da0024008c1d5001d002602d809f00120754016805d00520d4400a8011069e006c09e80b108e20e5c1e6845700ae010c00e8017064213aa00dc35103aa00b41a780a9029a0f041e183e3079a001c0ea85c5051a02cc196808480230054014800903aa00b400d80a9005a07540048029002a006c1a783510122019c0a683c3079a007c0db81670bae004404d401f89c6005c280401b827a058c0b0803507d9005600f8015003e00b41a780290012024403381d5006600e42da800b0022006a01cc02d012e140a019c01f005a0d3c01480090122019c0ea852d0b3a138c2c9801186e60efc1e5836d0486022c18b80a700b21cdc3aa82a501120044163401f805a00a4004805d006600ec00f83910072090c12085ca807700cc016834f001200a41a881d500ba05341e183cd007e04f401d803c807f00240ea802906a200b41a7814d07860f3401980ad007200ee1a8802d00ea138c03f8086806700b41a780290012075402e8033003e01a401d850300aa13aa01dc0970582167201cc4c9012e14b200fc01f048600f2019c02d069e0024014835103aa01740a683c1024e00e409e8033009500e600481d500520d44016834f029a0f241cd83c3079a0f1401c807509c500e600481d500520d44016834f029a0f241cd83c50782049c019c09700e6085c2cc40298052030c004805d00720234016834f03aa019412f83c1024e038c072808f00660d6c1dc85aa805300e4032803900ba054c05c803b01f612ec01482fb00b60c4c022403b801200e403381d50092023c019805d0be60ee402e85ab00de180a01cc05d0532002403381d5005a011c1dc804100de1a5a019c02d00ba0ee427f40098b8200242bc401582c20142004c03b027a00b41a781d500a20584004803300aa03c41eb85a0801300ec0288161027a0054016834f03aa176415580090512019200ac02d003600ec00a856b0b9e0a34016809300ce017414c80390d2d005601d8015005a024c0ea805d00e204f429484410afa06e41ca839707c60f3414c80630182067c01f81b9072a0f8c0cf82ef068a024419082a3016e02943904071805a024c1a781d500e2018c0044071805a0d3c04983c505520ab403883f10b4d01c6016809303aa02f200ac02d012607542c6854d0ba2180409e809d002900ee02e85cd005a0d3c02e854b0bfe00b428b857b02c206e41ca8127007201cc2fd803b0e8a16ca034c243001501960338065005a01c4024806880e3024403380070b7d0196095806500ce1452032c06500e20fc2032c05d00c901c605c814a80df00b402e860480c70a2c147857c80ab0a3c073402183aa078c01080ec80a300b400d404382c60a340318119065a048200bc34b002d00ce0b0807a8037001c28584fb0a1e1582007c007035500160f68032800302040338293000a045c021800f05a2006c00080af00a9003e007802b800e00ca007c29300ce010c10d8311022e0d5c0ea8051056e003c015405180ce0aea024c39901c900fe196806e8067024435386fb0e1e0834038402f86260c440074021856e068a00cc01906ae0b640ae802f004600fc010807d043a086c00c805d000a02441ab82d9006607d411282bb000e14ac038403381a20062017c095003300bc028802d04f2068c23a80330d4e01440198091005a09e40d184750df60064002809900ee0c14387827300f20124384402f80a200cc14a827d043605cc016807704f2028406280d9043a11d40cb86fb0dde1a1c368870f0d4e0424106802e814303140964033805a09e4066803301420312028c00700460a5413e80910359012610e821b03ed01160658048801701142658541000e14d4028800b02c21492028c0bb00a1011605d85430a8214d40168045093102ee29a805d0932150400381e1030502e602e8278816b074c17080b4801f0184000800e81670d0c18640ab82d20ddc064408f805a01740ad802d00ba05840aa84f280f704f403d40878b7615d401685df00ba021c288816106fd021e077802d0a0e15d42dd816105d9003e007808e80fb003c0c2406b801e051a030c00f021901160a081e5030500ee0708256803f05f409b401b801e0522006c0c703b1001e0038061013e016a003c00700da0032003c061000e027c02d83e0800f00ec003805d0036007c2e3846708ca01741c182c501be14d200dc05d00360e0a01dc03b0666001c18281c309ae143201dc007060a05640e1805d0706006c25a807d0b51006e09d84c30036126200fc0d50b69001e00f800d000e018404f806100b6049200fc05d010e019c030803b015600b4003811b00da0e640ea834f016601ac0a683c90736007c2e184fb029a) (ReplayFast.packedGroup 2 0xe00240018001000e024400a800503820b14340868b0d0a02ac33040058016000c0008095002a00440488007000a02d42304005802e004c002800b03aa06c4007803702c6003200bc00100620252009c003002a07040488007058a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11694 : (runProg 5 (evenMask 217) (s11694,get4 s11694 0) p11694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h36 h38 h82 h86 h88 h90 h94 h100 h102 h108 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u86 (R u82 Z1107 82) 86) 94)
  have u70 := (R u94 (R u86 (R u82 Z1119 82) 86) 94)
  have u118 := (R u94 (R u86 (R u82 Z1120 82) 86) 94)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u92 := (R u94 (R u90 (R u82 Z1325 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u122 := (R u94 (R u90 (R u82 Z1332 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s11694 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z2144,(R (R Z4016 u38 38) u102 102),(R (R Z5871 u112 112) u126 126)⟩,⟨(R Z480 u26 26),(R u113 Z2632 113),Z4640,(R Z6796 u88 88)⟩,⟨(R Z969 u81 81),(R u127 Z3062 127),(R Z5010 u96 96),(R Z7528 u88 88)⟩,⟨(R Z1629 u30 30),Z3522,(R Z5285 u84 84),(R Z1629 u30 30)⟩⟩,⟨⟨(R u65 Z115 65),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z4160 u78 78),(R Z6156 u74 74)⟩,⟨(R u108 Z600 108),(R u113 Z2743 113),(R (R Z4773 u84 84) u96 96),(R (R Z6979 u70 70) u92 92)⟩,⟨Z1133,Z3194,(R (R Z5058 u78 78) u84 84),(R Z7649 u92 92)⟩,⟨(R Z1814 u100 100),Z3635,(R (R (R Z5477 u38 38) u102 102) u112 112),(R Z1814 u100 100)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z2361,(R (R Z4237 u84 84) u112 112),(R (R Z6398 u88 88) u122 122)⟩,⟨(R u79 Z742 79),(R u127 Z2850 127),(R (R Z4874 u38 38) u102 102),(R Z7142 u74 74)⟩,⟨Z1202,(R u127 Z3263 127),(R (R (R (R Z5161 u38 38) u78 78) u102 102) u112 112),Z1202⟩,⟨Z1977,Z3760,(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),Z1977⟩⟩,⟨⟨(R u79 Z346 79),(R u49 Z2524 49),Z4464,(R (R Z6717 u70 70) u88 88)⟩,⟨(R u15 Z764 15),(R u113 Z2955 113),(R Z4935 u84 84),(R (R (R Z7399 u85 85) u88 88) u92 92)⟩,⟨Z1411,Z3378,(R Z5245 u84 84),Z1411⟩,⟨(R u36 Z2048 36),Z3854,(R (R Z5800 u38 38) u102 102),(R u36 Z2048 36)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2154,(R Z4048 u126 126),(R Z5982 u92 92)⟩,⟨(R u15 Z518 15),Z2647,(R Z4660 u112 112),(R Z6803 u88 88)⟩,⟨Z978,Z3093,(R (R Z5023 u38 38) u102 102),(R Z7546 u88 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3560,(R (R Z5297 u84 84) u126 126),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u65 Z126 65),Z2331,(R Z4180 u78 78),(R Z6242 u89 89)⟩,⟨(R u15 Z632 15),Z2806,(R Z4781 u84 84),(R (R Z7089 u74 74) u88 88)⟩,⟨(R (R Z1177 u85 85) u88 88),(R u63 Z3234 63),(R (R (R Z5069 u78 78) u84 84) u112 112),(R Z7669 u92 92)⟩,⟨(R u36 Z1822 36),Z3654,(R (R (R Z5599 u38 38) u96 96) u102 102),(R u36 Z1822 36)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R Z4252 u84 84) u126 126),(R Z6478 u92 92)⟩,⟨(R u79 Z747 79),Z2880,(R (R Z4910 u78 78) u96 96),(R (R Z7169 u74 74) u122 122)⟩,⟨Z1345,(R u63 Z3268 63),(R Z5175 u78 78),Z1345⟩,⟨Z2016,Z3764,(R Z5735 u96 96),Z2016⟩⟩,⟨⟨Z397,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R (R Z4520 u38 38) u96 96) u102 102),(R (R Z6734 u74 74) u88 88)⟩,⟨(R u79 Z789 79),Z2977,Z4963,(R (R Z7502 u88 88) u92 92)⟩,⟨Z1465,Z3420,(R (R Z5261 u84 84) u96 96),Z1465⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z3866,(R (R (R Z5810 u38 38) u102 102) u126 126),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2187 u74 74) u122 122),(R Z4080 u96 96),(R Z6038 u70 70)⟩,⟨(R u79 Z543 79),(R u36 Z2667 36),Z4688,(R Z6820 u92 92)⟩,⟨Z988,(R u108 Z3105 108),Z5039,(R Z7553 u88 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3596,(R (R Z5434 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u65 Z130 65),Z2347,(R Z4204 u84 84),(R Z6290 u122 122)⟩,⟨Z676,(R u63 Z2826 63),Z4810,(R (R Z7108 u74 74) u92 92)⟩,⟨Z1188,(R u127 Z3248 127),(R Z5099 u78 78),Z7750⟩,⟨(R u36 Z1830 36),Z3683,(R (R Z5623 u38 38) u102 102),(R u36 Z1830 36)⟩⟩,⟨⟨(R u15 Z320 15),(R u63 (R u15 Z2420 15) 63),Z4348,Z6534⟩,⟨(R u79 Z751 79),Z2891,(R Z4919 u78 78),(R Z7313 u88 88)⟩,⟨(R (R Z1390 u89 89) u92 92),(R u63 Z3272 63),(R (R Z5211 u84 84) u96 96),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2028,Z3813,(R (R (R Z5749 u96 96) u112 112) u126 126),Z2028⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R u49 Z2547 49),(R (R Z4600 u38 38) u102 102),(R Z6765 u88 88)⟩,⟨Z917,(R u63 Z3024 63),(R Z4987 u112 112),(R (R Z7508 u88 88) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3460,(R (R (R Z5267 u84 84) u96 96) u126 126),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2115,Z3880,(R (R Z5814 u38 38) u102 102),Z2115⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u108 Z2272 108),Z4116,(R Z6088 u70 70)⟩,⟨Z565,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z4759 u38 38) u78 78) u102 102),(R (R (R Z6887 u70 70) u74 74) u88 88)⟩,⟨(R Z1046 u22 22),(R u127 Z3162 127),(R Z5052 u112 112),(R (R Z7565 u88 88) u122 122)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z3618,(R Z5458 u96 96),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩⟩,⟨⟨(R u36 Z161 36),Z2352,(R Z4224 u84 84),(R (R Z6350 u88 88) u89 89)⟩,⟨(R Z695 u30 30),(R u127 Z2841 127),(R Z4856 u96 96),(R Z7131 u74 74)⟩,⟨Z1192,(R u127 Z3253 127),(R (R Z5145 u78 78) u96 96),(R Z7829 u122 122)⟩,⟨(R Z1894 u38 38),Z3721,(R (R (R Z5717 u38 38) u96 96) u102 102),(R Z1894 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),(R u127 (R u79 Z2447 79) 127),(R (R Z4436 u38 38) u102 102),(R Z6562 u118 118)⟩,⟨(R u15 Z759 15),(R (R Z2909 u88 88) u118 118),(R (R Z4926 u84 84) u96 96),(R Z7334 u92 92)⟩,⟨Z1401,Z3317,(R (R Z5221 u84 84) u126 126),Z1401⟩,⟨(R u36 Z2036 36),Z3831,(R (R (R Z5792 u38 38) u102 102) u112 112),(R u36 Z2036 36)⟩⟩,⟨⟨(R u1 Z415 1),(R u113 Z2621 113),(R (R (R Z4620 u38 38) u102 102) u126 126),Z6776⟩,⟨(R (R Z964 u81 81) u84 84),(R u127 Z3050 127),(R Z5000 u93 93),(R Z7522 u88 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3505,(R (R (R (R Z5281 u38 38) u84 84) u102 102) u112 112),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2136,(R Z3906 u84 84),(R Z5851 u126 126),Z2136⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2145,Z4020,Z5891⟩,⟨(R Z483 u26 26),(R u113 Z2633 113),Z4644,(R Z6797 u88 88)⟩,⟨Z975,(R u127 Z3063 127),(R (R Z5011 u96 96) u126 126),(R (R Z7530 u88 88) u122 122)⟩,⟨(R Z1630 u30 30),Z3524,(R Z5292 u84 84),(R Z1630 u30 30)⟩⟩,⟨⟨(R u65 Z116 65),(R (R u108 (R Z2294 u100 100) 108) u112 112),(R Z4164 u78 78),(R (R Z6162 u74 74) u118 118)⟩,⟨(R u108 Z609 108),Z2755,(R (R (R Z4775 u38 38) u84 84) u102 102),(R (R Z7054 u74 74) u88 88)⟩,⟨Z1148,(R Z3200 u30 30),(R (R (R Z5062 u78 78) u84 84) u96 96),(R (R Z7651 u92 92) u122 122)⟩,⟨(R Z1815 u100 100),Z3637,(R (R Z5478 u38 38) u102 102),(R Z1815 u100 100)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z2364,(R (R Z4240 u84 84) u112 112),(R Z6436 u89 89)⟩,⟨(R u79 Z743 79),(R u127 Z2852 127),(R (R (R Z4875 u38 38) u102 102) u126 126),(R Z7154 u74 74)⟩,⟨(R Z1259 u26 26),(R u63 Z3265 63),(R (R (R Z5162 u38 38) u78 78) u102 102),(R Z1259 u26 26)⟩,⟨Z2002,Z3761,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2002⟩⟩,⟨⟨Z353,(R u113 Z2530 113),(R (R (R Z4480 u38 38) u93 93) u102 102),(R (R Z6719 u70 70) u92 92)⟩,⟨(R u15 Z765 15),(R (R Z2961 u89 89) u122 122),(R Z4955 u96 96),(R (R (R Z7489 u88 88) u89 89) u92 92)⟩,⟨Z1412,Z3412,(R (R (R Z5247 u84 84) u93 93) u96 96),Z1412⟩,⟨(R u36 Z2049 36),Z3860,(R (R (R Z5801 u38 38) u102 102) u126 126),(R u36 Z2049 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2155,(R Z4056 u84 84),Z5990⟩,⟨(R u15 Z519 15),(R u36 Z2664 36),Z4664,(R (R Z6804 u88 88) u118 118)⟩,⟨Z979,(R Z3095 u44 44),(R (R (R Z5025 u38 38) u102 102) u112 112),(R Z7548 u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3575,(R (R Z5308 u84 84) u112 112),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u65 Z127 65),Z2340,(R Z4184 u78 78),(R Z6246 u92 92)⟩,⟨(R u79 Z657 79),(R u63 Z2814 63),(R Z4802 u96 96),(R (R Z7091 u74 74) u88 88)⟩,⟨(R (R Z1179 u85 85) u88 88),(R u63 Z3238 63),(R (R Z5070 u78 78) u84 84),(R Z7670 u92 92)⟩,⟨(R u36 Z1824 36),Z3661,(R Z5605 u96 96),(R u36 Z1824 36)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R (R Z2398 u78 78) u102 102) u112 112) u126 126),Z4320,(R Z6480 u92 92)⟩,⟨(R u79 Z748 79),Z2882,(R (R (R Z4912 u38 38) u78 78) u102 102),(R (R Z7307 u88 88) u89 89)⟩,⟨Z1364,(R u63 Z3269 63),(R (R Z5187 u78 78) u112 112),Z1364⟩,⟨Z2024,Z3765,(R (R Z5737 u96 96) u126 126),Z2024⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R u49 Z2542 49),(R Z4548 u96 96),(R Z6738 u74 74)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z2989 u26 26),(R Z4965 u126 126),(R (R Z7503 u88 88) u92 92)⟩,⟨(R Z1470 u30 30),Z3434,(R (R (R Z5264 u84 84) u96 96) u112 112),(R Z1470 u30 30)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z3868,(R (R (R Z5811 u38 38) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2214 u44 44),(R (R Z4088 u38 38) u102 102),(R (R Z6050 u70 70) u89 89)⟩,⟨(R u79 Z544 79),Z2678,(R Z4692 u126 126),(R Z6822 u92 92)⟩,⟨Z989,(R u108 Z3114 108),(R Z5047 u112 112),(R (R Z7556 u88 88) u122 122)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3613,(R (R Z5443 u93 93) u96 96),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z141,Z2348,(R (R Z4208 u84 84) u93 93),(R (R Z6298 u85 85) u89 89)⟩,⟨Z682,(R u127 Z2834 127),(R (R (R Z4840 u38 38) u93 93) u102 102),(R (R Z7114 u74 74) u92 92)⟩,⟨Z1189,(R u127 Z3249 127),(R (R Z5116 u78 78) u96 96),Z7755⟩,⟨(R u36 Z1831 36),Z3684,(R Z5647 u112 112),(R u36 Z1831 36)⟩⟩,⟨⟨(R u79 Z328 79),(R u63 (R u15 Z2421 15) 63),(R Z4356 u112 112),Z6538⟩,⟨(R u79 Z752 79),Z2902,(R (R Z4920 u78 78) u126 126),(R Z7317 u88 88)⟩,⟨(R Z1393 u89 89),(R u63 Z3273 63),(R (R (R Z5213 u38 38) u84 84) u102 102),(R Z1393 u89 89)⟩,⟨Z2029,Z3823,(R Z5750 u96 96),Z2029⟩⟩,⟨⟨Z406,(R u49 Z2549 49),(R (R (R Z4608 u38 38) u102 102) u112 112),(R Z6766 u89 89)⟩,⟨Z922,(R u63 Z3025 63),Z4988,(R (R Z7509 u88 88) u92 92)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3465,(R (R (R Z5277 u38 38) u84 84) u102 102),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2130,Z3881,(R (R (R Z5815 u38 38) u102 102) u126 126),Z2130⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u108 Z2278 108),(R (R Z4124 u78 78) u84 84),(R Z6106 u74 74)⟩,⟨(R Z588 u44 44),(R u49 Z2706 49),(R Z4761 u78 78),(R (R (R Z6947 u70 70) u88 88) u92 92)⟩,⟨Z1129,(R u127 Z3164 127),(R (R Z5053 u112 112) u126 126),(R Z7643 u92 92)⟩,⟨(R u36 Z1770 36),Z3619,(R Z5461 u96 96),(R u36 Z1770 36)⟩⟩,⟨⟨Z172,Z2355,(R Z4225 u84 84),(R (R Z6354 u88 88) u92 92)⟩,⟨(R u15 Z731 15),(R u127 Z2846 127),(R (R Z4868 u38 38) u102 102),(R Z7133 u74 74)⟩,⟨Z1199,(R u127 Z3254 127),(R (R Z5146 u78 78) u96 96),(R Z7839 u122 122)⟩,⟨(R Z1918 u102 102),Z3756,(R (R (R Z5718 u38 38) u96 96) u102 102),(R Z1918 u102 102)⟩⟩,⟨⟨(R u79 Z340 79),(R Z2477 u44 44),Z4440,Z6590⟩,⟨(R u15 Z760 15),(R (R Z2911 u88 88) u118 118),(R (R (R Z4928 u38 38) u84 84) u102 102),(R Z7339 u92 92)⟩,⟨Z1402,Z3324,(R (R Z5236 u84 84) u96 96),Z1402⟩,⟨(R u36 Z2037 36),Z3842,(R (R Z5793 u38 38) u102 102),(R u36 Z2037 36)⟩⟩,⟨⟨(R u65 Z447 65),(R u113 Z2622 113),Z4624,(R Z6778 u122 122)⟩,⟨(R (R Z965 u81 81) u84 84),(R u127 Z3051 127),(R (R (R Z5003 u38 38) u96 96) u102 102),(R Z7524 u88 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3510,(R (R (R Z5282 u38 38) u84 84) u102 102),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2141,Z3976,(R Z5857 u112 112),Z2141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2146,Z4028,(R Z5954 u70 70)⟩,⟨(R Z484 u26 26),(R u113 Z2634 113),(R Z4648 u126 126),(R Z6798 u88 88)⟩,⟨Z976,Z3071,(R (R Z5021 u38 38) u102 102),(R Z7532 u88 88)⟩,⟨Z1631,Z3539,(R (R Z5294 u84 84) u112 112),Z1631⟩⟩,⟨⟨(R u65 Z117 65),Z2328,(R Z4168 u78 78),(R Z6234 u85 85)⟩,⟨(R (R Z612 u74 74) u92 92),Z2764,(R Z4777 u84 84),(R (R Z7085 u74 74) u88 88)⟩,⟨Z1154,(R Z3201 u30 30),(R (R (R (R Z5064 u38 38) u78 78) u84 84) u102 102),(R Z7653 u92 92)⟩,⟨(R u36 Z1819 36),Z3639,Z5491,(R u36 Z1819 36)⟩⟩,⟨⟨(R u1 Z200 1),Z2367,(R Z4244 u84 84),(R (R Z6442 u89 89) u118 118)⟩,⟨(R u79 Z744 79),Z2859,(R Z4885 u112 112),(R Z7159 u74 74)⟩,⟨Z1343,(R u63 Z3266 63),(R (R (R Z5163 u38 38) u78 78) u102 102),Z1343⟩,⟨Z2004,Z3762,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2004⟩⟩,⟨⟨Z365,(R u113 Z2531 113),(R (R (R Z4517 u38 38) u96 96) u102 102),(R Z6721 u70 70)⟩,⟨(R u15 Z767 15),Z2966,(R (R Z4957 u38 38) u102 102),(R (R Z7494 u88 88) u89 89)⟩,⟨Z1413,Z3417,(R (R Z5251 u84 84) u93 93),Z1413⟩,⟨Z2050,Z3861,(R (R (R Z5803 u38 38) u102 102) u112 112),Z2050⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2156,Z4064,Z5994⟩,⟨(R u15 Z531 15),Z2665,(R Z4680 u112 112),(R (R Z6805 u88 88) u122 122)⟩,⟨Z980,(R Z3096 u44 44),(R (R Z5027 u38 38) u102 102),(R Z7549 u88 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3589,(R (R (R Z5309 u84 84) u112 112) u126 126),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u65 Z128 65),Z2341,(R (R Z4188 u78 78) u126 126),Z6254⟩,⟨(R u79 Z659 79),(R u63 Z2815 63),(R (R Z4804 u38 38) u102 102),(R (R Z7092 u74 74) u88 88)⟩,⟨(R Z1180 u88 88),(R u63 Z3241 63),(R (R Z5091 u78 78) u96 96),(R Z7682 u92 92)⟩,⟨(R u36 Z1825 36),Z3668,(R Z5606 u96 96),(R u36 Z1825 36)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R (R Z2400 u78 78) u102 102) u112 112) u126 126),(R (R Z4336 u38 38) u102 102),(R (R Z6486 u92 92) u118 118)⟩,⟨(R u79 Z749 79),Z2884,(R Z4916 u78 78),(R (R Z7308 u88 88) u92 92)⟩,⟨Z1366,(R u63 Z3270 63),(R (R (R Z5189 u78 78) u112 112) u126 126),Z1366⟩,⟨Z2025,Z3773,(R (R Z5747 u96 96) u112 112),Z2025⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R u49 Z2544 49),(R (R Z4592 u38 38) u102 102),(R Z6739 u74 74)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z2990 u26 26),(R Z4980 u96 96),(R (R Z7504 u88 88) u92 92)⟩,⟨(R Z1471 u30 30),Z3452,(R (R Z5265 u84 84) u96 96),(R Z1471 u30 30)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z3874,(R (R (R Z5812 u38 38) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2241,(R Z4108 u112 112),(R (R Z6054 u70 70) u92 92)⟩,⟨(R u79 Z545 79),(R (R (R Z2696 u84 84) u100 100) u114 114),(R Z4712 u112 112),(R Z6825 u92 92)⟩,⟨Z990,(R (R Z3119 u92 92) u122 122),(R Z5050 u126 126),(R Z7561 u88 88)⟩,⟨(R Z1737 u38 38),Z3616,(R (R (R Z5455 u38 38) u96 96) u102 102),(R Z1737 u38 38)⟩⟩,⟨⟨(R u36 Z159 36),Z2349,(R (R Z4212 u84 84) u96 96),(R (R Z6302 u85 85) u92 92)⟩,⟨Z689,(R u127 Z2837 127),(R (R (R Z4850 u38 38) u96 96) u102 102),(R (R (R Z7117 u74 74) u92 92) u122 122)⟩,⟨Z1190,(R u127 Z3250 127),(R (R (R (R Z5139 u38 38) u78 78) u96 96) u102 102),(R Z7758 u122 122)⟩,⟨(R u36 Z1834 36),Z3716,(R (R (R (R Z5654 u38 38) u93 93) u96 96) u102 102),(R u36 Z1834 36)⟩⟩,⟨⟨(R u79 Z331 79),(R u127 (R u79 Z2443 79) 127),Z4364,Z6556⟩,⟨(R u79 Z754 79),(R (R Z2907 u88 88) u118 118),(R Z4922 u84 84),(R (R Z7319 u88 88) u122 122)⟩,⟨Z1399,(R u63 Z3274 63),(R Z5215 u84 84),Z1399⟩,⟨Z2030,Z3829,(R (R Z5751 u96 96) u126 126),Z2030⟩⟩,⟨⟨(R u1 Z411 1),(R u49 Z2595 49),(R (R Z4612 u38 38) u102 102),(R Z6767 u92 92)⟩,⟨Z940,(R u63 Z3036 63),Z4989,(R (R (R Z7510 u88 88) u92 92) u118 118)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3467,(R (R (R Z5278 u38 38) u84 84) u102 102),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2131,Z3885,(R (R (R Z5816 u38 38) u102 102) u126 126),Z2131⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u108 Z2284 108),(R Z4140 u78 78),(R (R Z6114 u74 74) u88 88)⟩,⟨(R Z590 u44 44),(R u49 Z2707 49),(R Z4769 u84 84),(R (R Z6949 u70 70) u88 88)⟩,⟨Z1130,(R (R Z3175 u93 93) u126 126),Z5054,(R Z7645 u92 92)⟩,⟨(R Z1812 u100 100),Z3620,(R (R Z5463 u96 96) u126 126),(R Z1812 u100 100)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z2358,(R Z4227 u84 84),(R Z6362 u88 88)⟩,⟨(R u15 Z735 15),(R u127 Z2847 127),(R (R (R Z4872 u38 38) u102 102) u112 112),(R Z7134 u74 74)⟩,⟨Z1200,(R u127 Z3257 127),(R (R (R Z5158 u38 38) u78 78) u102 102),Z1200⟩,⟨(R Z1920 u102 102),Z3758,(R (R (R Z5719 u38 38) u96 96) u102 102),(R Z1920 u102 102)⟩⟩,⟨⟨(R u79 Z343 79),Z2478,(R Z4456 u112 112),(R Z6700 u122 122)⟩,⟨(R u15 Z761 15),(R u49 Z2920 49),(R (R Z4933 u84 84) u112 112),(R Z7340 u92 92)⟩,⟨Z1403,Z3326,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1403⟩,⟨Z2039,Z3847,(R (R Z5797 u38 38) u102 102),Z2039⟩⟩,⟨⟨(R u65 Z450 65),(R u113 Z2623 113),Z4628,(R (R Z6793 u88 88) u89 89)⟩,⟨(R (R Z966 u81 81) u84 84),(R u127 Z3056 127),(R (R Z5008 u96 96) u112 112),(R Z7525 u88 88)⟩,⟨Z1623,Z3517,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1623⟩,⟨Z2142,(R Z3984 u84 84),(R Z5869 u112 112),Z2142⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2153,Z4040,(R Z5974 u88 88)⟩,⟨Z512,(R u113 Z2636 113),Z4652,(R Z6799 u88 88)⟩,⟨Z977,Z3086,(R (R Z5022 u38 38) u102 102),(R Z7536 u88 88)⟩,⟨Z1659,Z3553,(R Z5295 u84 84),Z1659⟩⟩,⟨⟨(R u65 Z118 65),Z2329,(R (R Z4176 u78 78) u112 112),(R Z6238 u88 88)⟩,⟨(R u15 Z621 15),(R (R Z2776 u22 22) u38 38),(R (R Z4780 u84 84) u112 112),(R (R Z7088 u74 74) u88 88)⟩,⟨(R (R Z1176 u85 85) u88 88),(R u63 Z3233 63),(R (R Z5066 u78 78) u84 84),(R Z7657 u92 92)⟩,⟨(R u36 Z1821 36),Z3641,(R Z5504 u112 112),(R u36 Z1821 36)⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z2396 u78 78) u102 102) u112 112),(R Z4248 u84 84),(R Z6454 u92 92)⟩,⟨(R u79 Z745 79),Z2872,(R Z4888 u126 126),(R (R Z7162 u74 74) u122 122)⟩,⟨Z1344,(R u63 Z3267 63),(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),Z1344⟩,⟨Z2007,Z3763,(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),Z2007⟩⟩,⟨⟨Z386,(R u113 Z2532 113),(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z6732 u74 74)⟩,⟨(R u15 Z768 15),Z2976,(R Z4962 u112 112),(R (R Z7498 u88 88) u89 89)⟩,⟨Z1414,Z3418,(R (R (R (R Z5259 u38 38) u84 84) u96 96) u102 102),Z1414⟩,⟨Z2066,Z3864,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2066⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u108 Z2163 108),Z4072,Z6018⟩,⟨(R u79 Z539 79),(R u36 Z2666 36),Z4684,(R Z6819 u92 92)⟩,⟨Z987,(R Z3097 u44 44),(R (R (R Z5028 u38 38) u102 102) u126 126),(R (R Z7551 u88 88) u122 122)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3595,(R Z5310 u84 84),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u65 Z129 65),Z2345,(R Z4196 u84 84),(R Z6286 u118 118)⟩,⟨(R (R Z669 u78 78) u93 93),(R u63 Z2824 63),Z4806,(R (R (R Z7094 u74 74) u88 88) u122 122)⟩,⟨Z1187,(R u63 Z3247 63),(R (R (R Z5093 u38 38) u78 78) u102 102),(R (R Z7684 u92 92) u122 122)⟩,⟨(R u36 Z1828 36),Z3680,(R (R (R Z5621 u38 38) u102 102) u112 112),(R u36 Z1828 36)⟩⟩,⟨⟨(R u15 Z309 15),(R u63 (R u15 Z2411 15) 63),Z4340,(R (R Z6490 u92 92) u122 122)⟩,⟨(R u79 Z750 79),Z2885,(R (R Z4917 u78 78) u112 112),(R Z7310 u88 88)⟩,⟨(R (R Z1389 u89 89) u92 92),(R u63 Z3271 63),(R Z5209 u84 84),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2027,Z3810,(R (R Z5748 u96 96) u112 112),Z2027⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R u49 Z2546 49),(R (R Z4596 u38 38) u102 102),(R Z6745 u74 74)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u63 Z3023 63),(R (R Z4982 u38 38) u102 102),(R (R Z7505 u88 88) u92 92)⟩,⟨Z1553,Z3456,(R (R Z5266 u84 84) u96 96),Z1553⟩,⟨Z2110,Z3875,(R (R (R (R Z5813 u38 38) u102 102) u112 112) u126 126),Z2110⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u108 Z2271 108),Z4112,(R Z6062 u70 70)⟩,⟨(R u79 Z557 79),(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z4732 u126 126),(R Z6826 u92 92)⟩,⟨Z995,(R u63 Z3128 63),(R Z5051 u112 112),(R (R Z7563 u88 88) u122 122)⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),Z3617,(R Z5457 u96 96),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩⟩,⟨⟨(R u36 Z160 36),Z2351,(R (R (R Z4220 u38 38) u84 84) u102 102),(R Z6310 u85 85)⟩,⟨(R Z694 u30 30),(R u127 Z2840 127),(R Z4852 u96 96),(R Z7128 u74 74)⟩,⟨Z1191,(R u127 Z3252 127),(R (R (R Z5144 u78 78) u96 96) u112 112),(R Z7765 u122 122)⟩,⟨(R (R u36 Z1843 36) u44 44),Z3719,(R (R Z5661 u93 93) u96 96),(R (R u36 Z1843 36) u44 44)⟩⟩,⟨⟨(R u79 Z334 79),(R u127 (R u79 Z2446 79) 127),(R Z4428 u96 96),Z6558⟩,⟨(R u79 Z757 79),(R (R Z2908 u88 88) u118 118),(R Z4924 u84 84),(R Z7333 u92 92)⟩,⟨Z1400,(R u127 Z3295 127),(R Z5219 u84 84),Z1400⟩,⟨(R u36 Z2035 36),Z3830,(R (R Z5752 u96 96) u126 126),(R u36 Z2035 36)⟩⟩,⟨⟨(R u1 Z414 1),(R u49 Z2610 49),(R (R Z4616 u38 38) u102 102),Z6769⟩,⟨Z960,(R u63 Z3037 63),(R (R Z4991 u93 93) u96 96),(R (R (R Z7511 u88 88) u92 92) u122 122)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3500,(R (R (R Z5279 u38 38) u84 84) u102 102),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2133,(R Z3902 u78 78),(R Z5847 u112 112),Z2133⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R Z4144 u78 78) u93 93),(R (R Z6122 u74 74) u92 92)⟩,⟨(R Z591 u44 44),(R u113 Z2738 113),(R Z4771 u84 84),(R (R Z6972 u70 70) u92 92)⟩,⟨Z1132,Z3188,(R Z5056 u126 126),(R Z7648 u92 92)⟩,⟨(R Z1813 u100 100),Z3632,(R (R Z5473 u38 38) u102 102),(R Z1813 u100 100)⟩⟩,⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z2360,(R Z4232 u84 84),(R Z6390 u88 88)⟩,⟨(R u15 Z741 15),(R u127 Z2849 127),(R (R Z4873 u38 38) u102 102),(R (R Z7136 u74 74) u122 122)⟩,⟨Z1201,(R u127 Z3261 127),(R (R (R Z5160 u38 38) u78 78) u102 102),Z1201⟩,⟨(R Z1922 u102 102),Z3759,(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z1922 u102 102)⟩⟩,⟨⟨(R u79 Z344 79),(R Z2479 u44 44),Z4460,(R (R Z6710 u118 118) u122 122)⟩,⟨(R u15 Z762 15),(R u49 Z2921 49),(R Z4934 u84 84),Z7379⟩,⟨Z1404,Z3376,(R Z5240 u84 84),Z1404⟩,⟨(R u36 Z2047 36),Z3848,(R (R (R Z5798 u38 38) u102 102) u112 112),(R u36 Z2047 36)⟩⟩,⟨⟨Z472,(R u113 Z2624 113),(R Z4636 u112 112),(R (R Z6794 u88 88) u92 92)⟩,⟨(R (R Z967 u81 81) u84 84),(R u127 Z3061 127),(R Z5009 u96 96),(R Z7527 u88 88)⟩,⟨Z1624,Z3519,(R (R (R (R Z5284 u38 38) u84 84) u102 102) u126 126),Z1624⟩,⟨Z2143,Z3992,(R (R Z5870 u112 112) u126 126),Z2143⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11694 ok11694)
