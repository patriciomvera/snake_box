import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s38971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 7453286337776762372134) (lf 57349)) (node (lf 10920940896786378440712) (lf 981870486713860124) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7583948817) (lf 1116994970223018042) (lf 7583948817) (lf 7583948817)) (node (lf 8255332435) (lf 134155384815676) (lf 8255332435) (lf 8255332435))) (node (node (lf 111061010333835) (lf 900827138327379996) (lf 990889780730888242) (lf 111061010333835)) (node (lf 1499191) (lf 9150566931048665137180) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 8043708269816829296716) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 8560036922513145774088) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838659603) (lf 117660831105108) (lf 990910671452045372) (lf 5838659603)) (node (lf 516143) (lf 1135039055815114792) (lf 516143) (lf 516143)) (node (lf 138553297944732) (lf 1044940126038065160) (lf 138553297944732) (lf 138553297944732)) (node (lf 974959) (lf 828753594659684364) (lf 974959) (lf 974959))) (node (node (lf 990879889489084564) (lf 7527091316375616405520) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1044953874296258696) (lf 9298077846437966217268) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129453998121) (lf 1004418176765280294) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 9002758786880050085908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 873778601320824964) (lf 3178857) (lf 1044926379994873894) (lf 873778601320824964)) (node (lf 16174669969) (lf 9297969746852769595420) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668972429395) (lf 9150503900445091135552) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867109) (lf 1004423677276291154) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9731956871) (lf 927848737299611694) (lf 9002956961756329164850) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 864791188308672552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221000) (lf 9298276018015710412876) (lf 136354006221000) (lf 136354006221000)) (node (lf 136904835801273) (lf 801715507710803976) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563860617) (lf 6420169578360718196752) (lf 9002983994349209714758) (lf 14563860617)) (node (lf 1728707) (lf 900815588623450158) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 12818284556) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 972875381952888844) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 7600923328666862616592) (lf 1269903) (lf 1269903)) (node (lf 120410416439435) (lf 7379535399074901999670) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117020816129425608) (lf 122608834625578) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3309875) (lf 7969795161945964691476) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617434119) (lf 3408249) (lf 9003056034351061729318) (lf 2617434119)) (node (lf 133603213615283) (lf 7379562406379015110684) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852433491) (lf 9298140903429819285568) (lf 7852433491) (lf 7852433491)) (node (lf 1135043461982863588) (lf 1099005867393450088) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1543675923) (lf 963877534855512118) (lf 1098979471933276216) (lf 1543675923)) (node (lf 16711622839) (lf 918839882200645672) (lf 16711622839) (lf 16711622839)) (node (lf 138003407790235) (lf 1117024657037197396) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980598971) (lf 74774038937608) (lf 16980598971) (lf 16980598971))) (node (node (lf 972878685320429704) (lf 837748699420753936) (lf 1098989367538319434) (lf 972878685320429704)) (node (lf 127008023109831) (lf 7527091336166825705524) (lf 127008023109831) (lf 127008023109831)) (node (lf 860261) (lf 860278798225293332) (lf 860261) (lf 860261)) (node (lf 17248952513) (lf 127550328635404) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319069) (lf 7896125277042280857616) (lf 1319069) (lf 1319069)) (node (lf 59928551710733) (lf 9298059833138968330294) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788193594314408012) (lf 1004418177570586674) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3350935) (lf 972858889278554132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 945866977925742634) (lf 79791760605864921497911300)) (node (lf 64325524332597) (lf 918820091528314908) (lf 64325524332597) (lf 64325524332597)) (node (lf 47834326425623) (lf 9298086864632337252424) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880247) (lf 6789068426640514777096) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509573) (lf 1080973874818842696) (lf 990893080339775544) (lf 46731190509573)) (node (lf 35738222026781) (lf 112155823800360) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241820749) (lf 1004393985495842824) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658288700) (lf 8560280116893024223240) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 8855220860888101011472) (lf 1098999263142969436) (lf 1286173)) (node (lf 57729259986953) (lf 8043645206227906461748) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1044940126843371540) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 990910671452045324) (lf 3244301) (lf 3244301))) (node (node (lf 56628540137479) (lf 8043744265628499492880) (lf 56628540137479) (lf 56628540137479)) (node (lf 5302214727) (lf 7896071256936496496698) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 1004423675531460664) (lf 16040911023) (lf 16040911023)) (node (lf 3260743) (lf 9002956945263654748180) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3244381) (lf 9002812839971183280166) (lf 155655)) (node (lf 10994736881380117200906) (lf 7379481341585722294300) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 630801) (lf 9298239979323086733370) (lf 630801) (lf 630801)) (node (lf 16846332147) (lf 1004423676470984774) (lf 16846332147) (lf 16846332147))) (node (node (lf 42333143965709) (lf 963877533110681628) (lf 7453376416366379712562) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 9298275991627431346204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401673) (lf 981896874993287244) (lf 5973401673) (lf 5973401673)) (node (lf 136905775554777) (lf 74770817564680) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237127) (lf 136352529055828) (lf 1044956066809086012) (lf 1237127)) (node (lf 1564847) (lf 7379517380278345973806) (lf 1564847) (lf 1564847)) (node (lf 1827035) (lf 1098983321566609416) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 1044926379994693644) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 8855256889685120040976) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 963869282075836468) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807456308923179341512744) (lf 1044957720237375526) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506473) (lf 909808493555695636) (lf 3506473) (lf 3506473)))) (node (node (node (lf 73733) (lf 3260781) (lf 8560181054193896308774) (lf 73733)) (node (lf 16174817425) (lf 7527091322972686172188) (lf 16174817425) (lf 16174817425)) (node (lf 133605361344659) (lf 8043708263219759530048) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 1004423677678944344) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13892706443) (lf 900827139937992756) (lf 8560280139982768406578) (lf 13892706443)) (node (lf 66524279136309) (lf 100061195714600) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626206978123) (lf 1117005965339295822) (lf 67626206978123) (lf 67626206978123)) (node (lf 9187586568371679461560) (lf 7453313342881852227592) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942549) (lf 7084252365015470014480) (lf 9003056051943247773766) (lf 14563942549)) (node (lf 1459221259950292996) (lf 918829987132964910) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1990885) (lf 115461539381260) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 101159096745996) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564823) (lf 8855301925681393827856) (lf 1564823) (lf 1564823)) (node (lf 8043708269824413548682) (lf 9297996782744185028662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255283307) (lf 122610042732586) (lf 8255283307) (lf 8255283307)) (node (lf 3359031) (lf 9002812830075578630164) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 1098976173398310954) (lf 10134560903)) (node (lf 1089973376620331187) (lf 8043645193033766928412) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 7852466261) (lf 7600977402648716738632) (lf 7852466261) (lf 7852466261)) (node (lf 1135041812513980596) (lf 747672307484426248) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570453523) (lf 927848738104918074) (lf 7969903268128231079992) (lf 5570453523)) (node (lf 16711688377) (lf 1080969471201902632) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029609626) (lf 9150666044325327929434) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 8560181037701221892104) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 927820693310341136) (lf 8560280157574954451026) (lf 6107144219)) (node (lf 8486430125394151096454) (lf 7084387492795500675124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 860285395295158292) (lf 16443580645) (lf 16443580645)) (node (lf 3195139) (lf 1044943972181000204) (lf 3195139) (lf 3195139))) (node (node (lf 1581217) (lf 9298077826646756917264) (lf 1581217) (lf 1581217)) (node (lf 7315496973) (lf 7896134305132256542774) (lf 7315496973) (lf 7315496973)) (node (lf 7584211023) (lf 1044957721042681906) (lf 7584211023) (lf 7584211023)) (node (lf 3473729) (lf 1098959680723976212) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110510650499207) (lf 878297594512916496) (lf 1098997064119549994) (lf 110510650499207)) (node (lf 11363716799950764785684) (lf 9150503880653881835548) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12618104419557713690646) (lf 1117002666804412488) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9150697582724241866934) (lf 7969660047360073564168) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981059645553156114) (lf 112163272949836) (lf 1098979471933669432) (lf 10182981059645553156114)) (node (lf 68723570860061) (lf 113255335444520) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241755165) (lf 1004400582565707784) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245789) (lf 9003056017858387312648) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129505521677) (lf 7379508356586416799760) (lf 51129505521677) (lf 51129505521677)) (node (lf 7047159881) (lf 7527172400960118521908) (lf 7047159881) (lf 7047159881)) (node (lf 16040911015) (lf 122605479493652) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 1044956066809085964) (lf 3178773) (lf 3178773))) (node (node (lf 127005875364007) (lf 9150566924451595370512) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 7527172404258653405242) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 1098983324787834936) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490127) (lf 9002983966861419020308) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 8117396146029278461990) (lf 1138821)) (node (lf 11745419407) (lf 9297942725255005323292) (lf 11745419407) (lf 11745419407)) (node (lf 925713) (lf 900825484228100160) (lf 925713) (lf 925713)) (node (lf 16577880243) (lf 1004418179181199434) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797112474236461066) (lf 109964249595944) (lf 9002902918560800620594) (lf 9887797112474236461066)) (node (lf 101717107859607) (lf 864790088797028392) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 8043744298613848326220) (lf 8120901717) (lf 8120901717)) (node (lf 141303956283625) (lf 74774038790152) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 1117010368419266646) (lf 1099005860212703292) (lf 14429642899)) (node (lf 96718788228421268288241696) (lf 9297996778346138517550) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 761889) (lf 105014500835340) (lf 761889) (lf 761889)) (node (lf 2056431) (lf 101158828195852) (lf 2056431) (lf 2056431))) (node (node (lf 188431) (lf 7379535378184181071888) (lf 188431) (lf 188431)) (node (lf 12175328519691929477130) (lf 8855401024664405458996) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 136904835915977) (lf 1099000915765919782) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260715) (lf 1044916484390076436) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000343173) (lf 3441009) (lf 909818391442309158) (lf 10000343173)) (node (lf 92484965266054652776169490) (lf 9297978754052024352796) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970752647314) (lf 963875879145603136) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434676543674628493180980) (lf 1098997069152944216) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7600842263877932630150) (lf 981891933230809140) (lf 9003056040948131495986) (lf 7600842263877932630150)) (node (lf 35737953542185) (lf 864793387331960872) (lf 35737953542185) (lf 35737953542185)) (node (lf 12765696388745191309338) (lf 9298239990318203011150) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8389615723) (lf 8560117987306438590472) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416458889) (lf 702640712344371216) (lf 945866979670638666) (lf 12416458889)) (node (lf 47834057990151) (lf 963865983540953134) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892547) (lf 120959097602060) (lf 1892547) (lf 1892547)) (node (lf 1056881) (lf 990893079265738764) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627507527822) (lf 7600959357463881646096) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1679437) (lf 864791189650931766) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 12818677802) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 7969822183543728963604) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 1098979471933243434) (lf 13355835527)) (node (lf 1482805) (lf 7527172387765978988572) (lf 1482805) (lf 1482805)) (node (lf 6241820693) (lf 8855355999663247949896) (lf 6241820693) (lf 6241820693)) (node (lf 8121147447) (lf 891787497707765768) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 918841539252813888) (lf 8560235107285029503032) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 927851479636181032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869901) (lf 122606687084582) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084797) (lf 7969939270536971042824) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12550643867) (lf 1080943082922639376) (lf 8560280160873489334360) (lf 12550643867)) (node (lf 598087) (lf 8855274923874838855732) (lf 598087) (lf 598087)) (node (lf 7449944167) (lf 105013293056020) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 990902974870536204) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 8855364976076177129488) (lf 417827) (lf 417827)) (node (lf 59929625468941) (lf 1135007169977679926) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 1099000916571226162) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 7748542319452104507412) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490069641) (lf 900827137522073616) (lf 134148204101674) (lf 13490069641)) (node (lf 134702591025331) (lf 8855364982673246896156) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 9298122893429356281928) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621122649) (lf 9002677715489687502856) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10537312403) (lf 1080976073842098252) (lf 972888576092618812) (lf 10537312403)) (node (lf 68723570810909) (lf 131948912214056) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718491165) (lf 122604673794056) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153060609606975708) (lf 828743699054886924) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569869) (lf 7896017190651223769104) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028745) (lf 8043681235024925491252) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266164902) (lf 860285396503117862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 1099005860212703244) (lf 3326229) (lf 3326229))) (node (node (lf 126455515504774) (lf 810733698323644444) (lf 126455515504774) (lf 126455515504774)) (node (lf 1071978770998018190) (lf 9298059835337991585850) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 122609640030268) (lf 16175194345) (lf 16175194345)) (node (lf 3293523) (lf 1044916484659019796) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 891803990382575654) (lf 1204359)) (node (lf 1581231) (lf 7527082315773431414812) (lf 1581231) (lf 1581231)) (node (lf 63227757764691) (lf 9298059838636526469184) (lf 63227757764691) (lf 63227757764691)) (node (lf 9224480056519836713138) (lf 122609103372362) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 131948911853603) (lf 909824988512075826) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 1080962874132037672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136903762043081) (lf 9150566957436944203852) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905641238713) (lf 7305712368694143107080) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10134659209) (lf 1117024662070427760) (lf 8117513257211776352326) (lf 10134659209)) (node (lf 17248559289) (lf 9150449847353957941294) (lf 17248559289) (lf 17248559289)) (node (lf 942181) (lf 105015306240012) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 134148203560972) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 9150422809263519252496) (lf 1319055) (lf 1319055)) (node (lf 129207314784459) (lf 9150666023434607001652) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803273) (lf 122607894986794) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457327) (lf 801722101559345172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3277173) (lf 9002983976757023670310) (lf 1006706695)) (node (lf 102816619602099) (lf 837755298235498524) (lf 102816619602099) (lf 102816619602099)) (node (lf 48933972369429) (lf 1135012667535818816) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028069) (lf 1099000919389798492) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140957193) (lf 900827140072210486) (lf 972878680487854136) (lf 1140957193)) (node (lf 106115288719541) (lf 1080966172666970152) (lf 106115288719541) (lf 106115288719541)) (node (lf 138003542139083) (lf 1135024762163740756) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 945830694041911304) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302433935496) (lf 9297861653864642740240) (lf 9002983996548232970314) (lf 828750302433935496)) (node (lf 127007486189767) (lf 1135002771931168814) (lf 127007486189767) (lf 127007486189767)) (node (lf 1089999768121016514) (lf 12818677772) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050865) (lf 111055640952844) (lf 17249050865) (lf 17249050865))) (node (node (lf 270365) (lf 9150485859658302554128) (lf 270365) (lf 270365)) (node (lf 7315497035) (lf 7527172402059630149686) (lf 7315497035) (lf 7315497035)) (node (lf 68727060930667) (lf 860288695843356722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506491) (lf 9002839851673342902292) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7248248874) (lf 7305658333200028598407)) (node (lf 33538661834773) (lf 8855337961075482624028) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 7896134315027861192776) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 74774038544392) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 927851487487967304) (lf 8560262128882793775160) (lf 14161240211)) (node (lf 137451705688242) (lf 1080973869248479272) (lf 137451705688242) (lf 137451705688242)) (node (lf 68725718605909) (lf 122604673400840) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366077) (lf 8117540244724680163336) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 7379481334988652527632) (lf 9003056061838852423768) (lf 12550627467)) (node (lf 5973286983) (lf 7527136372163099492404) (lf 5973286983) (lf 5973286983)) (node (lf 7449927751) (lf 1004418175557320724) (lf 7449927751) (lf 7449927751)) (node (lf 3260681) (lf 972892974139195404) (lf 3260681) (lf 3260681))) (node (node (lf 1368103) (lf 981863889644453904) (lf 1368103) (lf 1368103)) (node (lf 14765629642) (lf 7379562422871689527354) (lf 14765629642) (lf 14765629642)) (node (lf 16175194287) (lf 945860937456959544) (lf 16175194287) (lf 16175194287)) (node (lf 3293509) (lf 7969939277134040809492) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033271307) (lf 963877532305375248) (lf 8560118010396182773810) (lf 5033271307)) (node (lf 12416622741) (lf 1080949679992766492) (lf 12416622741) (lf 12416622741)) (node (lf 8191327264458147414166) (lf 9150666034429723279432) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 747672308961034248) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147990677) (lf 963883583041880142) (lf 990907372917112892) (lf 12147990677)) (node (lf 11658900736126696718364) (lf 1117010363385823272) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 139103053766813) (lf 945860934235734024) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 972858889278226444) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736230924) (lf 9297969740255699828752) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128107668906121) (lf 918833285667848244) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129454243881) (lf 105014501015590) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359007) (lf 7748380189865518874644) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241161) (lf 900805692213231644) (lf 57727112241161) (lf 57727112241161)) (node (lf 647241) (lf 9298077849736501100602) (lf 647241) (lf 647241)) (node (lf 7852679251) (lf 127558314950716) (lf 7852679251) (lf 7852679251)) (node (lf 3359063) (lf 91263491981350) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 8117369124431514189862) (lf 90117)) (node (lf 1333122668064743432) (lf 1080949679992406044) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 630857) (lf 1135009369000935482) (lf 630857) (lf 630857)) (node (lf 8255332403) (lf 1004413780866187334) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944059559947) (lf 918841536836894748) (lf 1044932977064640562) (lf 15944059559947)) (node (lf 31339772796967) (lf 9298140883638609985564) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973401685) (lf 8855365009061525962828) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445145505848) (lf 747672312182259720) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838659591) (lf 119859854393428) (lf 1044953867785797692) (lf 5838659591)) (node (lf 1581247) (lf 1135043453861691432) (lf 1581247) (lf 1581247)) (node (lf 1135028616763637916) (lf 1044957718224109576) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 14093889000144529899582) (lf 91263491948556) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 120957017759898) (lf 819734302656217104) (lf 120957017759898) (lf 120957017759898)) (node (lf 127557845983368) (lf 927840484922605620) (lf 127557845983368) (lf 127557845983368)) (node (lf 66527500509225) (lf 1004421475300212774) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375401) (lf 828743699055067156) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1089541) (lf 3211625) (lf 91266713354278) (lf 1089541)) (node (lf 1581201) (lf 6863008536317934354460) (lf 1581201) (lf 1581201)) (node (lf 12470512451469814947858) (lf 9298077853035035983936) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 68727597867093) (lf 1044957723190165586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11745239183) (lf 107214061338670) (lf 8117540267814424346674) (lf 11745239183)) (node (lf 1515577) (lf 900819985864507432) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 963883575726997582) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360920) (lf 9002812823478508863496) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14564139159) (lf 6641530507245635469328) (lf 8560280150977884684358) (lf 14564139159)) (node (lf 5704884297) (lf 8855337970971087274030) (lf 5704884297) (lf 5704884297)) (node (lf 13060808272824844976162) (lf 14965768204) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 2105473) (lf 1044932977064558604) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 864770298930003984) (lf 1564827) (lf 1564827)) (node (lf 129206509461643) (lf 7527109351664846848054) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117024664621465800) (lf 122609103093802) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326259) (lf 8117369114535909539860) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764917767) (lf 3424633) (lf 1098969576329019430) (lf 4764917767)) (node (lf 133602810945683) (lf 7527136358968959959068) (lf 133602810945683) (lf 133602810945683)) (node (lf 5704933397) (lf 9150666030031676768320) (lf 5704933397) (lf 5704933397)) (node (lf 9298276040563618513076) (lf 134153237332076) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3422724115) (lf 1080971125167358006) (lf 7748524324844804292664) (lf 3422724115)) (node (lf 12953526453) (lf 927847081589604392) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675210) (lf 1135039055815114836) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 1098953083654209544) (lf 16846315739) (lf 16846315739))) (node (node (lf 972878685320413320) (lf 864770297587630096) (lf 8117540285406610391122) (lf 972878685320413320)) (node (lf 118211393151111) (lf 819754093865517108) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852630117) (lf 1004393986301149204) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344281792) (lf 7248248844) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 10805813393) (lf 8043699229632225706000) (lf 10805813393) (lf 10805813393)) (node (lf 761933) (lf 918834385179476022) (lf 761933) (lf 761933)) (node (lf 13429788191944845590604) (lf 972882534818578482) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3375425) (lf 990873288056471572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205152082650513412) (lf 112163272884259) (lf 1098993765584617514) (lf 9740205152082650513412)) (node (lf 64325255864341) (lf 7896125283639350624284) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104419557713788998) (lf 963880277192114248) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781975) (lf 666607515668217864) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 1135017070347386952) (lf 9003002001051137835064) (lf 46732801187861)) (node (lf 68723839311931) (lf 1080976068271767592) (lf 68723839311931) (lf 68723839311931)) (node (lf 8389369941) (lf 105012487602184) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672121417788) (lf 990866692060708872) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944730714125) (lf 9150368766067990708240) (lf 1099005860212736104) (lf 15944730714125)) (node (lf 729161) (lf 8855301945472603127860) (lf 729161) (lf 729161)) (node (lf 15638257863) (lf 1044957719029415956) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 1044953867785797644) (lf 3260685) (lf 3260685))) (node (node (lf 88859811084653856798556166) (lf 8855401004873196158992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 8855301948771138011194) (lf 7449731143) (lf 7449731143)) (node (lf 16040714415) (lf 1044940129259290680) (lf 16040714415) (lf 16040714415)) (node (lf 3162443) (lf 8117540251321749930004) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 828753594928267302) (lf 155659)) (node (lf 1433647) (lf 783712102706954268) (lf 1433647) (lf 1433647)) (node (lf 925769) (lf 9298276008120105762874) (lf 925769) (lf 925769)) (node (lf 16443662547) (lf 1044957722384859206) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887580933094851559428) (lf 981891931620196380) (lf 8117459203021131530290) (lf 9887580933094851559428)) (node (lf 101717107957927) (lf 95663149137960) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 1080976068271833164) (lf 8120901719) (lf 8120901719)) (node (lf 136905775554745) (lf 891787497708011528) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1499287) (lf 138551552344148) (lf 120953527566396) (lf 1499287)) (node (lf 1581121) (lf 7084387489496965791790) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 1099000913752653832) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 91266713174028) (lf 2105567) (lf 2105567))) (node (node (lf 270359) (lf 9150404794865009737744) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 1080962874132299828) (lf 50033081278475) (lf 50033081278475)) (node (lf 108807751456828358694338600) (lf 105014501408806) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522857) (lf 945837291111530516) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3309933) (lf 891803992932794406) (lf 1409392645)) (node (lf 131954281660560) (lf 819740899725983772) (lf 131954281660560) (lf 131954281660560)) (node (lf 1089990970954113218) (lf 8855365002464456196160) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389332) (lf 1044957723592818776) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 918841538447507508) (lf 990889781804892210) (lf 11745222791)) (node (lf 35737953558569) (lf 1080963973643681832) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696388745191374922) (lf 8855401038958056620110) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445854497302006923448) (lf 7748461248061741924360) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12416360585) (lf 7379400270195359711248) (lf 1098987168515063878) (lf 12416360585)) (node (lf 1459221260487163908) (lf 8855355985369596788782) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1876163) (lf 122609640030220) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 909828284765110284) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826967) (lf 9150449830861283524624) (lf 1826967) (lf 1826967)) (node (lf 8634004080183119200394) (lf 7379562420672666271798) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742795) (lf 122610311200810) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 828743699323617300) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 101159096746026) (lf 11208302727)) (node (lf 1089971177462849682) (lf 8855301932278463594524) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5973385237) (lf 918844280784126024) (lf 5973385237) (lf 5973385237)) (node (lf 1135043461982748852) (lf 801715503818178568) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10134659219) (lf 963877535123947578) (lf 909828287046959160) (lf 10134659219)) (node (lf 1116998273120780468) (lf 1116998268757737512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956382669815962) (lf 9298276025712291807322) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 891787500258377736) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 79170474672144) (lf 9003002015344788996178) (lf 6107389979)) (node (lf 8486466154191170060422) (lf 7379535397975390371892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908965) (lf 1004400583371014164) (lf 1908965) (lf 1908965)) (node (lf 3219847) (lf 108858899480588) (lf 3219847) (lf 3219847))) (node (node (lf 12953329809) (lf 927820693713305616) (lf 12953329809) (lf 12953329809)) (node (lf 7315628109) (lf 9150512902146787754038) (lf 7315628109) (lf 7315628109)) (node (lf 7584210991) (lf 97863783145522) (lf 7584210991) (lf 7584210991)) (node (lf 3506497) (lf 8560181044298291658772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13490004103) (lf 878301992559493136) (lf 1098999263142838314) (lf 13490004103)) (node (lf 11363716799950966136852) (lf 9298077833243826683932) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 119311441748167) (lf 1135017065582329928) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 8117233999950018412552) (lf 2039929) (lf 2039929))) (node (node (lf 10182981059645083369476) (lf 963882483530252364) (lf 990900775847247932) (lf 10182981059645083369476)) (node (lf 35738221977629) (lf 1080977167783411752) (lf 35738221977629) (lf 35738221977629)) (node (lf 8389369885) (lf 860288693024784392) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719069) (lf 1098953083654602760) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 7527082309176361648144) (lf 33537050976269) (lf 33537050976269)) (node (lf 5973286921) (lf 7600959377255090946100) (lf 5973286921) (lf 5973286921)) (node (lf 16577781959) (lf 1099000914557960212) (lf 16577781959) (lf 16577781959)) (node (lf 3227925) (lf 120953527566348) (lf 3227925) (lf 3227925))) (node (node (lf 127005875298439) (lf 9150666003643397701648) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071978770998051014) (lf 900822185693216826) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084186217) (lf 1099000916973879352) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342673) (lf 8560280123490093989908) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 8560118003799113007142) (lf 1204357)) (node (lf 16040452263) (lf 6862999529118679597084) (lf 16040452263) (lf 16040452263)) (node (lf 12396716463577138528272) (lf 7896107289032050409536) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16846315731) (lf 1004421477716131914) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797112474035109892) (lf 112163272884264) (lf 7748542335944778924082) (lf 9887797112474035109892)) (node (lf 135802102669479) (lf 900818886352863272) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 8855401037858544992332) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956283609) (lf 1098953083654062088) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159239) (lf 1135024766928781398) (lf 134148204101692) (lf 12282159239)) (node (lf 11806492703664705601568) (lf 7379562416274619760686) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1585337443753328672) (lf 122606686879756) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2056415) (lf 4026875916) (lf 2056415) (lf 2056415))) (node (node (lf 10551816850932691550222) (lf 7527109330774125920272) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 120410416455883) (lf 9150548929844295155764) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803301) (lf 105015306240042) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309867) (lf 81371108556820) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122437) (lf 3482023) (lf 9002956955159259398182) (lf 1122437)) (node (lf 92487031319406406334308386) (lf 7084387479601361141788) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8929206034056095482002) (lf 981890277923520576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 1099000919121363032) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 1080962874132037667) (lf 1098976173398786098) (lf 1187857)) (node (lf 66524816023605) (lf 900822184887795752) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 981902372551442516) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 828737105475076104) (lf 8389615707) (lf 8389615707))) (node (node (lf 14563942537) (lf 8043483056850111528976) (lf 9002956974950468698186) (lf 14563942537)) (node (lf 12027736546106405347334) (lf 981880382318870574) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1990891) (lf 122610311200780) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 1044936275599491084) (lf 8657969217) (lf 8657969217))) (node (node (lf 1318945) (lf 900799095949033488) (lf 1318945) (lf 1318945)) (node (lf 630859) (lf 8855301946572114755638) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 14966161450) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 8117396136133673811988) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 111055640952874) (lf 11208417415)) (node (lf 33538930286643) (lf 7600959364060951412764) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327672045589) (lf 9150503904843137646664) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 909801896485683208) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 927848738507571264) (lf 945857084065988664) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 109956800512040) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369947) (lf 122608834625599) (lf 8389369947) (lf 8389369947)) (node (lf 70926889558125) (lf 8117513223126915891208) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 1116971880478474256) (lf 990910672525819992) (lf 14698127515)) (node (lf 5973286983) (lf 9150422829054728552500) (lf 5973286983) (lf 5973286983)) (node (lf 7986815079) (lf 122605479100436) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 1044946171204288524) (lf 3318163) (lf 3318163))) (node (node (lf 1482885) (lf 9150512881256066826256) (lf 1482885) (lf 1482885)) (node (lf 14765629642) (lf 9150666024534118629430) (lf 14765629642) (lf 14765629642)) (node (lf 16175194347) (lf 105015708975160) (lf 16175194347) (lf 16175194347)) (node (lf 3195205) (lf 7969903248337021779988) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900799099506311300) (lf 918841536031588368) (lf 828760191998033970) (lf 900799099506311300)) (node (lf 12148170901) (lf 9150512887853136592924) (lf 12148170901) (lf 12148170901)) (node (lf 135804116164807) (lf 8855419050058031251528) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 747672307753074696) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12147925139) (lf 1117004870861127756) (lf 990902974870536252) (lf 12147925139)) (node (lf 11658630518499585720348) (lf 136347495596072) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 105181121517887267174711324) (lf 891817738707189768) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 140754468946140) (lf 81367887151116) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 85837127663781805736280084) (lf 8043591143241168617488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 128107668906183) (lf 8855337974269622157364) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1004400584578973734) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 134148204101644) (lf 3391773) (lf 3391773))) (node (node (lf 126456052375686) (lf 819740897712603164) (lf 126456052375686) (lf 126456052375686)) (node (lf 8781650092016033906830) (lf 918836584202731578) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 118760074313788) (lf 17248952553) (lf 17248952553)) (node (lf 3342675) (lf 9003056024455457079316) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 945847186716327974) (lf 1597575)) (node (lf 1433745) (lf 810733700471226396) (lf 1433745) (lf 1433745)) (node (lf 63228026200147) (lf 7600977398250670227520) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 1099000918181838922) (lf 2007157) (lf 2007157))) (node (node (lf 5301723147) (lf 131954482479144) (lf 7969939293626715226162) (lf 5301723147)) (node (lf 9076653869361651925158) (lf 1116991671687872552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 9298140910026889052236) (lf 14564384969) (lf 14564384969)) (node (lf 136905641107641) (lf 7748434226463977652232) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416376981) (lf 1135039060579942512) (lf 9002956972751445442630) (lf 12416376981)) (node (lf 1153027620231119008) (lf 9298023799943902789678) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 827427) (lf 122607492284428) (lf 827427) (lf 827427)) (node (lf 2023615) (lf 828760191729549324) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 9297996761853464100880) (lf 1564833) (lf 1564833)) (node (lf 120410282221707) (lf 9298239976024551850036) (lf 120410282221707) (lf 120410282221707)) (node (lf 9150666052579048063176) (lf 12818284586) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506479) (lf 7305712375291212873748) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3309941) (lf 8560280133385698639910) (lf 1543577607)) (node (lf 100617462112403) (lf 8855274910680699322396) (lf 100617462112403) (lf 100617462112403)) (node (lf 6241820755) (lf 8855401031261475225664) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028021) (lf 127556167499880) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956873) (lf 918841538581725238) (lf 990893079265771576) (lf 9731956873)) (node (lf 12416639157) (lf 1116994970222805032) (lf 12416639157) (lf 12416639157)) (node (lf 121510733373595) (lf 1080983764853276756) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 972852292208787464) (lf 16980599027) (lf 16980599027))) (node (node (lf 972865490509791368) (lf 783705503087001616) (lf 990902975944425546) (lf 972865490509791368)) (node (lf 113812943986823) (lf 6863008549512073887796) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876069) (lf 14966161420) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 115454224334860) (lf 17249050817) (lf 17249050817))) (node (node (lf 4362346513) (lf 9298059812248247402512) (lf 4362346513) (lf 4362346513)) (node (lf 5167996941) (lf 900819986669961270) (lf 5167996941) (lf 5167996941)) (node (lf 110016824881924623630630988) (lf 1004403883919212594) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3244349) (lf 891794094777925652) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1122313) (lf 3383707) (lf 134148203708458) (lf 1122313)) (node (lf 64325524299827) (lf 9150485866255372320796) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106587207) (lf 8043708267617806041160) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 1098953083653816328) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 109964249694280) (lf 972878681830260792) (lf 14161436819)) (node (lf 1126004372998078618) (lf 1117002666804314152) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398294557) (lf 860268901815189512) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329235005) (lf 8560262102494514708488) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 7527055287578597376016) (lf 1098997064119713880) (lf 14698111115)) (node (lf 7047028807) (lf 7600923348458071916596) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 972882532805312532) (lf 7986798663) (lf 7986798663)) (node (lf 3326217) (lf 990907372917112844) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 1080943082922999824) (lf 30239724216359) (lf 30239724216359)) (node (lf 14765629642) (lf 7527136375461634375738) (lf 14765629642) (lf 14765629642)) (node (lf 16040943823) (lf 1004418177973239864) (lf 16040943823) (lf 16040943823)) (node (lf 3342661) (lf 8117513229723985657876) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033517067) (lf 981891930814890000) (lf 9002839868166017318962) (lf 5033517067)) (node (lf 16443187381) (lf 1116978477548601372) (lf 16443187381) (lf 16443187381)) (node (lf 9076798002144061571222) (lf 9298239987019668127816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950943320) (lf 7305658325498614562824) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12147925125) (lf 981897981551394894) (lf 1044950569250865212) (lf 12147925125)) (node (lf 532543) (lf 1080983764853276712) (lf 532543) (lf 532543)) (node (lf 139103053652125) (lf 1004418174752014344) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056887) (lf 1044916484389896204) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230805) (lf 6863008529720864587792) (lf 121506572230805) (lf 121506572230805)) (node (lf 127557845983430) (lf 7896125296833490157620) (lf 127557845983430) (lf 127557845983430)) (node (lf 66527500754985) (lf 122606687060006) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440927) (lf 7969741118750436147220) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999369) (lf 918820090991149084) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198289) (lf 927843783457488954) (lf 5302198289) (lf 5302198289)) (node (lf 7852679219) (lf 12818677820) (lf 7852679219) (lf 7852679219)) (node (lf 3408215) (lf 1044926379994726438) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 8560090982201348735014) (lf 155653)) (node (lf 10994736881380318601250) (lf 1116978477548240924) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7583932489) (lf 9150566947541339553850) (lf 7583932489) (lf 7583932489)) (node (lf 7718199347) (lf 1004418178912763974) (lf 7718199347) (lf 7718199347))) (node (node (lf 42332338626571) (lf 927848736091652124) (lf 97863783120946) (lf 42332338626571)) (node (lf 93696104730989123407855654) (lf 9150666010240467468316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 9150512914241415659596) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643749955257345633878072) (lf 9002758780282980319240) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5838921751) (lf 131948912214051) (lf 118754504278076) (lf 5838921751)) (node (lf 1564859) (lf 8855247898978539700270) (lf 1564859) (lf 1564859)) (node (lf 1135028616763637916) (lf 105012488142856) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105595) (lf 909818389160312844) (lf 2105595) (lf 2105595))) (node (node (lf 120956816408724) (lf 7896026197850478526480) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663051) (lf 8855364995867386429492) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205487820872) (lf 1004423674323501094) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424553) (lf 81367887331348) (lf 3424553) (lf 3424553)))) (node (node (node (lf 872488965) (lf 3178861) (lf 1098969576328626214) (lf 872488965)) (node (lf 1974465) (lf 7084369465202851627036) (lf 1974465) (lf 1974465)) (node (lf 12470512453668838203410) (lf 927847081992372288) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 68727597867061) (lf 122609640243282) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 981891932828155950) (lf 972875383295377458) (lf 13892722831)) (node (lf 35737953558581) (lf 918834384642424872) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398278219) (lf 981897974504915022) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 828737102253850632) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805747849) (lf 6715317483540607893520) (lf 9003002008747719229510) (lf 10805747849)) (node (lf 1459221260487196744) (lf 9150485876150976970798) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1892581) (lf 108864469516300) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 97863783038988) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 7896071233846752313360) (lf 1826971) (lf 1826971)) (node (lf 129207314768011) (lf 8855274924974350483510) (lf 129207314768011) (lf 129207314768011)) (node (lf 1117024664621449416) (lf 122609640030250) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3375413) (lf 8560090972305744085012) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 97860561813546) (lf 4765048839)) (node (lf 133602945163411) (lf 7600923335263932383260) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158293) (lf 9298239982621621616704) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863540) (lf 134155384815724) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5570207763) (lf 900827140340645946) (lf 7969885253729721565240) (lf 5570207763)) (node (lf 136902151184565) (lf 105558753935400) (lf 136902151184565) (lf 136902151184565)) (node (lf 8191345281055680184474) (lf 1135043453861691476) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 7969885227341442498568) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 900799095143464976) (lf 972892975481421906) (lf 1269787)) (node (lf 8486466157489772093634) (lf 8855256909476329340980) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893029) (lf 105013292908564) (lf 893029) (lf 893029)) (node (lf 3162371) (lf 134148203708428) (lf 3162371) (lf 3162371))) (node (node (lf 12953329821) (lf 8855355968876922372112) (lf 12953329821) (lf 12953329821)) (node (lf 893005) (lf 8855355989767643299894) (lf 893005) (lf 893005)) (node (lf 13429788193594314358860) (lf 1004421476105519154) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3408193) (lf 1044916484390223892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205152083120300036) (lf 878287698908119056) (lf 1044953867785797674) (lf 9740205152083120300036)) (node (lf 64325524299797) (lf 8043699236229295472668) (lf 64325524299797) (lf 64325524299797)) (node (lf 12617969311018801217558) (lf 981894675970031688) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16577781943) (lf 7305577260705321746440) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931262867980292) (lf 927853686511222860) (lf 1044936275868319800) (lf 10182836931262867980292)) (node (lf 33539064504349) (lf 1117004865827602472) (lf 33539064504349) (lf 33539064504349)) (node (lf 6241820701) (lf 122604673646600) (lf 6241820701) (lf 6241820701)) (node (lf 114852565098911132447113276) (lf 9003001974662858768392) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 18143888187405) (lf 6862999522521609830416) (lf 18143888187405) (lf 18143888187405)) (node (lf 860233) (lf 9150449850652492824628) (lf 860233) (lf 860233)) (node (lf 15638257831) (lf 81371108728852) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 118754504278028) (lf 3293453) (lf 3293453))) (node (node (lf 88859811120682653817520134) (lf 9150548910053085855760) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920480632667160590) (lf 9150449853951027707962) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8855513644349823500462) (lf 105015709368376) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3195211) (lf 8560262109091584475156) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 9518673074317735018500) (lf 3375457) (lf 7305739406784581795878) (lf 9518673074317735018500)) (node (lf 11142328850567594852366) (lf 8855220867485170778140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 598033) (lf 7527172407557188288576) (lf 598033) (lf 598033)) (node (lf 16443662515) (lf 122608834936902) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000833945388945089052676) (lf 1080971123422527516) (lf 8560181060790966075442) (lf 81000833945388945089052676)) (node (lf 101717107957911) (lf 819754091852234792) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 1117004865827668044) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 909801896485928968) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1761431) (lf 981902379597906006) (lf 1098999263142838332) (lf 1761431)) (node (lf 11806208975238779568160) (lf 8855274920576303972398) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827023) (lf 105013292728332) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 1098969576328445964) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 9297978747454954586128) (lf 221207) (lf 221207)) (node (lf 12175256455500821782538) (lf 1116991671688134708) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136905372803303) (lf 122606687453222) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162411) (lf 972858889278406676) (lf 3162411) (lf 3162411)))) (node (node (node (lf 106501) (lf 3342701) (lf 9002902911963730853926) (lf 106501)) (node (lf 1466419) (lf 8855256896282189807644) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 9150512907644345892928) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389300) (lf 118760074477656) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706439) (lf 107214463991860) (lf 9003001997752602951730) (lf 13892706439)) (node (lf 66524816023607) (lf 1116992771199516712) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765561280206010400794) (lf 9150548944137946316878) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 9445854496202495295672) (lf 7969822176946659196936) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14563844233) (lf 7526974222785304559632) (lf 7969939306820854759498) (lf 14563844233)) (node (lf 1459221260487196676) (lf 927837186387722286) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1925351) (lf 118760074313740) (lf 1925351) (lf 1925351)) (node (lf 1056889) (lf 945857082320945164) (lf 1056889) (lf 1056889))) (node (node (lf 1564815) (lf 9298023783451228373008) (lf 1564815) (lf 1564815)) (node (lf 8634058123378647646346) (lf 7527136373262611120182) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742763) (lf 127556167467050) (lf 7315742763) (lf 7315742763)) (node (lf 3506487) (lf 7305739396888977145876) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 972878680487821354) (lf 13355786375)) (node (lf 1089973376486105234) (lf 9150449837458353291292) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 64327403610133) (lf 7896125307828606435400) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023543) (lf 828737101985054728) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1080971125435793466) (lf 7969939296925250109496) (lf 10403094675)) (node (lf 1531963) (lf 1135012667535654952) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 9002902895471056437256) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 963849490866176016) (lf 9003056058540317540434) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 7527109350565335220276) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2007269) (lf 860288693830090772) (lf 2007269) (lf 2007269)) (node (lf 3227907) (lf 1098987168514752524) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 7896134284241535614992) (lf 319523) (lf 319523)) (node (lf 6241755149) (lf 1080963973643927606) (lf 6241755149) (lf 6241755149)) (node (lf 7449960527) (lf 105015306715186) (lf 7449960527) (lf 7449960527)) (node (lf 3522881) (lf 891794097328144404) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9731907717) (lf 878304191582781456) (lf 127550597431338) (lf 9731907717)) (node (lf 12416622771) (lf 927827290783072284) (lf 12416622771) (lf 12416622771)) (node (lf 135804250415315) (lf 8855401035659521736776) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528440393833) (lf 8559955857719852957704) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980840616371454885892) (lf 981896874993221667) (lf 1044943972181000252) (lf 83418980840616371454885892)) (node (lf 68723839311925) (lf 1117005965339246632) (lf 68723839311925) (lf 68723839311925)) (node (lf 51132995575837) (lf 74771019038728) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153060609606975708) (lf 81366679191564) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51129237020685) (lf 7600869285471334072336) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047028745) (lf 900818887158333492) (lf 7047028745) (lf 7047028745)) (node (lf 16577781927) (lf 105014500868134) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 1098999263142838284) (lf 3277077) (lf 3277077))) (node (node (lf 100067236438150) (lf 9298239956233342550032) (lf 100067236438150) (lf 100067236438150)) (node (lf 999912930287337614) (lf 8855337977568157040698) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194665) (lf 122608834625596) (lf 7584194665) (lf 7584194665)) (node (lf 3162451) (lf 990873289130475540) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 828753598149492774) (lf 1597573)) (node (lf 131403384938639) (lf 7084360458003596869660) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 8855337980866691924032) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1004423676739420234) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474236461060) (lf 113262784528424) (lf 7969903264829696196658) (lf 9887797112474236461060)) (node (lf 100617327796375) (lf 918833285130780712) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 9150548943038434689100) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283577) (lf 6789203534629336137736) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 1080983770423492698) (lf 9002920943954426413126) (lf 14429642887)) (node (lf 11806492703664705568800) (lf 7527136368864564609070) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843877) (lf 12818137100) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 127550328487948) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 837748701165731856) (lf 1319067) (lf 1319067)) (node (lf 129206509478091) (lf 8855419039062914973748) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789388489) (lf 122607492284458) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326251) (lf 1098959680723828756) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1220741) (lf 3178869) (lf 8560262118987189125158) (lf 1220741)) (node (lf 92487031301390908245950482) (lf 7379535384781250838556) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5973385299) (lf 1080969471202066496) (lf 5973385299) (lf 5973385299)) (node (lf 136905641320629) (lf 1044957723861254236) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140973581) (lf 1116999922052169780) (lf 891813885987225656) (lf 1140973581)) (node (lf 66524279119913) (lf 918836583665713192) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139091) (lf 1080981565829988436) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 9002839845076273135624) (lf 8389615675) (lf 8389615675))) (node (node (lf 14564139169) (lf 8855139796094808195088) (lf 8117540281008563880010) (lf 14564139169)) (node (lf 12027736550504451858438) (lf 1080959575597416494) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1925315) (lf 127556167467020) (lf 1925315) (lf 1925315)) (node (lf 1056833) (lf 101162317971468) (lf 1056833) (lf 1056833))) (node (node (lf 2214830097) (lf 8043681215233716191248) (lf 2214830097) (lf 2214830097)) (node (lf 7315497035) (lf 9150449851752004452406) (lf 7315497035) (lf 7315497035)) (node (lf 16846250187) (lf 134153237332010) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 8560117993903508357140) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355901063) (lf 3506557) (lf 120952453562410) (lf 13355901063)) (node (lf 31339638579221) (lf 900805693018800156) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433429) (lf 9298077857433082495048) (lf 7852433429) (lf 7852433429)) (node (lf 7986667575) (lf 990866690986311688) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1080971125838446656) (lf 9002956965054864048184) (lf 14161207443)) (node (lf 138001260109979) (lf 963880277192015912) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869853) (lf 122609103093823) (lf 6241869853) (lf 6241869853)) (node (lf 70926889558077) (lf 945830695786921992) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627475) (lf 1134986279256391696) (lf 9003002018643323879512) (lf 12550627475)) (node (lf 7047028807) (lf 9297996781644673400884) (lf 7047028807) (lf 7047028807)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 111057922768908) (lf 3211529) (lf 3211529))) (node (node (lf 1876149) (lf 9298086833846011674640) (lf 1876149) (lf 1876149)) (node (lf 14765629642) (lf 9298239977124063477814) (lf 14765629642) (lf 14765629642)) (node (lf 16175194343) (lf 122607895019576) (lf 16175194343) (lf 16175194343)) (node (lf 3227973) (lf 909808495837659156) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138699) (lf 927848735286345744) (lf 7969822200036403380274) (lf 1138699)) (node (lf 16443154611) (lf 9298086840443081441308) (lf 16443154611) (lf 16443154611)) (node (lf 135804116066455) (lf 9150566955237920948296) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 6567788562548890320904) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626131) (lf 1135019269370642508) (lf 111057922768956) (lf 99516339626131)) (node (lf 11658900736126696767540) (lf 138546787287080) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 139103053766861) (lf 1004411577682149384) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105000128732) (lf 909808493555515404) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 85837127663781805736280076) (lf 8855247882485865283600) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119310502125705) (lf 9150485879449511854132) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642343) (lf 860288695038050342) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 6567788569145960087572) (lf 3490077) (lf 3490077))) (node (node (lf 31338833174537) (lf 837755296490520604) (lf 31338833174537) (lf 31338833174537)) (node (lf 647245) (lf 8855355991966666555450) (lf 647245) (lf 647245)) (node (lf 140753663541480) (lf 120959097602108) (lf 140753663541480) (lf 140753663541480)) (node (lf 3391829) (lf 1098959680724369428) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 972868784883204134) (lf 1204363)) (node (lf 1974447) (lf 8855247889082935050268) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 918839882737614912) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867123) (lf 972892981051457618) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301985295) (lf 900827139535339566) (lf 8117513246216660074546) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 1135006070465789992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885015) (lf 9150666036628746534988) (lf 16711885015) (lf 16711885015)) (node (lf 141303956185305) (lf 8117369107938839773192) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563860629) (lf 1135043458626453624) (lf 8560262136579375169606) (lf 14563860629)) (node (lf 1630403) (lf 7527172397661583638574) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 105015708942348) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 97860561813516) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 7379562399781945344016) (lf 1826977) (lf 1826977)) (node (lf 129206375243915) (lf 9298276004821570879540) (lf 129206375243915) (lf 129206375243915)) (node (lf 1117024664621465828) (lf 14965768234) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 7453286327881157722132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 9003001991155533185062) (lf 2617319431)) (node (lf 133602945179827) (lf 9150422815860589019164) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045651) (lf 9150548936441364922432) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641205941) (lf 127558314983528) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 87970662170760) (lf 927848737836482614) (lf 1044936275599523896) (lf 87970662170760)) (node (lf 136901614297269) (lf 1135009369000722472) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407855819) (lf 1117012562409111636) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 990866690986704904) (lf 16980599019) (lf 16980599019))) (node (node (lf 972878685320429716) (lf 810727101253877776) (lf 9003002010946742485066) (lf 972878685320429716)) (node (lf 127008023060679) (lf 7084369478396991160372) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726437) (lf 134153237331980) (lf 7315726437) (lf 7315726437)) (node (lf 17249018097) (lf 118753161871372) (lf 17249018097) (lf 17249018097))) (node (node (lf 270353) (lf 7600977371862391160848) (lf 270353) (lf 270353)) (node (lf 59929625469003) (lf 8855337975369133785142) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788193594314408036) (lf 122607492366386) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277117) (lf 909808493555843092) (lf 3277117) (lf 3277117)))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 1044943972181000234) (lf 40134926016521)) (node (lf 64324987412501) (lf 9298059818845317169180) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 8855365006862502707272) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130743) (lf 666607514460258312) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 963880284506996808) (lf 9002983986652628320312) (lf 7748434236364146507923)) (node (lf 137451705688218) (lf 1135017065582231592) (lf 137451705688218) (lf 137451705688218)) (node (lf 51133398229021) (lf 1004384089891045384) (lf 51133398229021) (lf 51133398229021)) (node (lf 68726792364093) (lf 972852293551194120) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 783705505637187600) (lf 1044956067077619804) (lf 14698373275)) (node (lf 4899528713) (lf 864790090139303988) (lf 4899528713) (lf 4899528713)) (node (lf 6912794663) (lf 1004421474092253204) (lf 6912794663) (lf 6912794663)) (node (lf 3178765) (lf 115455969345548) (lf 3178765) (lf 3178765))) (node (node (lf 56628003282983) (lf 1116971880478834704) (lf 56628003282983) (lf 56628003282983)) (node (lf 1802445) (lf 7600923351756606799930) (lf 1802445) (lf 1802445)) (node (lf 16040943791) (lf 972882535221231672) (lf 16040943791) (lf 16040943791)) (node (lf 3162439) (lf 8560235087493820203028) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624270987) (lf 1080971122617221136) (lf 945853783786094642) (lf 13624270987)) (node (lf 16443154581) (lf 1134992876326518812) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002144061472918) (lf 9298276015816687157320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950943288) (lf 7969741112153366380552) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 810733704834072708) (lf 1080977173353726030) (lf 115455969345596) (lf 810733704834072708)) (node (lf 516155) (lf 1117012562409111592) (lf 516155) (lf 516155)) (node (lf 138553297944780) (lf 1004421473286946824) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007735) (lf 81371108376588) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 7084369458605781860368) (lf 121506840682645) (lf 121506840682645)) (node (lf 118760746303624) (lf 8855355988668131672116) (lf 118760746303624) (lf 118760746303624)) (node (lf 66528037642313) (lf 1004411579695415334) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490079) (lf 8117315071340380995604) (lf 3490079) (lf 3490079))) (node (node (lf 1333096278779019272) (lf 85767544438812) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 925775) (lf 9150512904345811009594) (lf 925775) (lf 925775)) (node (lf 7986896979) (lf 14966161468) (lf 7986896979) (lf 7986896979)) (node (lf 3424599) (lf 6789203551122010554406) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3490139) (lf 801732000385220646) (lf 90119)) (node (lf 10994736874783047434250) (lf 1134992876326158364) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 925773) (lf 9150666026733141884986) (lf 925773) (lf 925773)) (node (lf 16577896691) (lf 1004421477447696454) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559941) (lf 107212853379100) (lf 1098976173398392882) (lf 15944059559941)) (node (lf 93696104730989123407855638) (lf 9298239962830412316700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 963882476215369804) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775554793) (lf 828737101985300488) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237139) (lf 131954482479188) (lf 1098997064119550012) (lf 1237139)) (node (lf 1564855) (lf 9150395804158429397038) (lf 1564855) (lf 1564855)) (node (lf 138553297830044) (lf 122604674187272) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105591) (lf 990883183660941324) (lf 2105591) (lf 2105591))) (node (node (lf 120957017759892) (lf 8043600150440423374864) (lf 120957017759892) (lf 120957017759892)) (node (lf 50033081294923) (lf 9150512901047276126260) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205487820840) (lf 1044940128051331110) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457321) (lf 891794094777778196) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 7969885243834116915238) (lf 1409359877)) (node (lf 1974417) (lf 7379517370382741323804) (lf 1974417) (lf 1974417)) (node (lf 120410953375891) (lf 7896134310629814681664) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 1099000918718709842) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 11745222795) (lf 1080971124630487086) (lf 9002983983354093436978) (lf 11745222795)) (node (lf 31339772813353) (lf 927841584031383592) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278171) (lf 1080977167783460942) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302812229816) (lf 7305739390291907379208) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416458901) (lf 6862891436130552741904) (lf 1044943972449714246) (lf 12416458901)) (node (lf 1459212463857270788) (lf 9298059828740921819182) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1925349) (lf 122608834625548) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 1098976173398310924) (lf 1056893) (lf 1056893))) (node (node (lf 1237135) (lf 8043645186436697161744) (lf 1237135) (lf 1237135)) (node (lf 8634058124478226456770) (lf 9150422830154240180278) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925227) (lf 118760074313770) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 801722104780570644) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 97863783039018) (lf 9597689991)) (node (lf 837769598330101906) (lf 864776895999770652) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 6241853525) (lf 9298276011418640646208) (lf 6241853525) (lf 6241853525)) (node (lf 1117027414004498612) (lf 666607512983797768) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5570256915) (lf 918841538850160698) (lf 8560181064089500958776) (lf 5570256915)) (node (lf 16711622837) (lf 981890277923356712) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 9150666042126304673878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 8117459179931387346952) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 918813493921382416) (lf 9002984000946279481426) (lf 3959660571)) (node (lf 7896134315035445444742) (lf 9150404814656219037748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 958565) (lf 122605478952980) (lf 958565) (lf 958565)) (node (lf 3187075) (lf 972886377069330444) (lf 3187075) (lf 3187075))) (node (node (lf 1319057) (lf 9150503874056812068880) (lf 1319057) (lf 1319057)) (node (lf 630797) (lf 9150503894947532996662) (lf 630797) (lf 630797)) (node (lf 1957999) (lf 1044940128856637490) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 81371108704276) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9731907719) (lf 107212047712272) (lf 118754504278058) (lf 9731907719)) (node (lf 11363716799950966136882) (lf 8855355975473992138780) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 12618104419557713788950) (lf 1080973869248577608) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577650871) (lf 7748299118475156291592) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 112155823800355) (lf 9003056044246666379320) (lf 10182981046450943836164)) (node (lf 68723570860085) (lf 1135019264605519912) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389369933) (lf 860285394489851912) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792886373586534460) (lf 1044909887589253128) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537319477269) (lf 7084360451406527102992) (lf 33537319477269) (lf 33537319477269)) (node (lf 598025) (lf 9298023803242437673012) (lf 598025) (lf 598025)) (node (lf 16040911047) (lf 105013293449236) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 1098997064119549964) (lf 3326221) (lf 3326221))) (node (node (lf 100617059360903) (lf 8855419019271705673744) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 9298023806540972556346) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 122607895412792) (lf 1974385) (lf 1974385)) (node (lf 3293515) (lf 972858890620960788) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 7969822193439333613606) (lf 1106053)) (node (lf 11142328850567594819598) (lf 9150368772665060474908) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583899665) (lf 7600959383852160712768) (lf 7583899665) (lf 7583899665)) (node (lf 16577880275) (lf 1099000917913403462) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797105876965343236) (lf 1135014318951071772) (lf 891810590002561074) (lf 9887797105876965343236)) (node (lf 135802102669491) (lf 837768490630152232) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385289) (lf 1135019264605585484) (lf 5973385289) (lf 5973385289)) (node (lf 136905775456441) (lf 1044909887320309768) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159251) (lf 1080981571400237142) (lf 127550597431356) (lf 12282159251)) (node (lf 11806492703664705601592) (lf 9150422825756193669166) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 761945) (lf 122605478772748) (lf 761945) (lf 761945)) (node (lf 2056439) (lf 97859890659340) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 7084387473004291375120) (lf 221199) (lf 221199)) (node (lf 12175328513094859710474) (lf 1135006070466052148) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 132506789404873) (lf 1098983323579875366) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244331) (lf 990873288056324116) (lf 3244331) (lf 3244331)))) (node (node (node (lf 172037) (lf 3285391) (lf 7969903258232626429990) (lf 172037)) (node (lf 32439284441139) (lf 9150404801462079504412) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 9298086860234290741312) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434528969722038816768052) (lf 122610042896472) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 963877534721294388) (lf 1044932977333436466) (lf 13892968591)) (node (lf 66524279136297) (lf 1135007169977434152) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388745191374874) (lf 9150666037728258162766) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056315) (lf 8117396129536604045320) (lf 2056315) (lf 2056315))) (node (node (lf 14564139157) (lf 7600761199080276983824) (lf 8117513259410799607882) (lf 14564139157)) (node (lf 1630279) (lf 9150512897748741242926) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 122610042732556) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 972878680487821324) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826959) (lf 7527172381168909221904) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 7600923349557583544374) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960523) (lf 127558314950698) (lf 7449960523) (lf 7449960523)) (node (lf 3522871) (lf 7748461254658811691028) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 1044936275599491114) (lf 11208351879)) (node (lf 1089973376620322962) (lf 9298023790048298139676) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852499029) (lf 8043699260418551283784) (lf 7852499029) (lf 7852499029)) (node (lf 8121147479) (lf 74770817318920) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 1135014320964337722) (lf 8117513249515194957880) (lf 12013707411)) (node (lf 33539064487979) (lf 918844280247222312) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869909) (lf 122605479125012) (lf 6241869909) (lf 6241869909)) (node (lf 2072701) (lf 909801898767892488) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 981863889644093456) (lf 1098993765584830546) (lf 10537361547)) (node (lf 1646665) (lf 837768492375031860) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1004403881905946644) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 972888576092618764) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 8043708236831480463376) (lf 352291) (lf 352291)) (node (lf 7315496973) (lf 1116992771199762486) (lf 7315496973) (lf 7315496973)) (node (lf 7449927727) (lf 122607492759602) (lf 7449927727) (lf 7449927727)) (node (lf 3547567) (lf 9002902902068126203924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490004101) (lf 878307490117713936) (lf 1099005860212703274) (lf 13490004101)) (node (lf 101716973740181) (lf 7896134290838605381660) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 9150548940839411433544) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926621122665) (lf 666607518889443336) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182981059645553156100) (lf 981896882039767116) (lf 1098987168514752572) (lf 10182981059645553156100)) (node (lf 68723839311901) (lf 117653516222504) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 105012487749640) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754468946164) (lf 801722100888010764) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 51131384569877) (lf 810727103401459728) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047159881) (lf 7896107282434980642868) (lf 7047159881) (lf 7047159881)) (node (lf 15503777959) (lf 122606686912550) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 127550597431308) (lf 3293461) (lf 3293461))) (node (node (lf 126456052433063) (lf 9298275985030361579536) (lf 126456052433063) (lf 126456052433063)) (node (lf 1071978770998050958) (lf 9150485882748046737466) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 122609103093820) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277139) (lf 9003001981259928535060) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 9002839861568947552294) (lf 1138823)) (node (lf 1071961176664227982) (lf 7379508363183486566428) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618231379) (lf 9150485886046581620800) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 1044957722653294666) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154255887) (lf 117660831105064) (lf 8560199075189475590194) (lf 3154255887)) (node (lf 135801968418983) (lf 98961684070440) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900403601495457864) (lf 8855419052257054507084) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905641238745) (lf 801715504489578504) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429905047) (lf 1135026965952036954) (lf 7969939304621831503942) (lf 14429905047)) (node (lf 12953526433) (lf 864786791604420654) (lf 12953526433) (lf 12953526433)) (node (lf 876645) (lf 14965620748) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 7248101388) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 8043618164838932889616) (lf 1319063) (lf 1319063)) (node (lf 113813212455051) (lf 9150566944242804670516) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835899593) (lf 105015708942378) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359023) (lf 6789203541226405904404) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3228021) (lf 972868786225610790) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 7527109337371195686940) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327403610195) (lf 1116998268757901376) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664576181) (lf 122610311331932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143082815497) (lf 1135014320561684532) (lf 945857082320977976) (lf 18143082815497)) (node (lf 66524816023593) (lf 102260219002920) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 1117010363385823316) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255266907) (lf 891787497708158984) (lf 8255266907) (lf 8255266907))) (node (node (lf 14564139145) (lf 9150287701274697891856) (lf 972888577434910794) (lf 14564139145)) (node (lf 118211393167559) (lf 1116988373153251374) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990851) (lf 127558314950668) (lf 1990851) (lf 1990851)) (node (lf 17249050873) (lf 1098979471933243404) (lf 17249050873) (lf 17249050873))) (node (node (lf 4362346525) (lf 8855337954478412857360) (lf 4362346525) (lf 4362346525)) (node (lf 6241755211) (lf 9298023804341949300790) (lf 6241755211) (lf 6241755211)) (node (lf 137454927306954) (lf 134155384815658) (lf 137454927306954) (lf 137454927306954)) (node (lf 3473723) (lf 828743702544842772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13356032135) (lf 3539325) (lf 127550328635434) (lf 13356032135)) (node (lf 64325255864371) (lf 8043681221830785957916) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 927851480038883400) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130803) (lf 1044909887320064008) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 918844288233209928) (lf 8117540271112959230008) (lf 12013756563)) (node (lf 104466155454618) (lf 981894675969933352) (lf 104466155454618) (lf 104466155454618)) (node (lf 51133398294605) (lf 105012487356424) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727329366109) (lf 9002956938666584981512) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 6641611572038928285712) (lf 1044953868054364248) (lf 14698111123)) (node (lf 4899528713) (lf 7379562419573154644020) (lf 4899528713) (lf 4899528713)) (node (lf 7047274535) (lf 1004413777510744084) (lf 7047274535) (lf 7047274535)) (node (lf 3227913) (lf 1098989367538040844) (lf 3227913) (lf 3227913))) (node (node (lf 15302295684) (lf 963849490866536464) (lf 15302295684) (lf 15302295684)) (node (lf 1679562) (lf 9298276005921082507318) (lf 1679562) (lf 1679562)) (node (lf 16175194319) (lf 1004411580903374904) (lf 16175194319) (lf 16175194319)) (node (lf 3260741) (lf 9002920916466635718676) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885787659) (lf 107212048072720) (lf 8117396152626348228658) (lf 2885787659)) (node (lf 134702322573461) (lf 981870486714220572) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 9298140907827865796680) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528305946681) (lf 6789149491433807593480) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312389) (lf 113262784577614) (lf 972892974139195452) (lf 10537312389)) (node (lf 11658900734477227950108) (lf 1080981565829988392) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 121510733389981) (lf 1004413776705437704) (lf 121510733389981) (lf 121510733389981)) (node (lf 140754468896988) (lf 945837291111350284) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 85837127663780156267462668) (lf 9150395787665754980368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 128106595147913) (lf 9298059832039456702516) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454243913) (lf 1004403883113906214) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522845) (lf 747678906030800916) (lf 3522845) (lf 3522845))) (node (node (lf 57728185999399) (lf 864776894657396764) (lf 57728185999399) (lf 57728185999399)) (node (lf 7583948877) (lf 9150503897146556252218) (lf 7583948877) (lf 7583948877)) (node (lf 1990771) (lf 127556167467068) (lf 1990771) (lf 1990771)) (node (lf 3424597) (lf 828753594659717158) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597587) (lf 3342691) (lf 990883183661121574) (lf 1597587)) (node (lf 16174817455) (lf 9150395794262824747036) (lf 16174817455) (lf 16174817455)) (node (lf 50033618214931) (lf 8855355995265201438784) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727329415221) (lf 1004421478253002834) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956875) (lf 918841538044854318) (lf 945853785531105330) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 837769590141796392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885001) (lf 9298239989218691383372) (lf 16711885001) (lf 16711885001)) (node (lf 141303956185273) (lf 8560090965708674318344) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416376969) (lf 702640709391581200) (lf 972886378411655238) (lf 12416376969)) (node (lf 1663171) (lf 7600959373956556062766) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 122607894986764) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 945853783786012684) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 7527136352371890192400) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 7084387493895012302902) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461640) (lf 108864469516330) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227955) (lf 7748434233061047418900) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764803079) (lf 3375481) (lf 1044926380263669798) (lf 4764803079)) (node (lf 102816485367955) (lf 9297996768450533867548) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995624981) (lf 8855419045659984740416) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461493) (lf 1099005865245966440) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1204243) (lf 107214598209590) (lf 101162318004280) (lf 1204243)) (node (lf 12953526455) (lf 900825483422728232) (lf 12953526455) (lf 12953526455)) (node (lf 120410684874907) (lf 1135026961187029076) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 1044909887320457224) (lf 16980599003) (lf 16980599003))) (node (node (lf 972878684649324680) (lf 819734300642836496) (lf 9003056054142271029322) (lf 972878684649324680)) (node (lf 118210990497927) (lf 7379517383576880857140) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852597349) (lf 134155384815628) (lf 7852597349) (lf 7852597349)) (node (lf 17249018049) (lf 120952453562380) (lf 17249018049) (lf 17249018049))) (node (node (lf 532513) (lf 918813494458548240) (lf 532513) (lf 532513)) (node (lf 51132458688525) (lf 9150485880549023481910) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429734148749317144652) (lf 1004411580500721714) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326269) (lf 945837291111677972) (lf 3326269) (lf 3326269)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 108858899480618) (lf 9740205138888510980100)) (node (lf 33538930286613) (lf 7600977378459460927516) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426915254343) (lf 9150512912042392404040) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 6567707497755597504520) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 981894683016511560) (lf 8560280143281303289912) (lf 1220629)) (node (lf 35738222026805) (lf 927853678659469352) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605853) (lf 860278797419986952) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 9002983960264349253640) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 8043564121643404345360) (lf 9003056064037875679324) (lf 8043618171440365453450)) (node (lf 57730333745223) (lf 7896071253637961613364) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1004423673115541524) (lf 16040927463) (lf 16040927463)) (node (lf 3195149) (lf 1098993765584617484) (lf 3195149) (lf 3195149))) (node (node (lf 56628003266567) (lf 1134986279256752144) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 864793388674187322) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1004421476508172344) (lf 16040911055) (lf 16040911055)) (node (lf 3211591) (lf 945837292856688660) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624369291) (lf 878304192388087836) (lf 972875381952970802) (lf 13624369291)) (node (lf 1098979476296319124) (lf 9298122869240100470812) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 927853679062138956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950812216) (lf 8117315064743311228936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 1135020368882270286) (lf 1098993765584617532) (lf 1237015)) (node (lf 516151) (lf 1117024657037197352) (lf 516151) (lf 516151)) (node (lf 121510666272924) (lf 1004423672310235144) (lf 121510666272924) (lf 121510666272924)) (node (lf 1007727) (lf 1098959680723648524) (lf 1007727) (lf 1007727))) (node (node (lf 87971467575444) (lf 7379517363785671557136) (lf 87971467575444) (lf 87971467575444)) (node (lf 127556839325832) (lf 9150503893848021368884) (lf 127556839325832) (lf 127556839325832)) (node (lf 66528037642281) (lf 1004413778718703654) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 747678909252026388) (lf 3162407) (lf 3162407))) (node (node (lf 1333122668064743462) (lf 963856087935942684) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 647185) (lf 1080966172667183162) (lf 647185) (lf 647185)) (node (lf 7986896947) (lf 134153237332028) (lf 7986896947) (lf 7986896947)) (node (lf 3490135) (lf 801731997163995174) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p38971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dea7bcc44108aa3de2971c4e525490cf6086833ca5c306dc17092df828e05ca96ec15b013e06c296dc72d25b2105c401880510b6214c40687fb247e062c23347778f9e1dda952c1bf25494b660a586b925af105c25752d5838e04e2969c6c105b14b4628584a0a59f15942d052cd8baa174c29c52cb860e042c14c52c9829a0082963c1b909ca4b16396923f0cf64b0e4088843908a210a960c1b909ca144a95ecebf1cae05ac7364e6ba57a39ac0b781711c8d39ae735816b1ca94afe2b2859ca57b398c727816d1d794aee1dc83cf1ead4ae67f7844322954ade383870f0dd94ad601780eb2567492c195442f8c2e10ba958c14f02fd4abe39c86ee867b142c331833d08f94ab67c0844320654aae6b584431c4d4aa67e4844321fd10be06d842ea54f3cec2218ef2a54b1cd428991fb06254a8e0a4841709593df67be8f0702d6407a16dc30505b5207e0ca819f02711e562d680770a46081c40f87c10f294a860ce81ab02714a7e0688430a53b4a4c94b529b82b20b7294cc7090de54a5e02581f2a52b1424285842aa52715b42b48720846b074411a5291838204e2947c32101a210ba946c44321f14a2e36082daa513308453482e117ed4a1e2d681cf23c147b639c91eca50b1cec18d5283864210ba940c10b053d49fe2b281eea4fb0c0c0e4831aa4f7025c10742dd860a0b7293cc3050d820b7293bc151030549d639286250dc149ce931926ca4e315042c5526f8bc2177429c526d839e01dc104526b86da0d5c88e4f519ea249ac1dc8f6aa4d70edc7a8526986da499e2a0832a9ea33d541e58f50a4cb16b40e78077246a0824931d1a10eb9498638787050d55497e086847aa33b16c48ce9256a4bb00b492a525b832a067c09d5259860a182430682d8a4af073c03d8208a4ab15141965253879e15142d681cf00ee00b4104878d06591f6640587d8a4a306540cf8140a49f1534321476f90161dba926c5f30be21c82925c7db0ee31f043b852498e221c142a585f4a48f3b4c2208ee4a48b0f2c1e68e58a48714b429786cca31315bc8c4524181c605ca91fc4910a2548f639d86f2a4771ca4188523984fa488a91bc3c50a8a0ca291ac077104d48ce2a186d90b8548c63ce8768a45f481c39b8720a45b0c74286850b069948ae347869f0e4148a622680eaa44f085c03e80af07551e76425879ca44b09e4911c03503ad48860e38143814a02f209fc13f032e050a90fc0db08650a1e17f8286a43b00a4194805f24371d543e951f785f647da90cc0290651485e18e8051015e0d3290ac41107fa26f2909c7c30f2f216c3cb52118336483e0d680bca41b203c3b9c8530ee5482e0e49209821a05028fac65123e9481e35e86bb0a7148162d985e4a407152434c859ca4031afc27c86f2a3ff052425851fd8b96076c10743ef8a1a02bc1f751fb8f96204e40a8812a3f30bfc15591f7837e0c528fac2ff03b6172c1078191051147ce08581c9057e05028f8c6b902960b428f7c3050d9247b62e98720a3d7185c06d824a830f181c29c86590c8d06160c28195030d478629191e10b8547a612e845523cf030c07651c98aba011419a4755909a1d523a7c74f2391479601f80628a0b058425186cf0a091ab636087208d531ab438386a8a3b31ce437651cb8dae0f442e14827804a0f2405c808e8e9f436c29d91cf239647643ea874f104e41348f1c5ad238947668ec8328a3c320944258818a3bf16ac2df51dd8b5a16fa8edc1c1027947660168f2ea3af0ca48eac5c323a71f548e8c83d104d471e36c86308f1b471c3c651cf879e3cba3a8c751107218c28e6c667022e0a728e5c54b06ca43628e4c54b21b11f8e3f191c790961f428e2c5ed0b7d470e00b801100e547060928119036146fe2a3802f08aa0cb28dec6150d9609328ddc445018a03b28dcc667022e11ea8dbc1b90326144c3bc885b101946d62fc80c508491db6417876ca3671f8c425875ca3631a1c3488720907f1a0c3d4885b107d46be35f84c6a35b1a3434e87208523159414885c580a607ca2e0c5c50a2e17028d5c127023606c21dec5ab077a170a8d1c6c905b1032e06680cb03611dfe8d1877e87df178c1f746f78a1a178c1f946f58dea1c1437b518784ee461a8d4c10b057604e28d3c50d07dd46668cc878ca34b212c3f147dd8a9a075a3a3c7470fb9468e4258820a343212c3c6519f803a03f23f2c7df0fc9208e08681b08fdf1d443f7474b8e96208a3efc74b0fbd46761c787530f25466e2e187e32333212c4124781909a1e023f3c0cf01f91d4e3a987e6a32f1cac33f519590961dfa3cfc79f0f1f20f43c7519381a203f28c8c111022a00828c7c113021e00828c6c109020e00828c5c6bf02a6131a8c4c05703e52ed6284839307dd0c4e17d831284df09bc325c0cf0495191632585290c892ab65da82b3054a0ac45564bb5a3122ed41538acaa3130aa415a8aa093af277424589d6a30f033c8c2c60d0495460e0cb819f030546060e0810b028145fe0a781530759432e1dd83cf219545f60cc81a1030545ee227843b21a945e68bc8f43079a442a8bcc3cf07963cfa8bbc35506da0da476251758e1a1c1416e5173882e23aa8b8c70d0e0a054416d516fa17a17b485f516d882226ba8b5c409136d45a621a84471fb5459e2258326a2cb45947b283cd22a545961e783cb1ec1) (q (ReplayFast.packedGroup 6 0x4ba45cc8b9316e911763e081490d66064c22e84aea77b088c9ddd3bb12ed4cfe45a840d07fe2dd45c3850d0bae17d42c78595240e4cfc37753bb882208945cc53b9821604f29dbc5270a66191a9dac7fd10214ece19d83f0a7630cdc1bd53af8a92191a9d6c1c124ed4eae0a993a6a753201440753a78382060a9d2c313274705d49d0c7750f954e7e2a68646a73b043423f539b8a961682169c14705a54e660a6814f00410b4e17482d2a72f054c0c1539582a249e29c9c7070e1e1bca9c8c5c3271f1d9c416538d830a48e437a538b8d821bca9c4c65f0e414e1e36282db270b18443905383a2fe0fca9c0c02d01254dfe36482dca58b133426992c503054d76177935c8b9f0ba42e7537d8e2e085a169c6b505a5208e2858822a6f70c4c371937990721f128ffc0f723fd4dde35f937582a64d4a258c1a702710e1e35c838709614dce36584ca8ca7195408284688b9f1ad40a382fd09d61c9c0dc880d101e1ec43b9883905a60b440b981750dc61b848f480770b5a17ec06180890b7e20948d0879d0efa081c11a86530b9e20629b8c10b05394dbe1d783d6a6db1b8c3bb8856a6d70e141c98b970d6612ac370843717194da60a584b0a3ff03c40104b9396fe2e1c2eb91ff07d60cdc5c951ff870a0e4c8ff8b96a6cf06640d3813aa6cb15949b1c04b03e14d862ec85f4a6bf15940f8535d8e520c4a9adc56f06954d660d080bca6af052426f93558d6612c29a9c39309914d460389220a69f0e5c040534d87260fba9a5c39302ba1b2c2645349866e0fb29a3c33707e24d1638b847ca68701c40a153418e660c4a99fc7210c0e191a99ec73506254cee01981d6a67304fc08582caa66f15242d053358e8a1f42999c03325b54cc69408072a65f089c4bb532d82921acc96b532b844e2e62994c5d1041d4c9e2b29296a64b069c0a053239072203a990c7d90ef54b7601a92db8a96075a93dc3dd07ae0e4c2804b93a4f62e4a963c81910194b160a98b96a503011c02481b0a4f7120c5c652698bae0fc292ec547260148fe2a58382a477175c2fa5229866e11f28ffc6b323fd489e39384eb0a2547e60179300a3eb036c30b824ca3db003c00c80fca3d31b842a186e2842b0c2410a4795839e1e528e5c64f25b5467624892c4a2cf0c1c9404861863e489a42fc2af23e9217624892c690b7009c91448598e5a48fa429c5432395214628492dc909b0f3c92e484b805249a2422c6bd23d920f603d919c90670c0493d42d986120b6240ac2fb2475202e39a91f8900f00bc8f4423183a208c218ac2fb06290836180820c840b073c1024209839e0822103c1cf040d0a2617f828883cb07340f241e3839a078a107c301041d0a1617f8284846f074411b423383a208ca188c2fb06210c3e17d830e861b0bec18647cf805e459a3e6c7cf0f991ebe3e787ae8f171f3c3c54193902a064a3bac8150ee91fa640a87e88f83205440347bf8f821efa3b3c7c10ecd1d6e3e0875a8f471f043d1476590161d923f8c80b0fe11e6641987988f0f20cc3c347f7908a1fda3d3c8450f4d1ff642287fc9073214c428480590a620123fac8530fe91ece42987b29033216c40c474d90b61d32401c85b10051fe642d87f88f63216c3d847a990b61ea2417c82f10711ef641787bc901320f440447bb907a1eea3b0c83d0ec1200642688008efb212c3be474590961d123f6c84b0fd91c0e4308702903b217c381481b90ba1c0a40cc8590e05148e40d85228efb2064291477b903a148a0c9c77d03251de63bd81928e9b1de40c9400d8e9a00323a4c74900191d163a2800ca63f0f741d642d185fa0b42169c2fd05a545a62259168a5d306fc97452d3860a4b4a8d7c509235d4a161819284a5331c4494c525f8a16497a945c30525154a7e190929ea63b0b0c93e51f78e6a47da92bc5b124ad487e30b921ea3e30bf48f851a3860a468a8c5c4f92315085e184821687e714341f944c38a12130a1d7c31f075d0ea618f83a8874f0c7c1d343ed8a1a0fb21f5c50d07d50fc628683f085370c1c14d429f860e0a7a150c307054110ae190842aa6370c1416c42d7860a0b5a219c321086510b6190842c86970c741a5447f8a1611fa23ec50b08f911ee285847a85330c1c14c429d860e0a721a6c31d06990d2618e8348868b0c741a24347863a0d1a1d5c31f07550eb618f83ac88630c8421844778a1611da23cc50b08f10c6e181831aa633175c5da44cb8a12132a263c509098d131628484c489931424264517f863e45fa979c31d25e54c5e16092ea867b126c19e529586424a5291cc54d247146e628591b8a39b0c1c8e64f81a31207cc2b283809ef73dec7c0844b20714c56017832aa62700bc0629311a56603b2987c0c525694c362a4859d0a5e190a3c2c8450f091ffe40a87fe8f5721143d5530b82d63962984c1ed03de003c29281d6a60f04ac0978382a60b0704981c15102fd4c06317832b25ff1f6441d52fd81864ad2956c16b1e153de67bc92aca5f71dbc41d52f9809e4bbc0f852f78ada159435252f58096015c1c042158e4208540d852f380ae15bc1a652f18d821aec12752ef8156029c01052ed8a62006c0f852eb860e1974085829ca5d31cd42895215880e48528bac15922e93f662248fd8a5cf0b849714fd9888211547ec52e58d7e13e4378442f864210ba7bdc44908aa) (ReplayFast.packedGroup 6 0xc1c6a0c0db0c2e093a688c0eb25f618ba66fd42d1a82344466f8715060a1c340cd81a31b1635e40bf8d6d02d650cca188d7504f609b46c786ef1ae21b641678a3ea86735e46c58cdf0e2a0c14386830314660b3c6b882751b1e1bbc36c8a4ea86335e466f8715060a1c34a1882ab13ea0b3c1718d71285e281aa18cd7919be1c54182870d060e288c16782e31ae228c4a17c2750ddd50b666f8715060a1c34183830304fa09e41398d8f1aea35c46bc8d8b0dde35b436c82cf17522af41558be696ab0b845aa542b80ee024aa14c2cf144316b49364a15942a284c1718a20a84f0d842aa803f066950961aa855524e15086235928ea83f158c1a554178c0a03242114cdf99be0c1418394111ae2507ca0b8b3b1af20b3c6b6541fa82235c466f8d8f283e3504a10802f08aa50942fd82350f421dbc0755425a82209746b8541f9b1e0c141838303258a00d4a0f8d7103ae095c2a58d75283b507416554238bf618baa10c305060e02fc06182471ae1506e54b82ab16b95056305929e99bf50840d4819b19be48e42a681d7006604e46c3c1a90336505266fd42128361c3438d8d8f283e350422a9423284a361c3518137093e337c1b68b6ca84b06a40cd86a10a964cec09d5423a836507ca1081a90e1a066c38d86a50a96075c0198138a843506c183830300d20b2c6ba82ad055e2a42a0fcd8f060e0c0c01a81d70a96361ca0e8069059619d46ba541d8e1a1c6ca0cd4190d49506e38683070e360c0ca088d71282e363c12e82571a8235d491282cb0a96506609786a2a82f50446b881a903360c1c18192390a9a35040eb8255006635d416594158d3604eaa09c0330fb9504618283070492091c294940f8026075aa06c3070612502e02581eca8130bb440a540785fa1ad440c5405833206840bf5403a8062d5c1718b4aa8070b9c1768bd8a8030b8c0828655045e0a9414388150f521f0a9ffc7cd0e054ff69fe841107fa26c29fec9b707fe31729fdca1716ee0ba45a553858c2a4e129fcc651045e0aa414246e38d6a1b8a9fbc10d02754fd603e83d6a7e70da493853f1807a00a403193efa4360c9a9f6c15d0d96131a8bac72722e94fae04f80a100414fa60a7814d27cf01b40338020a7cb051c35a82d0a7c7199415042898caa041414453e189d605d29efc7ab0f694f762758af496eb0ba45ba47af8f5e205a657d18f004208ec14e4c5f995e102c1fe8c5ea7b7102c1fc8a70a7b30ff452c53d7a7ae439433b9162a7af19cc33c90e8a7ab05bc0b88ef8a7a7045c23f53d18c9e19fa9e7c14d02fd44ee7a883bb079e44ea06ac0d901aa06c29e6c4e709d2134454153cb89ce13a42708a7ca7930b0c09c49d388120fd44e953c7860a05440d853b3815a175c9d953c582a20b729e1cca907fe2772657cc7907f232ba9e0d3c113d60ffc65753c188220ff44e953bf8bc602bc1f8534f81524d3a5cec10517391ece3d987c4a67b06fc99e53698d724da29bbc4f526ed4ef69de89d307f226e29dec40d07fe317a9ddc3f50812100c4d8536da6da27ac20389c6a70f0544945536d8812104464e536b8c1a191a2d2c14909b649022d1c5a30a4a16923d6c1050caa064c3d68286a68700f40f2533f89d6139c534532f8e1e46f414e532b853219841265323845e47c2964c22f05a14b160678246a307045c23e517d821a11f28bac51326461b82597c099012e2cba602c321063e13125cec655050d2e5e1c98b969733055c0d84b978e0a1c245c6c4c90342469a5c3c6b50d6630125bfc1d910652dd60a386b526da05d25b2c10d245103fe17e87b10e9a0b4407f8b53845a0a7254dc1a10991287e3b7879292ef023c45ac7670fb50fde3a587d280d32e349978a1f15362e740e08a1f07ee2d4c5c6806905c608945b24069943e0fdc5c688b512ee01a45c385d707ba2dfc2018b75014a070c0a181852306060c01881a3029e45d2034ca1f03860fdc45a83f916ea06148be818300d202f24bbc3f7171a25dc5cb8b9d0e724cfc38a86f2972f25dc50f8b99033207145cb8b6497332e644bb4b97971a06f499e87c510721f2c3e088130e4e0ffc5c385d708122dfc98c91a7172e134c9b592e8a2eb14341f881b106764b225cccb8d143e0fdc1ff8b870bae10345ba88b5030a45f40c192c51e7e0fc40a6814f01720cec01080311d792d4e93b8b52971b2e64208917512ed01a6018806927310fde1fb932b265d0fde5c68b7f17324cac4bb83f7170e10145ba8a1f03864d0a995cb8d08122dfa5c6cb8d265645d650f81c308160ff45ba9343170d2e365c68a1f09f62e7445a8977082210341ff8b9916ea2e1c28685d727762d941718b5302a245d42fa858f0b2a4d4c9bf8538a6a70c149c3517589f62e745b282e316a60ffc5c3917122ea07045b282e316a60544182850d116a05fc06780f7231a008405681b0a6a300c49408020971b287c27d8b9d0e4e13dc5cb86b3171a13349de8b65037e4a9418987cb0f8a1f0441c86e1086e12ac1c283d6968f441c22a8fc0943f2d1c20583fd16ea2e1c9a88a1e9727057416e4b479732089c50f4b078d7e4d4a50fca1f12ee2a6e9de8b65082210341ff8b9916ea2e1c39c85d7267e17d418483070b1e2c1c5a382cb03de2a6c15581db1ae9287e4bb8b9d143e4ef45b281b726ba1f2c3e08813082210341ff840909d6))) (q (ReplayFast.packedGroup 6 0x1e438983bf07aa150401694b51c460d9419487db0ece13940494e23a9b6388c71254b5887652d2a79d4db1c22385421d83cd0e261c2c28483db1912134c3798c8ea93b127c32252fb8dba354a92bc74b0b09388e1e8802d065a1f443ed87d5234a1d9c8e88e229c83153c9168e089c7b0b3c92b4e2b8c1a033c13b824c9c4701e42d58391077b01e41de4e17a85622d492a4e0b9086206a6e4d4f100c13626022855d0665358e2fc92fb237534de2858509085a4a5400c8d038a5e48b23bcc7fd0ef12736026922c871738f42a2871d0e16142c28485f529e652741c589cd1c460c8490f94db29be10b494a8dc91c82358c05f80190a5e097491692b506a2382a4e6ce3d0a8a34dc70b83b9139a107c20e95011a0636243e89255064a00bca7f8d63025a38aa6c4ce3d0a8a34dc70b83b90b56142c28691a5071e0f8470592f3009a362491681cd0a9e1df2a80ce3d0a8a34dc70b83b90b56142c286802906ce48643e891a5071e0f8470592f31b12073401e8744871753cc71e85451a6e385c1dc850d000e0e2c653840b0822315c4e5921d00e2340aa79d4f32a02358c91c8e40aa03115422095011ac552762868509194a1c7438585f529391d463a887d6a9ff53fc1a98e0aa93b0ff465d4daf87760cb269bc50b0a1234dc711850d1b5e0ebc00e842c9c6b52743ed4daf9a6e388c29992949a6f36bc69b4df98a1229f426a8cbe9b5f06740d28daf030638f46d78e352a1a2734284950f1bf1544629381d6aa1f1b740b88a7d082e2a0aa86cdaf2a0f1c4c38586f29b5f541c6b18e3d0e2606946fc82dd2a1a36bc03b85ad0a1213f428083b102c203e4078802d012651443b38dc9105a0934919860d1c815436389870b24721bbaa85c60d0499541e71e95072a1300ac062844329ea2132a83c16b1bf154163678500aa07461c16d5501a9be388aa7fc50b0a1a0d3c1b58347009a340aa7ec50b0a12535aa7dc50b0a1214341a283470a5a005c1d754f9879a0cb2a7bc0eb25f74bec3184cab8c1a192262cc19d034a060a4e6c71d0e1617d44e649e386ea534a4e6c50b0a1a27346558c5907fe278aa7ad24b01cd200640087d2a9e711542218e4129b6388aa78c7610ead3166286850b195606bc0ce83f9017a01c463649cd835e142c0ce850d07fa10442058c59139a01c405e54ef8e660c3aa76c1bf0e6a1acc26982ed28124de69bc86e0a9d71254715837119f953a63ed875b23c9539e21a94df1a55539628585090bee17e469594e381a210caa70c50b0a1202fc06280c31a56346c30b8432a9bf142c28494d8a9bb11542218d3f1a56536e3059294a9b3034421654878bf6030c19587d10fb61f5c3ce8771290d535e190921ea9ab349c9798d12a9a701341a354d194fa519e2698a7697271b2c5c9537b8e521acc9bd53db8a8a519a9adc05726b54f66271862310b24b0c33f4a53a7b64f6452954cf8e7a1aaa356c7390d59533606185fb04ba03ac918d231046d532e1fb8588a6b306549ac54c98d421682a63c5652949517603c83bf28b9531611b879f1441530e2908424a983158c1a447f18eda1d8a3d0c7f10f4152fe39e86a3297b1c5c2fa54bb8846002419a54b5882a1334a5a54b984ca05ac8dd54b78d7e130aa5ac4c3094a0efc64451c587924712a59c3c901720252a58c0790782023aa57c135024606c2a56c4fd02a6141aa55c4fd0a0e52a60a984caa86b16ac2f69434a94301e42d594a0a94f15541b0803f066551662aa836128b1529614581f2a9471b0437753438aae4d0aa50c3c1071d527e145824a8fe71fcca4ec77101d5526e0868478a9330d4ca4bc3cf065152563878707292718fc377549180fe0b729e9c66727a5523e1a2834d009a0e0a8cdc0790b560f048cd838ea91b056416b536b84ee4daaa45c60b291312cc94f5487905e521611b880705d218c29d2c1b727491ed634188430f69520e0648605084952061dc85ab0b8551fe06180e4a8fb002c11b547b8d36191aa3cc69b0c8951de3e68848a8eb1cbc33f88490f9a0c52a39c72f062951be29385330c812e8e1828307060628a65148bad05c22e8aa36c2e917bd471e3ec91be9a531d143b44d0da82251b469c92c528de35b468682511a5234848e3947190761f641e291bea8d70c14183946aa58b0c141838273258951be2a3946d860a0c1c69e946b8c1a09d412454698a5e14a42d05467865a474c2df546585d22e7a8e3c4450bf2471aa31c34f0b41518633a862ea8bf0c24181822a90a716b4429545d894a0e42a2dc3550651516601f9458877b024c26f83bca8b30f8419954578b5a36b2a2ac029005a335aa29c7e5071d5146a148d758f261d94a154cdf9aea1c7c38685f519be5034a27c30906064844115544d8c164a0aa25c0c501d55126014832b24360182a22c1fb00525112a23c029065251163ed875b00c5510e3c6832899e70d541b68cf2a8830aac5e7543f896610aaa1ec45525f9361e6c382caa8771d74045541d860e0c0ca0e5439860a0c1c18481ed0032093c29781eea86f01dc0475435876a16faa19c5ad0ef935d6a198cde8fdf14b41d547e18a7e09746ba47df8fde1f823a4c7df0e9135d62fd8d74a8670c1c184927ea8631664351542da74205ca6c7c04d0695362e17082ef180535e625984fc9aeb19cc226862e9ae3182c3204d6d860a) (q (ReplayFast.packedGroup 6 0x1b3c2fb924e8aef0e2c33c85771c7237842e6c54d244915de1c592390aed16be2d681cf0a7a0ca43e887d50efa47442ba85be8aef0f4429e8db7005a0da42d691d70dba38021adc627198505a61c58d6902d214fc2d741698716010c6b494df1c4a36cc1ad84210a1214340b483a70b4e00b42bb87d1065611042d7d2391c8915de0e7857682d300b41d8838b00860d6c0b48328895350ac0b080fc82d31f4c3a587db0ece0ec46b4803506b610846d985090a1a16bc2c5866b02d239142a6827d0c8e14cca1583af02c2467a0b4c4a90cea05a471745af8fa2537c7128db3039e0d6c21085090a1a48e472285f908821df42d383af002e16bc1288279260219d46f345af8fa21fb43a3803503ae14949168e0d1b0a116c717812d025e341c0fd8de68843142c28685570aaa10822bbd1a10efa49b430285f9059a373c7158e4486b70d3ca7d835b1c19026e04d83551aa914463ed8767286d12a6285850d0ce64fcca1285570841129e1f08d8888c30cb420dc8b50125078e28484a6816f495c3e9408d86da4862021c043011a0e2c20d853d29be0f3c91c81e31c2202dc23041e38086023420d85ab00f2537c1e7802d071614f428481e3094f1f6c3ea876723a2024c2e181612a09118691c8e1b1bde368c2fc86d9250d106e01684a71a0e118470c841b00f212a43e887db0ece00d428880fd02c20eec0494511817e033c3a281d11b9d12a620d94df006a48e40eb853b03c5129e1c5812b1bce1c2c38c812d0d5638bc33c871d0e1614342fa93c100e2317a230c50b0a1a00fc01e84219c1a4bcc6c6441b84fa1c4c385850908331bbc07c850087cb0db4a2243bf86ca0ca20f1c3bf03c638442208e1a83c70e2c38587192832078a1dfc3c70659078e1dd838d0652078c1a792d0871b0eec1b48328871306fc39a831523f64ba20f1ce131c66387c2208dae818f22d4194408d8716355c0468541005a0eec1aa83290fa246941f094a11ad102366ab808d0a1a142c6aa92f31a8607341c583bd0a8200b41dd809b06521f646b485ab03c61dec36785f7252a356420d80c683c71f548e883bb0a8216ac2f685ba818f010c6ab838b077600b42a0832d0fa2469403c838f0fb61d9c28483d719fa140a04dc50b0a1a0d3c1b68347009a3372046c38b0136357403c8541005a0eec1b4808c8137355403c89e319ba00941dd836d0a82023619487d1234a026c1c840438716142c0ce81a50a1a10640468d5f1aae06046b5853f005a113ca7c87db0eb6031c0218d5525e6278c6a18cdd007a0db40fc8062808735ac6af844f0a7e00b4a7c87d1234a0efc03c819d034a0604240804307c20e32021c3bd089e14fc01694f90fae20bc3e88747199e142c28484a509523564190921f1a9607442fd81e30cda19bc3be85af071220743ff83e508c6119c1aa804306650f96285850d09aa29ba1dec50b0a1a155c2aa8d4325e635520f1c5fb0c561b5c6b440c79ad6357c227838b0e161c642848d5d0d4619cc65e84d514f5026e2d58d68811b15dc20c838b0de2537c2a0802d079a023404d8e111c3610ec2fc832d0fa202dc3be81cf1b4502de285850d0aae15546bf92f31c05026e1e6802d07161504a6f8079016e389c04d844f10961f443ed87d5234a1d9c8e88391077a389205bc3cd005a10eca2e87e30659026e1c5854129be389c67d844f13c60cb470287d1234a0f841c7408da9be023470885ab1c490236290851d0aee10641e6802d07161504285850d08760cb43e887ed11da335470d8dc919ee0db40469483084210940058009018e026c05b8d7f25e606bc0ce80b907aa02f41bf89ae816f0db43e89195079a00b40fc934303c602dca22809d0f59026e284850d190102361b683cd005a150421d832d0fa21d1c285850d011a529c70192f31afe07e49f8408d86da33542e684a70d6e0f34016854108760cb43eb882f0fb61d9c3e887ed0e8e1484269862b0cda19bc40e87e9011a0f9428884611b09023604d808c8a2314440c94dc9825a1bc26c2c5210a3a52ea046c3cd005a135404649e38a1614344f14c8187aa320267ec161011b0ffc04648ed883216ac72286f1025a15dc21d838b094a16c428488ed19ca0db463248ed8aee1bc421d84a50a1223b424f8cbc91db16ac1c5867502d304bc6f340b782d202dc6e4808c8de31c6420c870b0d4615dc1c58541005a3614a7c87d10e8e23b437886750ce6377c70a812b19fa07e401e94eb0172512270ac38b1966384c095945919f932ce285850d1b064bcc70348ed871638cc6c28e1b0e321c2c35186f10cf237ac65988ed0a524892659ce330a16142471384a5091632ca6c2c44f088e38ca648c50b0a1a36449798e0e8de31bc470d8e33088e537c2848e27094a32f2476c50b0a12538a378c7130e1614242278cbd09a61bc466248e7819e09323a9c36d025a33fa2bbce1507b2537c710838b0e3a1c2c28585091c6e0f042fa85ed192e324c20b8c8a883f142c28685570aaa36149798e0888330e2ca798e2307aa0eec016838b0a82536c71080790a1614242868419190e322463f88e7065a107420f83890fa21d143be80370662390220cc3bb005a0e2ca6d8e2100f21c74385850b1c6e106420b85ed0bea324a20cc5ab0a82142c28488ed19220e4420c91a50ea61f44412877b065215dc2df4e23a9e6) (ReplayFast.packedGroup 6 0x161433c85b904f64cea20fc70b0e3215cc648841f13c612a465986a30ce6112428680712785107e64883bd0a4a4cec20f85b90ae6078c1de8525267609b403280c30bf609446f6813719661f8441a879d046e0b3c6d0441f84a215cc0f180df192214fc151867504fe53f43bb85f9088a18bc41a80391b420efc70643bd8ae60ef403294fd083e1ddc2dc81e30ef6324413186750bf203142a0802f0886344228ac4431b5d0ef64e68d7d009606ac38c822d077a0a740f943bd939a35f494b876f0842324412e822d0779108613d9412877b04dc15d93171966504c0348673192100e62a785570aaa00e42e689cd077a1dba20fc9cd198d0ef62ab8555007217342a882510a9e4ceca0985291922098c12e85b9077a019201cc0390902016c0d5819d0ede037c09d43bd9afa00ee145824b0032529201cc57303c615542ab803b19220db4014855110a6154c28a851f0a3a142422a825d06561f443ed87d70faa1fb43b8875b105e474403294fd0eee031421180e7084a05840a480390af215ec31586cf09be107c28183b10b7e1082032c50b0a1a1eb201dc5550aae32cc3a9812f077a1a6c1b680290aa2094442985530a2a147c28e94db0c8a1ddc3678443018a0cac3e887db0faa1fb43b8875b23a2108c21280e7029200e42bc85bd084100e60328063036a00ec01c877908d11d4e2b981e300b61d4a3f4c2bb03e51c0e0b786db1ac515462aa85570ede1544337c45508862e1c64845518ede15542ab85150a1614341b2855125e64bf46b994fd261e1dda2a8c76f005e145438185550aae1544648836506561f443ce851f0a9e35f433792fd1b7e1834138824b003207ca337c281051636fc06182348aa315542ab87e919661c0c2a8836d026e17322a8c76f005e15542ab87e919661c0c2a985510a2a147c2a79301065619bc2bd87db0eb632046be922d13c600dc03185cc990300bc19587d7105e18c415188530a1614349798c8110361eac97e8dbf050a09b41458a8c9903143428592f30da237b2429c50b0a1a334c9798cd08fd315542ab85730fd2214c6488c8103c5331e6be804b2949320633985150a3e0da48fc48538aaa155c4298b87a9b61dda537cded25e635ea429c3690fd214542b9885291db1f548e885ba90a74c3c0f147e98aaa155c42987e91921214e2b9844d03c51fa62aa85570ae6536c3bb84390fd11c0e2aa85570ae61c0c3f4c0430b5d1eb66df92f31ae51c0e0d5819d0e06037c09e47778a1614346c092f31c091dbe2b981e28e0715cc0f187030ea7037c95047038e0653f42aa89e31c0a04b41de84430ea603142ab85b901d61dbc41d877719221dee2a6827526751dde28a851f28c11d4e2ab85550ae6078c01585ae8e071c0c0d58719053a15542ab854f2542278c94b8d7c8e0715cc378c0df03c51736285850d19ea4bcc67045b98a1614346eb92f31aed16be285850d29a912a6285850d29a50f466ac94d71a95078e0218d0f095234fc1c581e31a4e0f44a6f8d2b0e16142c38c812f0d4634bc339845b086e32da254c5cd07a1078e1e88d3b0716078c286850b25e6344c29e94df1a56539422084a9106a16bc3158673025e34ba2d7c6d91a4512a62ab83bf1a2d0f4668f8d3b07161c2c38c92390d4a17b491c8d3f071619d438e870b0bea537c695850b0a123324663841719810efe0e7853d2865078e2e68d3e82d3033c139824d0a52075a04dc1710125010e1c5816900860efc6a3853d005a0f3c04d81e306510efe1c581690086351c6af83d10b5a14f4016809b25f6475a021c38b008605a42548753077e537c2d785b9086a36922dcc53d005a0f3c1b483290fa61d2c3eb882f247236dc339862b0de214742dc85848b5f0e2c0b4853d005a0f3c02184a9077e0da419487d523a21f6c3b387d123421d4c24084cd0e161c6428481cf00ee16b491c85af1442023c8eb942b0b7e1df435182fd059a2e1c0a382e9036a17a42f5855302e61ddc3814753877e1484378c3690aef14f401683cf06521f548e891c4877f537c2bb86f1077e3692378c5f924720efc6db466d85ba38aa2bbc53d005a0f3c1df8da90aee19ac3bd812d025e0ca46728d990fb619d40fd875b1b6e4794031854d04fa191c6d080371a050efe1e7802d0a7a0efc0f1c5ad00ee0f3c01681e28aef14f42bb86f087ef0fdc9384577a9be3694220884d0fae20bc31586d91b3912a61c5853d0aee12a46d594df1b4a10ec42687d7105e1bc42fc866c8de348e46db466d8dae18aa254c38b29be19b43a985ad0a7a00b41e784a90de217dc3d68e27087618149298dd1059a033c139824c8f5b153413e95070c911d4e1c585570aaa48e464846f1879e00b42d681cf0a461df48f087610fa250ac277884c8953073c01a838b0a12143420f8e390a9a09f4a8386490bee14cc29183af0ec20074254466d8b5a073c29e86b7083e388422085f9264221322bbc38b0cd615dc378877b0cda36dc33a812f1b311bc613e95070c8919b61e7802d0de21d4c336477b869e0d541b694fb025a33d23a9c5ad079e00b429e91d706521f6c3b384eb285519b671c875304fa19b2378c3cf005a537c35b8e210ea617e42d74577871615dc3398da91c521ade227885323a621322bbc38b0aee36a4719802d079e09f4336834f06aa53ec703466d8b5a19ac29e91d70b5e)))) (q (q (ReplayFast.packedGroup 6 0x20560db82ef1029512640287c4a88b03542185435a86a3b741a98ecaa86b0d5c1b5911e82f31a842d1417782ee06240bc541d8e221c24a49541b970a0ffc4ba5419855e2eca9fecac9055a2aaa9f9c4cd07b94fc64a883fd12914f9616485a2a7c347d415053d989ea1bb2615cc1f07ea30aa9e4c05703e11dfe1fc8c2a8b131dfc2c449d193a20fd44e2537587fe30aa9aed4770d050d6e312835aa68719446bd5177a2ee3b6a996cecd06aa3ba2238c05508e20d2a98ecce51fe54c3e39286250cfd4c061dc9218a5fb194433f51fba5d247ec6d952fb8cea456a35cc6b9258d025606a8432812319443414003812a000c048406180520182951d321237d486e1bb804d29810186030921b2431382e70586829e730ee479c529d87763d0a694cd2901d949c68a083bb1ee5495e069824aa45b070c0bf521f805e11542fd925ca3fb01341a451f98bf6030c11b51e7a9960ca28ebc00b0125472e06189e2a38b15148eb518b8a7e518267ec1bb19f9107e21f841e813701dc04d4515805e14521c6c02d0719460e01694989af71c946bd5029804a52ca762c1b927c1390624591ca9c73503494e4861861221826c8c4491b21316e2a28c5a99a3035c6684cc78372331a4e6c54113991ab618286ac9c6700aca5c4e29805a53e2711c5452901388629e94349c2b07249e4438782960e1a709c4db2659384626d92a29c070c048fe4cd384f2334a6f7c1f92685378617493e49bb706dc9ae4b0789ea2c1a6e4c4f726e936ce39a830e9b5f02949344da98e764c726d1c509231502362a0808c95bf0ffc56f4da180ee16b41034d9986d6112c1954d918a8e0dac1954d8d89660eb26c2c0cb01f9360633391829aff157c2b087209afb183413886469af712449ec42878ca20a1a62dc3b90649273e4e789b507fe316a6bbcd5727f9273e20683f9139d166e298852b0b3535be02a83469ac70d9c1a88ec49abf16cc1d74d57881a102c1fc89d09a2f159c1a44d1180a206c24dec403081a0fe44de4d03881a102c20189c499fb0c34909883299cb113c22a8fea99c30d9c1b283511d9133561b683572051334e91c92250a965072668c1a50346333e9c2824c9993143405281b0998f13542894a6f891629ba659c5db0a71324603f84bb07592e6639b86a290a3071c4288b9927cd32060a382e50e5a06e426a85131022203440788430f621dcc34291f104ba05ca5ccc50917312e1e0e2831a96870b1c09e4a6f8e5a4f424f1c5fb046927361aa931490a7116ca0b47e989aa27623d6c2bf02791c0e2458aee8c871834321466f893e191a20ec66f083a1c0c3d6476fa49603b2381c1fb00ca0d542a0857303c615dc01780c506561f6c3b887030fd2504c3bd82511b7a1dbc68d47ad883a19bc03283550a8215cc0f18577005e03143d6832b0fa21f6c3b887670fd21dec42947e999e2336412f876e8f5b00a403283550a8215dc3d64703818a095495a441d8ae61fa40f1802f00ca0d542a0857706561f6c3b387710fa219bc20e870310a71e7401c88531b7a37f46ce8605077d214e062802f10a6181412c823701da0b3c0b58d1690a700bc68d8dcf1b2a05ac1e7942a8fd319bc03283550a821c4c0d285731a3e010c0158577018a0cac3ed87710a9a37540b580ed04a209640eb8dbb0026183416e824c8f5b53a4195476f82d603b2337c06506aa1504a6d841d0ae634ac021802b0aee0cac3e891a10ede376ca6d827b0cde370471287779be250a46d2476f8ae6010c015806506aa15042bb832b0fb61d6c3b8877703f61dba3bbc02b23ca1dbe67d94130ef609446f88dc102d6479a2a9c54d0aa51c0e138866f8e260694306828b0c570b7412445cd994e0ffc4ed441d8ae6078c03285770e0615041aa87771b221dbc2fb92b504a21074335939e883b1c0c2a0857700ca0d5495a876f0eee36442b9866f06561f4c3a5862b1b0217346c1850b0a1250943d68cb7083a32f23d6c1ab0e321a6c6bb829f054e127c5dd4779a8362d0a3b7c57700ca0d542b9866f0a820cac3b787d08eef15dc03283550a821c0c95a82651af51dbe01c8d6f077e36323a9c4a529865172315c62b069e142c2848321243e35cc38185770a82536c6c8825d256918ae2bb85cd1b0601942b985410cde0d5428585090642487c6b984a129b64a543358d910bee097498045cd8ae6078c2b9866f0a821734032835f0a1615dc19587d7105e18ac6c0845b18c518ae28585090c551c0e2858509018a030c6c094d71ae519be01781e28c570c8490f94db1ae61f846c845cd80ca120419785b98ae60dea2bbc57701be142c28485b908aa4aac6c8842d252a004c00c852f0a521fa40eb45b981be06ac28587190a1211549558d910642487c94a92a1053a14bc94b457788860194a6d83551b4a537471285ad0aed16be2a6827b28f515ee3778500883f099438143bd803a0eba032c57303c619bc1de85cd10961f6c3b8857303c6019401380e70ae6078c2d7816b083d154e13d81d6895306ac0ce813a80cb031406184a90eee185c032455185160b2a20fc50b0a1a29ba1dec3bd1bda0ef420f85730b5e010c015816b0ef6019470683c928a23682254c50b0a1202fc06284330eed0ef6285850d25e60ef42f68d8c877b278c659857303c6112c254834f0a8200bc19587d30e96107c1de85250072) (q (ReplayFast.packedGroup 6 0x101c56754e5a9ca46e2a66c2cf2999582e205840307f2320ab04c3652205581e19b8d80ac0b01c4a9156039fb2112c21a8fe0ac030d441b290ecabff012caf1480990121f52515c07f097e057a505ca2b03b6282aafed14d08863fcaaf6c3632bd9548e1139522abf70ab4554552384365434a9145698ad207baafcc8cd05c22232afbc16b28a157d654f82e113e557ce55f8adb055a2a8aa91c5352a45574e11c92d2a07f574c5644e738abe152c2cf4e579d1e07dc7394e499cae07dc7244ee795ca2b041568aa49d0740fc77381f71d0540fe0fd81f5207d57c62a59512a85f1c44384942eaa1b1c44384950cabdf16b401283cf2389498e91a92631b4157b6756837121b157ae7529551a01607e485e554daaa25532728ce5106aa395a894c36d06ae44a2af4c5830b023302ad9d5b318a13a3603b80791d193b5e227843b1dad072e0e59284abcf3ee42208faeabcb031422192b4abc715a40f855e180524972aefc45508864352733d5df1cce110473855df88aa110c76b55dd8012017aaedc82f2bb317e431855d78c761682aeacc6707fa315aae9cab905c2280a9ced39d094156e617095b8aba34ff457f4c31892a30c2ae7d00f21b207e475655cd87ea3172ae5cadb09222b4a64ec5830b023272ae4c36706ca3afaae3c7090e2e569a902c3e7240957168c68140ab87570c21a8449229d570e8ad8441228940ae01f803d20555706017845524b955de30b9576a72316b403b9391011d56fe38887090dde507431b8cb2ab5b56b4203840b181956f624d9208ab7713546445523838e02f4ad29522ab73051c9d255b7827204fc08684a0ab131cbcac48314a88b03542164fdb8e3e1c74a224c0f88823f6a3bfc77f181e30523bfc40b0efd56d63998314ab670ff462455b18ca20a127a4c3571e91303e1fe8c0eab5f0d9c74455ad983e100c60a55ab8e121c5cad4c63b0d49569e31d86a6ab4b065c0d380bcab47193c23155a1863a0df2acfc6b30292137c257559d8e221c24377941d0c6e49baacdc2df18155666acc82e305de28f2accca8905c2302aacbd57f135956560cf81a701024632ac9c287031a0b42ac8c6230922138c8ba513b9ece0f0489c4f519ea20f3489d558f85ce2f6aac6c96d07f225a2ac5c3ff181d5626a3b8680a61f51dc9875587935a0bc44b35585808a07925f1c2ed17c555feabf892905d2263aac1c2e505ce293a493c2eb05be249aac0c2ed05ce2f92abfc2e305de249aabed47727a129262698a4897c70b9c5f15579aaf226a2abdc711204e50749664b6589362d92abcc407133d55de06d8430aaeb54cc23f5573a77626f44d7557181f24a42a96c2392a5a0b6aab7c4110812307aab6c6250c4e277aab5d56b05da0bbc491556b92720bac4bc556987f22752ab3c2e7146903d607a817eaa83550446c840311c95596862835521b1558e1a890c4aac30b945ec555f85c22c3aaaed0e5079e3cca29ac31d0a695566aac8a6b2ab70b8c51b5559a9060b845fc555785c628d2aaac567069914d618f85352aa702941f6553faa7e2d8c5f182e514952dc65bb84d316e155461b4836b1d7d553e1788c46aa9b440c1b68ebaaa97159c1a255438a4a550aaa4c25920f5551e6228a4b05d22f8aaa2d0c11f5609748394c41949e135462050278c6e4aba51fc2df05d60bb451f44938aae409a246c2b3177d12162498485091a121c6084c2b98560ff42038c1aaa87149c2f2554187f20fd446b552185d60bb454453a3836e0bac9d19520aa7f54fc50e82e116a154fe17582df147514d62988534aa7b0bac1768a86aa7716cc1d5512386ae448a56fc60d249d252656f894907ea251aa9cc00f002202c2a9bc00f01f954d61fc8948aa6701441a44c3d86fe0e0c24d834c9863122457c4c13893645f2242cc17090a30da249cc3d1826124c618553189ca47eaa8fd18d2a3e0082a97c64f2a2946de2458105236d54b60cf829ca9cb045ca7282a0aa570c7c1ea54b38cea455235cc6b9198d46de26a8149236d3b1627594b31d8954a60de93428b4b0bac2d2548fa91e0deaa93c1db051154962af859eaa4704e407980fb27d554860db82eb0621547e07981388d0b0aec34254cb89c6532aa30c2b328c1547629785330bc9546e14e829b022607c293ac725037249d229ac5350bc949060a382e52481546611c82daaa2f4b0c340527585e213ac31292750a255456a0386b505d2213c37055138abe1672659c5df19654a7639286230cfd43d694e90f4aa1f10d47ef51cfa39e436aa86c27b0ddd5416190831d08ed539619086170a711bee15680908d0b08f49b846818d0a1bec3404b1ba9ca2c6aa80c153086153fe0dc8928a9f718a40718456a9f3189c3128af4a4eb20444078843107219fc37e9274a90311f4a408476a9e74a0c26554eb98fa31ac3138b76a9d332843138b80a9cb2c643118b16a9c718a403454d58c4a188c54b54cb85da47eaa61c01d003202c2a5dc239239952e608b82a095bf102456f54b5820a119aa59d20d0a25529e3968afea93301341f654938e4e138c289548389d60bbc8fd5481822210c2a3dc2392515130e26484c302ae4a0a935d2f306fd45de9359176a197035c0d84f2ba1963cd41dc8f2a8dbb1b7436c90e2a8c30bac8fd545d82ba05542185459822e0a7a893cee706ae449a41fc83f0511) (ReplayFast.packedGroup 6 0x48dc3ed8767224233fc01692370faa47442a295931b555a9e0e780770e89382670487d4ab2702cc69983c70a1a38dc1ee921523b94486a1b8daa9c1347448ee497792ee486267fc50d06ca0d441b3838b1c12486c67f5117a242110488b44258bf21092850d0a11f5211047cf50a188aa110c85047a582ae0372133c2a9045e1ad431295930f4a099aac9c7a90f62564ab52d38d015e594a8bac4eb037245d2402c4d925b11fee40287faad47158c1a256838936497a0adc15b2d055a86086969f838204eab3bd67707e15a7619b8476ad2f05749b9842f2d2d5a6e0ae9696ad33215c3e68312ad2f1b2c16d56958ac6363ab49c65b093248a2b48c5490be951dea3b867cad1f065c0bf568d8a921902b45c5df06820fc2b44c60b24bd58f638487072c795a1e164822aad0b0cdc5b2871707d55a0e0ab8020ad030b1c09f567f8e6e0b1c3535673873259cab3ec5d72a494e862d085f488ef11e423b81a70e2e0fc2188d3a1062159ee19c85df07e159e61f583ed0e2e59de0d3847eaceb0684265567389ea0f4ab38c6bf09952a6e1f583ed0e222a6a9b9c15d26e51b0e36186c70a7159be2eb91a6acdb02941f8465f8ac2197c29c566b88d612cc6c68533085559a636b85c0accf002c04556658e7a17d2b31c5d727c159861f49532acbf0344010565d8c0a08d2b2dc4fb0de955ce25b8431085a197c8be43918b560e421f2c03d07c94eee24e84f28b7b1b642a185bc98934cec2929362909300cc02580728f1755cc9dd83ff189102460ed809103fe1e2c4245659860e1974390565380ae594ab2bc5930b1a14e2b2acf4706aa3d8ab29c56f06915946331847ca9d714b429385a0923b4e1412448b7a9d6538c5b6862518d122b6456890b123a189c45b48ada9c6242431288aca9c7188ca71460f8c26183c390564f8cbe1c84309847e96f3323c5bc86251919593630486070e4155f60dd872f2afa0c523d0c54d0c91108e2fd80c913c61e8421153298b3217d26efc09d265137766ef8ddd0361592e2e8883383b620cab24c7730f8a0c32b23c6590cae14e2b22c7372c870724164831aa5cb1cdc31d92e4a1bb433422090dcac830b1c2d1563f8582459ab1ec3372452069c1f8563b8b32533a8d9d4b123665282b1cc5910b2e481ab1bc337277d20261e38d1c89e7196c23e445388a646fc40484f29c2f0f3c70b49e993d22b4ab1ac3452a96588e2b58720a9f353e4b11513fa80644fab19d25b030158c621d844f229958be07b80f106124bbc0d8814f23fd588e0348af30c522c0ab0cc57d15314df69be82a0ac2f3fa47b3915b2a12451ab02c051068d57d617382ed17bd56fe0dd831296ff1e5c5bf513f98320b7c5f844a5a27e457c252914cab57042c09c50fba1f60db475c53f9837656229f0c073008e01341f8535d869601448d35249809a01ca4f4caf30afa2bc24f0d35d0629265e2da83a690370b0c5c341898d7e06244d3870524fa1afc0c489a710360b244f4495f8e221c142fa481b92be206a4c3c58f0b2a481a4afc6bf031208944d3481b8d7e06244d3881b13cd24ce08b8d8123724e349f0481b8e561afc4af85cb0d82265c17e86af1b5225cc16882bf129e261c0ed865127f21eac40d42d183924a120c4c189061608aa0c4c6bf10f61c4438285f50ae6253c14389e9056e4924903858f136a062437a861b092a06fcac441898d7e1c4438285f510f64924903858f136a0a1c4f4872f129e0adc2b9895f0d82265c26686e905a224cc1708189061e08b4ad587c70f961e143ba92e101be09fc0ff81db0576261a168c4fb0806270a143c5930b1a481a0c4c5730d7e1b044cb887b0d5e1cbc18787c70f961f0c3d5884310261ec4168818d03120a1c4c395bf0dea186c2a4868114de481c24089e10ac63602adfc4cd10b22762ad5c6bf12e621ec36089970e1e08b411789872b56492490355ab8aca107608582a081df10741c540e981de001407455238ac60ddc2cf550d85c627d2a17d4ad245a141a9f4c31d2c453f6e55989f905c22afa68bca4517ba0ba4617453593ee2b341748ab0890b0b8c54342778e621c9c62241cb8e221c2438b950d2c0a548c0e581c700ce157cad586f3099a3f6c13b821b044e14d4adf8d1722fa4fa4b0b9459090a157c62f877f2c125894a1782ad25a657d2b0bd5f31862575e1c4877e9fb7089ca8687172a46019c0e380bb04360484b0287090e221bbc31b855f2b561c7c29a95bf1a2e21447ed939ca7d3071c07c93e902fd51661b28351218d36660138d98871b15041c651838a8a460a720c4cf1c812b7e13a8adea04f1aec8134d9180523642342c6610d094f263339458a71b15bc9e44ee789f64e322afc7110e12157caeb86ee9863585cb0c848318dd09de38887090e2e4dc4085813d04ee1bba242cc31090a0aac15b848f179d2eb6773962d175a3082b16c2ab056e2f1a5d6c2af175958ae1eb84feac53459caf955d78c7e575aaf9d5f32c4f589c15782b7175530c661895caac4f2efc1558c16ac4b317c15b877eac47159c29c4f55878a3d52b10c3c5078e3cd2b0fc72d0a2558768e983248a231444194561b80fe357ab0cc4912c2f31a42458c62ac2b1e143e35613ac2627ea60fcc1f17ea0b845335613956a0b845605611921e245420b8906ac1f16cc1d34f55878e0ecc7aa560d95b2))) (q (ReplayFast.packedGroup 6 0x5e3cb5d8f672dea08d2bc7c54104a248e4af28ef8af1b17e43028f6704ea3c82bb9c31d0ae65954295801503ae0decbb9578b86a20d9488e5789863a0d4488f4b5580e6235a51fc22511a10e3e5aa8a3e8663032419387d1234a1fb43a2838f0662505abc3c31f064244b42218fd2af0b16641bd4ec58e4e3b12bc1c02d286e151406348d7863a358c46b56cf84720a6c14c870f2d9d235ead0831f07ae5bd446b57738a56489413d977311b55e0610e977fa5da3772980c54526015df62e585c92ef7227cba688e4aef30c7c190844122595dde2a285bf23a64862bbac70f0e0a1a9aad3c7372b4d56162ae9584aee70c847ec97719fd2110c8a3576f8e1e1bbabb6c07319c15dae2678858aed313d4ba95671863a0c7caa95603863e0c84b3853a98902580a468c31f11a1384e27581b90e4e120c70993a90a255d5618e831f2e8521be10d886e9117222cbaa888eaecf0c7c1eb48d187ae3d544685765863e13ec1ed5763852607ca942c1c9057e4a1246fc31f064223149b988deaec34f4c45d575f863e3d52baec19506355d6e27284cf10ca301443d49198e5a1cc448c5759838a4a12437c21910dd5d5e1ff841111f95d5626a8916aea70c7c19094b6911713ac269888aaea313ac2718886aa0b196ca82486f843a21baba7c31d06422356086849b08f11b8e17486e291a70c74ad0837f093e5ad2437c8d510de5d3420088d2ae9b178c18e831f015e0fcaba5c3212e895d2609586a8ae8f45242218feaae8b450c2209154980b054c602552b863e54ac7a888e8ae87175c1f546f7815e1bdaba0c2392d5d22fe45f93d312015cfe32e829b25ee546ab9ec14703721cb42458cc71022203440788430f621dcc8f8817304aa09749e8573b8c2610aab9cc2c127715cde0e093c696ab0bbc50a4a3f942a28fc5aa55cbab9612542478af2ae6b0b8cac84b43821a12745a157338d7e10c225ec721097a58fab98cfb508864342b97d72b053d5cb64fd948315cd5cae2b586671b1d5ca60ed9012ae4f056404057259566099c56e572387fa2b42b90ce3b079e34d2270c4d109d2138453b571f80fe0ebab8ec56b0cb6363ab8dd483123d539633394e4ae332b2c55d82e31605551e53c8c352906330a604c7370d5528ee2598500890b551c2428a3b05de3022242c2e109095c5e1ff8aea81b752e406d91b8a35f13d48d757158c1610c2b89c7170e121aaab79c0a92de55c4631986390a715c3e2048974a5f74bec8ab4b47968e112c2248fc8814f0c24053807f03612f9e1788be695f312442418af8a9471ceca51570dae1a3f9c2248ff4ae1b112c22a915aad775aec7ac84411ecd5c2e1e3802d06515c261e383c51edd5c1e1a6852d075d5c162908236ae0758742e057018cb611eab7fc02f06515bf6052809f07555bee01696f98a82155c8f356f587665bd2b7bc943055a24fab7ac3c71e9d51f6167947d04115bce1d191a6ade300b403b808f0eba1d9c8d087db040e145c19456efa3ea4732b76c5d72aa95bae086865b093a11eab74c5650b895b9e1578b3c8b8b042c2e241e58bf6095c0f252b3a56603a2a5cc66729710fde1b683f701195b9625995769aeb35d451056e3839256aa9efc2e7045e4c8c9ef8b9cad675acc97956e18a964892b6fc5b509720eb2b21c5932c8d58fe3078430a9f312e44cb5199897605ec27f4e318c1638b625984309c530944a7c4e1d88aa44326f9c70f2635377632e963e9b87121c3414da784724c5a6b6c5d706860fc26adc73f2c8528ce29385330c91285650a8a3f2b0628ca0efc1df1c59278e2278e2883bf077c71889e328d6370a696c2831bb9278e696802d079e369c0ef8e3113c637cc0b592391ab5278ea288df283bf34b40ef84411c3a37cc36c8d6d1b8615141e78da71b564664a1441df83be369a0f0c79d039a17ec061877d0e8a07844f156db8a9609440eb41dfadb6077c70e56dd805e38d2b6dcd2d1ada370c92982cf1be5077eb6d8dc30bf603240ef884d1a59077e2d6854519be07343e891a10efa34b403b8da103be00b43a256db8b5a151466f81cd258a35b46868d5b1c3a00b403b884d018a17e43e8874523421df40ef8da0adb30d447a356d7845e41ca9c4c50b27115b569c2824eada708440f8447588ea0d32b2fc0312cbd5b460cd81a902755b3e0cf82da8feb1fd440753a58e52052426f93a4a36f1cb48db56cd8d8248f2b65c5250a5e1922133c2e704cd5b2615b91f6ad8f17ec16782328e3b1c4438e87091afe480aaf3c4431f6d577eaef95e6a9ab535454e54e9878e0f147b94b7996f2538ca7456c5aaee4f4ab2ec0c92cb95b0e38b95ff053d5b063118bb6ad7f0f14ac956b986ca0f1cb5c56bd8a8a15042a39162993b3274572857d15c55aee21a84491ebd5ae60638002a19b43342218fb0ad6f14b4293859cad6b14c4295859cad6746e48c456b19b024e349e450cb860e043c86596af8cba0a72b56c23b05315aae9cc817e942705ac50956a9805605ac049567f85d22f6aac9c3c707863daaa87c697266d462e0188d8502f64702890d1211fce110c8a251218896543a668c10b060e1c848b382a105760b546684e378c7659fa6d5c5ad0b85162e53084eb191d08d619292ff231507962ab828303ee162c41091950f3a079400482349a674e3ca154cff9c6e34cc1e28cff005a) (q (ReplayFast.packedGroup 6 0xb3400f862309c6062c12790ad20d60b3c88645c9863e0c841c3976709fa52a438288f309e223a423488d1003e1724085881b057e4cba2e4c31f06420e1cbb384fd29521c1447984f111d211a446888bb04ce206c45544698d6a06fcb9a42fd8d721fec402418b91e613c439286b505fa05cc18e832127a621d42e489031202052c43c88f7031620742e888a310de0b8c952418b90261ffc3e0851326aa062c1f0846890f359c4baa91b290eb0c7419093d310ea13c435a85370a560e1c32088f310f656440de81bf11ba21e243dc2cd05c60b9c43d88ae90eb13c429b852b070e190416688f31c8221d417182e7116221ee07c91de90eb390432786230e4a1ad4ac886e1037a06fc427887b10de501cb3888a50ba223ea278c38711e6242c43a89171c8213c44894875870e02644478c0510ea13dc47f83f511e921d61c38099111e0c7c19094a90e220c741f5485787aa23d2278d2df2e9e238a04cd767070e026435a975f11e902661c3809910ae13c4276890a90af23d427788e881330e1c479831d06425d7c47a88e90e4a0ba431186e1109e215c3cb87cd1bb621bc468889f0446089443988f111260264bbe8e032ec20e1c47988f511d223ac39286232a5d0e1e0b983872ea6133443a88850446234417092a4910b0e1cb0181a10642368cbb48883063a0c7c1fa83ed110921d61c383211b465da443a88830812219243ac3872ed25d4c26688f302e6228443a872d03724b044078773248222ac6d4974890eb0e1cb0181a1063a0c7c1f6840907ea21d2450c3872ed223a420488768b9323cc18e8321117d0e1e2e48387044e21ecbaa83ff11f50e1e2e49767147e23f40b992e9101a200c48483872eaa2282484c8fd11e605cc18e832111d2390447593d3123222ea47ec4cf09a223a2450c8f302e623dc72089088b9323cc2e48907122a3904487831d063e0c84b3c95a12e9e23822e4c8fd0b920ff447d9671082221ea35cc41729691726479817308225cf4b3886b90b92172c47b88a11c82133c4378909921224661568388917f193c32888be8d732464208973d07fa59c417e88f302e623dc72089090ca21ae4bb28884ae7b23cc18e831f064221dc720887907fa59e443a48fdae7a23f4478841110e523f6479831d063e0c841fa88fd080e241c48a8e412cf2243aba4d2e711a15cf6b3888fd07ea0ff447848fd91fa101c47248f3aece5d7c4794ec79d8e0d5477049cd8a8227342aa9320adb321c4b5dc3ff08222364baa88e0ab430fe420588fcaa4f0b9426a973c998f1cb466352dfa5be102c48d52df87f25d5447f51df8a6e007c43788d125da0724161831b04fe1c1c8b3824e92230adca41490d85d24b7a484c31d064222f49e988f891bb088c46848c1a6e6233a44bc2d726360654382831a82e71204817817291130a9ca934173a3be240444b888902e60c8427288c1086a112491c914a918305cc1909168912f05cc19091df120245a4240890902e6477c46e8c05121a240426789111182225c07c88af054e5aec09595a0ad7705cc1908435219d2446160865d1bba4604b1d92ed00e25d34bab88789213242448856b5863a0c7c1fe955311b14e9617793a4ab8f112421a90d4aa0b07040bf90c9833e04f20b9c48102e6242481789109213120c245890892232404248891082e71204a8281732d762376480848f11b905ce295801503ae356c46884cd09020b1c86480f904fa5ad42cc817323bf120c8ef41738902541418e831f12022224487817307fa0bbc47c89132b8e0faa864c4812a0a4324240968100e2120c43b831d06f616642088906ad77122424188daad6b0c74ba483808133026404b977aa193432447c95a100e20ffc43c4173892224446ad844b11a205cc3b987c52679595621a90fea3bf122c8ef54a183825282aedc31d2f09528607c9302a85b356c46851df89020c74484848911b60dec1be859900e246ce483841110ed44b6360911f8e6e18ec37750c9863a0c7c864955310f143262089755121d4256a1695be88bb0bec22e87cb1bb505ce18f832125c205cc4659373121905ce0db814902e541d635987290dc140be18e832129351ece3d98de09fa7069439043318cba0a6a11ac31f066243c418f833111ae41d489c842121920c848968235005a006c2958531002a075c91c825104ea3f4cbc39095018a05ac07687690f3a5974140828303e640ba83ac31f066208d401697790a8e41d4b7a832ca0eb151c198977906420c7c89682350a561f6c3eb8771105e38cc7e9922521920984aec86d9226d3ec67d8827320e90cc611a8079077600b446b831d064246cc28b851b0a8e15142a0915b223e45148ab9333247209d489090a52f120cc28d9c23507760c7418f83d72366447c1a883e12e1623943e8974d0e8e36249769036a36708d403c83bb005a46cca50970b0fb61f543b391d1011e10048ef54a187be0d3caa051b3877600b4a5091b311ca4694baa87d111e2103cb854f4fabb620a27a3c15105ad08d61908f59046a48e477c8443063e5bd41eb88e8846b08d47b18f4f1e8e59527a7c31d2db13d1e19096bb063e3d3c18e8f470cd65ad4baa83e111ed59567b3854706425aec295801503ae3d64bc6831f04a218bc41d87d92dea0c9211ac52b002a075c128831d063e0c842b985412caa3d64bb98f2f2f1a) (ReplayFast.packedGroup 6 0x550426683d484430c7445c88711b5e088446c889d013a17440ed820f0f2e1f0c405408391a2020c114887081072344437801b0a6207cc0418173002a0c74114886b00e621a446b881d03b61a8473d83551d01070e433887d0386238418e831f10c5070e43381c310f9219e31096bb0a56005400d80b30a6f01cc0b988d70b36020c18e8ce10d4214da402c89b10da219c43b8805112121de44d867b8cf6020a436c1c311220c74436452b810605cc18e805b11ae127c295889b112221dc436cdaf10d921de448880510cd14ae041817300b6235c24f801b003e14c40f9887b10fe21dc041852b002a0b1c0eb4877810605cc02d88d7093e5b642cd817300ba21e443b81db10d221bc1c484cd2eb521fe45c805d10d521ee113817300b6235c041849f0036007c29881f30a560c74470859f118633540ed821b114d21e62cd831d06ae4032439c73d286120762cd831d0a6f0d4475343219d4e0d54758423586ae0db4863401f8106377411a801f2f02020a11ac86f25d9007e0418173003e08d4470401f903a020c160831d06424f4c2cd81730a5614c41a7801f0a6e167cab245378b36020c18e8321025a241cb0895df21861a5c1aa90d0803f020c98b8537003e0c7c1909373119a093443982e305c2246c972888c90e7166c0b9831d063e47ecad084cd153520760858083262e0b0418e832127a6166c0b98537003e0c7c46b849f11c2241c439961126e60934ab8881d2a622232439c59b063a0c8486183571d552076085808305825d04ab895f88b3721cc2cd80832efe20722cdc40b0b3521ce29588730a62166c1a7859f0036005418e821b2ed91ae632a86b890eb0b74127481d90e6207444d82ab118521cebaa8083103a166c10e92ed1bba21cc15583f9117921ce2cd886d87f22252431d5532b41215e2729240903b166c1a788d10036005440e822300e520762958a3f0a62166c1a7859f063a3382402c3fb2eaa22522cdc59b0106006c00a862100e62244a16808302e6236c15182b1055622a445c9317021608e4ab888c525ce220233dc49f2bb6020a310c173010608d624f82348b37070c2cd889111720aac46e459b8106070c6ee92ed2e9a236411083fd11c1070e041817300e2127c46b418b8e6e56a2081c36d20b90406393851281075d9c04140998fa20ca2041c1c3069e5d7c04c88f302e60c7c19088c711d2218c310937311fa5d3c475881d0c9e062c43981bd10b220443fe87f70cf6119c44184ff0202040c7ad802d010600343a287610fa243e419496a90a8e115a0c5c1c32ebe5d3c40e88eb0c4223f40b9967111ca166c33d881125d20ff40c5467baebe02644638151100a23cc327862111fa1cb447481730a6e14ac19087fd0fee210c35c88bb28f6191c455862721fe19fc12f84568b37070cbaf8071016623ccba788eb0c9e207431088fd0e5a0c8418f8099118e4dcc1a78173063a220c27f8cc722323b4c408803f243a210c2a385410cf5070ebaf8099063a0c7c19081c32ece231c310937311fa215a0e1c8052eca166c402975f0132231c9c381c302e614dc00f831d064208d425093d3260603e4125485789fe215c086847f0e0e2014baf80992716231a42bc1730642128440e91428b3705cc00d80150b3612845aa459b90ae166c00d8015063a01cc67088710822238242bc31d0642043423f87170e0e14ac29893a0903b5d7c47491730c435d7c04c831f0642231c9b988ee8c3b188430e92a2900b5d7c402976711d1206e28083d4900b206c221887510da215c40285370a56190404c88f302e60c7418f83210a02128c9b9887f103a23241f083f9222e3f3c46f812d2e9e0dfc46585730c9e217240dc87510da215c40285370a56190404c831d063e0c8488d83e10a024dcc46497552aa6206a43ac85711e6188c190831f0132233c9b9850110db5d7c479831f10ea215c29b852b0c8221e4190886d229521e604c831f0642222cba888c090db201429b852b0c8221b41f08351013205cc18f83210876110cba5887910f623249b9888490f70c8495c81732e9604b4baa88d290f30c7418f8321094259e446c486d863a0c84436844f08824462436c31d0642446c21d912490af5d7c43c885710f6301440285370a56190404c831d063e0c8427191252572452c1f080df110a5d54aa983ed2cf258440cc841124ee21b2442c885082e23ea42bc31f10ad21ee43c887a910f53c402f487990f25d9c27e4885863a23e4ba7902f11b20d441b38fcf025a3b3243cd75f01320c7c190887890f75d7c479831f10eb188c42b481dace25d5440dc86d08222332402c5370a561904baf8099063e0c8440d881d226610ec402887510f313dc9b988c690eb14dc2958641063e2074190913308762014432c3d709f9207640d831f064222b4220845501f23f4240dc5370a56190440d8865089e2072432c81b0a6e14ac320831f064244cc21d881d8a02201240dc5370a56190404c88f302e60c7418f832109464dcc467887f0c4613bc89991152272110c1a88fd711be06e4096974f06fe232c2b9864f2339201618f8321225e110489e47ff8ca20ab433f45c98d824aba278c44121f10e1e95d927081335d7c04c418b947e23c204cc18b013223cc278888708d223441128223111a1044432418b8b9254ac60288f309e214dc29583870c82))))) (q (q (q (ReplayFast.packedGroup 6 0x471c999918f23be354c66e8d0f1aaa35642a3844106ae0cac3ea91d11ad218ae2a386d9079e36ac6a344c58c5609442628deb1baa09946a792dd03c5131631584a91b76183412887190356131407781d9053e19b412444c58356067426290ad027919b638981a505b9131631584a91b761c4c0d2866c895318ac254825b04b2449426292391a9d44966b592070de113160f18699098a04dc097912525a233746aa834f1ad200fc2a283c5243a02e468744c583c606ac0ce96e1098947fe323852f0596089490144a98c5609448ff825d1baa380462c8cff0a9a037c0ce81a50a1214340eb801102fe12a42d784ff0a664dba254c4210951481eb708deaa3ff354c8ff86f11aa547fe31596e11ba918ae8ff92390c5609541298d528c570944315854b03ae004c8ff8713034a0b74a8592391b7a097c6a551ff84a218ac8ff826304c24b746a951ff8c56094496e8d6b04be3802315c1e304c6097c31580ef1c0118ae0f1825f04c638040f1825504be09440ec82a31b7a1c640d5829f0e260694306862aa34b0974a1e4753a34a1fb43a951fb8186431a8efc02f005233728e3c50b0a1a46ce2b1834c8fbf116c89987df282d46462b2859ea31f5b84378518d8a5a4d8a8b9ccf106ae37b289ec02f256544e601780ed24960c9a899c45b239144be05c8976a24b142c28683732d45446e24a848b18e1446628585091b9e535c71251178c62148491951158afa160450242b985722972863d6dd237d37e615b944098b33164266950687cb0f940464c5998b244548638df8a22b133c28484e509c62a0a863cc590a1213aca3350c387fe3092856c1ab033a1a5c96883790271241e2858509017e03142168e26914317dc2fc85fb252a37022e8c1bf0916193c483409d813a1744450505d9b82116c6df4c59899a316264bcc97099e322a64dd0ad09c6133c64d4a65a0ba29ac2698a64a15b323c2698c88a0bb13542758c9aa05f40bc27295baa05f29942678a6080cb00f401f8064a01b12449604fd7858219746ee86ab0aca4d8c0f8813f230247b27e9c29f05420aec1264fd18c5213bc3704f5b8e2e1c242ef85db10ff18f435342b9aaae29020cbc2b910fe54b414e8705032d18f631e86350a713b4e9c68d809d9b4dac6ee9186906b17ec2a186d90b5a18c441a8ec5a3421e74a3e4e818a8e113c1e586d70ea24952321c5490d32190a73dc6bf27b136be32d86a69b4745a47f147e58fca47226b6c8cb0275358e2a4864896df2dbc2418b6c9a2301546884cd58b2e164429c4cc782ba1b2ca8c4cb382ba1b2c9f6842f05b532be24f963a830323640c04c058e0a1c4429b85f496ab070440f817e947f02b40104a1b83ce4df24f1c2bb277126f60de9590930f5174945491ba71a0fbcb29400180020024075491986ce3b7248bc5650ac6016401049158b2614dc361815e8c5f1afc37744058a8e18bcae0883b080a471a489c7170e121a92373c0f10dcd243ea07950a9217009c03149098ace588a32ac6550d71241e159930f2811005600a971092070054ace4901802a590a47fc0152cbd1b0e00a86c28cbf005432f415b802a056a47ec0152d5523ee00a939891f30054b1c4287802a0a1a47bc0152c8d23d600a962e91e700544c348f1802a5712477c0152b2923ae00a957a91d30054a8f48e5802a32ca428c01510a1238e00a93e691c300549f548df802a32ba46ec01523fd236e00a926e91b300549a848d7802a4be2469c0152599234600a922e830f00540c348cf802a481a466c015231d232e00a918c919300548c84021802a008229cc0150a71231e1b9859e918b0d94b8548c38bae2242460c62909c61b82453c8a707ad22fe2cc865b0932533a45ec1a31fa522ee0dc8ec48ff71ca43fd48578372215a1c7c30b071d22e612d96c68e3b1c7c38e478b937a1e2a23ac56b08e922c60568d6c915f151c4f148ad857e5b8a087c10f2d5909de39a82769157176cb7948a9802a4bba0a6c2df2b0503d60a680f48b4b06dc2d246fb8e5e1bea453c3dd09ee0eba2ddc5450b75029605291a6914b36a411548a38d32191a450d33d2426083a44fc7c90629227616f82a52dad226e1dd802d2855065e0cb831a912b07149cb4893821a4eea448c73d2651223e2489492911b1ce42fa488b837656d2442c1a7042d1fee17195be8cab1fec96c42fd8caa0bf2441c5dd042d1be616482c30c891b9e00a81c701ee4fac05e46e58dce1be43724881802a0a1c926487f8e1e1c1cbae82da90fb178ca9d487b8d121a4c390470389221c0a43cd35b2e56459a43bc4510886433a438c5d92d85219e017886690df10444b7486d8e2e1c24351486b8cb215c2434c02f018a219ea7a832a90c731945f58c6b18c64f7c5dd481d96da10344b748059fb24ea4bb846c98e524de4187467b86c6358a310c2ed14d5166e0fc8f788a6f005436286c92cad14c62eb873d0bea0b1c3508593034e06649999225027514ae1748b66898b108409d431f802a595a18ec4cb098a1afc2834229802a069c05480ad0282597c09e4221ac7a48ea0e1c1c305da0bac53e41c3971e0bbc50d417393fa2b14a418af481070d5c1aa8ebe80374d640bf40158c420054205801a803f151c195401bad6a5b6200ac1c30cf6070c43388050a56006c00f80150106088429b831d1b5e166c0b9831f0712) (q (ReplayFast.packedGroup 6 0x169601c92928af700e471c4577807248aa28ac03911a1143601c91b08a1700e48f74509807246aa065c03901950f4601c8720836300e40d8438b95f22bca188c15309f24e9a0d7c1b705c20c4497041ab836e0bacb2485a4812b00e43078094834b0adc2488388833b23dc3534065807234441a44005801600140474043a79a299201cc50d00ca0e2c2858043243600b401c9333033a3554a6f8c852dc209f41398e050aee381c6eb85151c1e36fc3028cf4833b01941c5850b00864ccc385802d06a248dc3ea91d1033a06946a582751aa618ac6b541a5833a0f44032838b0a16010c9998c8504e637120cec3d10a12142c016870b06a248dc3e8879d0716010c0328039035e06ac0ce81a52cba0a04993857b190a5b846968d828af70e2c285804300ca274c65b8d5c8a131bc42bd94df190a387a1e8c3d10eee145421a86f087a31204284850b005a1c2c1a892370fa21d1c032838b00864ccc286921b0e3244cc8e483d129be09cc82e477789021424285802d0e160d4491b87d10fda468442986f113a6537c3bb49d383a2142c016870b06a248dc3e885450716350c6b5855d0bf650cc6a3450980ca0e2c28580432666152c4e985088e3301941c5850b00864ccc6a182731ae51c2e28680650716142c021921b0e161c6467894df190a38bc7128e0d086a116c99996e104fa379c3538e450cee316267ac67724b933c61c58d688aef1434032838b0a16010c90d835106c6381a285c38b00ca15dc68794e70a151bc61c594db247235622bbc38b00ca00e40d587190a1a343ca6f8d2b0de25b84999921b1a3e48e41398d271a7e0a7468d93271a260a0c211845b0a1704b4697438b807200bc28580c508860e2c67883279c6a0c9a285c02f071615dc91b87db0ece142c6788cf51b6e34fc03b96a91c0133d6017838b0aee48dc3ed876719e2536c6d28d2b00ee5aa46f845778a163914a6d8e248a1733d4678850b19f633fc67a857699ff151c1c5802f08aa0cac3eb882f007218c429091c48aef1b642bb4cfb8716106267ac54719e933de290863099eb0e2c01c95e499e30f1c1e28d3a996f04dc856450b8716106488c450980ca226c9b2438b805e037c03280390a161424286834f06a20d941b18cb729a6381c1c58137215a383c22a91bf23f61f6c6df877129ae512c7024cb78a1a142c032834f29a60d441e28e0c990b04b40324c598a1632da4e9cc5919fe06ac0ce87190a1238dc163850101f204f24e3c9d3190a0ffc4e34ce9844e25a266ec52f0a52167a66cc489196d2e262ae877c939b02e41e3921c920f181411b48a189162e22389c37d0ac61672336c5290b390f46285850907a115de6f894fd1b79145622584491ad610d4a6f8e26888b087493f44198a8e4692077c3ff1585019603280ef25ba1bc2032c06518b233fc389870b0a121064077c57b00cb03bc1c58065088a48e4856444580ca06ac0ce814083c70adcacc40ef80ca15cc37892a080cb337433681e30716463c0328d0719b203bc2bb8cf681df00bc01c85ab01de031422185150fb61dc4076816b19e103be67d844529b653f469b81d11a16228467a84551399019633681e3005e0e2c03280ef1a76241c6ca8e1922320eec03c81d101864cd4046490799ba463c2bb40ef99ba463c07785778af6142428685530b5e004429983ae81df19b40f1838b231e00e40ce81a51b2a15dc13d94db01de34ac0bf8df103f205ac4f845778cda0e2c03281e3005e33a42bb94dd08aa07341e78e1b120e023403c933499d319b41c581e3231e142c2848d4f017e53842168ce89a9f212c3ed8771005e00e462c8cff0a12353a6cac02f0072316467f8509018a110c42587db0ee2353e07681612c55348e2fc83be99d300bc01c8c5919fe1c4c385819d034a14240bf86ef19d2140c42583b10fb61dc43b38d2302d603b400596a89a4700bc01c944b1be133a66788d0b19f633dc719924b0a2933760d5819d231e04ea2bdc19d034a05fc2bd466d8cda06748c781a502fe09ec2bdcc5919fe1c4c38585090af519b62a5918f18b233fc389870b033a069428481d7001e004c0bf82dd0cda1a642bd466d8cda243e9af889b843a4afa336c19d034a05fc62c8cff0e261c2c284857b03561c64a8582a123fd13162978646895305aca8444458a16142467494d719f500e62548039088a536ca7e8dd0888b00e426284a9088a37446e08dbd084233a4262918f0952352c01384431a3605ac6ca8e171b9d111601c84c5231e094438981a50a12143422282dd0cda4ccc2a581d723be003c0088013238e0934a858e0f0a6635ac7138d3f1b6e342c01f83af018a05acb538e1b0eba226a336c713034a0b742228039121e078c015816b19ba0e2c262918f0cda389c6db8d0b255603140e7807700ca4cd44254cdd898a463c2108db72556385c722490f8e26069416e80391a7e19b6128854d121d14562a08514888b00e4700854d04a21c4c0d282dd121d00e6262918f0a16142466e94d70cda078c1328d230a12142c262918f19ba535c33681e304ca37c422285f9071614fc01c8d9d039e353c3be87d1109a37f26a7c5ad1bf933762548dbd04ca352a336c2510a9613140eb800f238e4ccc8c791df0cda09946f88cf11a4637b48b980c5088a151c01f832b0fa25a9c6ce466d84a2152c26281d7001e) (ReplayFast.packedGroup 6 0x2a9c1568ac2a7db5cb456053eb991e05cc60e8a6112223232556c30503612a365568a8ca43f4444841921f1f894f9e00a86eea49b114492653d9940a27cc15689f6a79b1c3438f85f49507133c54153c780aa04341a653bb83f216262ab85891bdd4ed61b393b4a7731c1ca5e53b586ca3ac29d3d31b02bd3fe60fc8ff8876b0ed47a953a18a4a14bc32045b1875e12ec1ee43e180fe056c1d7433f867e008203dc5b100f60f84a2984a6a733076c5dc40cb91960084065813ca72f0f5c7aa8acf271730341558ddd17714e267c99047083241c29c2c3070a7246ac390951aa6f30e245ac536fa54a2d5a79cc3cf1e714dae5498abf054a2a8a9aacad509062b4a9a9d1131f8e10648425351a0463b040fc910ea66b13fc3178506a66342fc1e78f28951b2a3403482b72dcd2abe5578acd055a2c0a997c5610cd14b560e3913725a94ca68d5829ca61f46ac9b852fb834e0664258837902794be67a88b7885230a4409d52efa3560a82863c455218d4bb62db8538a5cb066c0d48138a407211490152df9d420d5c8474fef88963fba89bc0fb11d10ede1db9136a5a31c5c38486a6a59b0d9c75952c18ac65942915c30507a2142c91552b98e3606a423e52b38b6e197a48cc36312314aae36282daa5471c3c9514a4989d62922951c5b723551cfe1eb83dd0732140208bc73f022d4a863079282a52b0e5c8d35293adde46e2940cf630cea3d9a93bc039069546a600e80b087171c0c1c5519380a607b27ebc03523263f5a261c4c3085535560cc8d55235149ce8d583d09e93126cb504e519ca20db47a452718e6e2362077c0ef128549be15d9370a0d7114422a906aa49b11548b04c0f88a2303a917cc0f08aa4ae2915c6c50a7148769c486630a71485e49889a32906277a60dc409137b0ffc60d46fd837a26f437e8d7a9307277c4b789dd1306099c4ca521394f6520c6625207802a244a8ffc3091212485a8fdcf4d06ae396a8c5c52d231547be1fe89caa3cf4f5c97d4f5f888611547af51df81aa4a0a77bceff08823bda8edcf2f0ce63cca8e5c3bb1fa9471e77e83b91de947062838a3b07ad46c6228845521c546b62278fb29f9746b473683571f9546b61b683551cc946ae33286610a7113260ad84c8a34b11bc97949d1a42a27428c7c5b507a1274620489d0a31714cc33451758d161a541e851739ece115477c51338c2a1b32897c36706a23ada893cbab0552305a892c199034e355409c5119919e447a67dccfb04fd42d675283572169432e1b38ea4a15b0d9c743505da0ba42b48888677220542b633a8679220d3b2e0e0817e9d1f45a488084511f813a2e893836d06aa3b2a081ce8f02063a2a747c35506ae3a3a713c11d025206c2041c0831c4d417686090bd0ce642e20f2c6750a7e07927a7ce791ffe3ddc7a790248317447c387818aa0331ce447986ee9fc315b4bb14fd7863a13fa7a7c029100d391639b86ee87f30fe44d04e398e1e1c143524e35893e19a2437c86f171538ce11f80209c5f155c80c4e27a1da0db475b4e258382208a70fd18906fd23de47b85149c372be429c4e198a82479a707c131023e06c2706c0131b7d12be09081330361119647d81b088c7033c010418d902220343fe880308c6119437e818d095d381e2418859276a568a702c0472931380693994369bfb06840d380dc9be30e740404ded8d8636ea6f5c8cb23b5379e15680689baf01fc0d84dd584a2092a6e8c71b0e1a1a9a6e7c07f00fa214a6e2c651107d370615d8d829b7f1c841254d83a2ce37742b085a0922b006400b858d12292e166c183f91b06102c5c244c1898236ea6dec5f12a4936ee2da83ae95a325141ff8ad09a9f0aac0ed8d4e963f0ffc58f4db7ab1626726d9c40d2ad136962a186d71e9e59a26cec3050a6e0f423a9c0c502da00ac3a9876901d936560ad839b0101361605d81b09b072dcc1fe8b6a9aff05646b9c155004135ae20695349ad301fc1d6483f83b60abc41f4d5d91c202f2258c1990961165e183810b03611646160865d093e1cdc60486a70b22165c00a85150bba3f5a6accb932aed355607980fb1151354e05c8ec28147071c05181b09a9f0804b0a91f69a9759b49f04aeb95d6102c4a2966d2e452bae56c895107f259b45754d47873e1b1cb3a83f29a870aecab841978472065a69fd3fd056e506269dc8db1a6f22a410b405380a6013c0d8490b80520f1c8974361807e07ec1b0890a9a5f4b2c9e4842e9a5b151c98a4d2b84ba472a403c455100e492c00f4d278cb612743534d1f854a36ca607cc0f0876113c7f04c0f981e3fba68dc0af24d1344e35a82e922e934460e29302822f196c24c86aa81b7199c08b893301b60084470815903612a365568a8d00d20ab4548403980723442484c0391211060601c8180910300e4440487b807221ea48ec0391239029e01c80a6897b00e425e4d0f807258fa685c0392e6d341e01c91ac99ff00e4a574cfb80725b52668c03919a133c601c918a999f00e48654cb780725112642c0392c9d316601c8cce91eb00e447a460f8072183a57cc0392c99299601c963493a700e499848d980725962468c0391b09214e01c91c0908b00e46bf477780724932356c0390d591c8601c93848e3300e49e340d580720352385c03911b11bc601c93528c5700e4940421580720852302c0391089))) (q (ReplayFast.packedGroup 6 0xbbc5c046cd8d9a45d2310c62118460bc4521462185d618827a9c3c71ea53efe22584351f7d5dc6204894a949b5664526438d8f1a0e32bb6d24312115da6a5483d6aecf05242565765ad361402b92c3392d770e5429c568f833e5a3ab5ac71b0e1a1a8ab08c717254532c64f683ff19614c46017931081a7034cb0845718baa15c2ab2c71b0e1a1aaa917caa32e4a2b6a607cc0f245d1a9638d870d0d494c76b5a931ca3970d8cab251c7a38e0f3c8e54aad8dd21afc6dd83da81af035c0698aad049158660349619152615fc5b956198b06586264ecc9d2d755d8e8c783acaec316cc2da85772d6d5d7e39b86a4aebb00cc96d933b0a9a1aa2a7ec73b29f95d6ea8e8af8a31f16cc8c7575794f2104449857558a020f7249ec93d08222a62ba9cad308162bc2571d60d08162b8aba8c4272e01485657884111295320e1c48b5c885b12cc21649c5a42a27141ff8c82ae9f10242038950a837582cad9496da83610441fe896ca68b534c6c785df01492df65be841112d532169a28c84ad6b160cb5a8c42a63b5ad45644ce5a63a3394228915ea4e70c1c939553baa760eac1d486c722e95d367b0816b1fc55d2e9418804ae9313e40c246658cca4d8aba0d1cd2dca4f4ab9ecadd1566344c4fc57378a5a149c2cf57358c7a4b42b99c6650cce46ac1ca834cae5f3f9422a9158ae5b13942718a5cae471c3c38286a2ae230fc438b87110c322392b79d1c107b919b6297866ca28f10ec8a356ef85de2f62b73c9bf2dc710446454a7d947229f41718a46adbb0e244d156d9833605fa88ad115150a160c50156d794e20ffc49a53f1a7e25c5c20893f0adab23941f842f38f7e0bcab63cae30822251ab5dcacf18a615fc62856b994ce0ff452f56b58b0215f456556b394ce15fc53456ad991a2b842bf8c8aad570adc9e05695a512307c2bf9612acf316aca6d40b78a8202dc1954d9d8e7a36722c8c3070b21242e1b3890aa3c714f48f149cd86ce2732a7dc4ef29f53f4e0858fd2906b096c41a4fd185e23f42434c44310d1230639388c08453066411456758d765ccaa78c3cf29e123d60e088f4ac47588cb294807805e201a3ffc72f0ffd59c604f80bc9c2f00b470b4169806a05a2120c6c50481489e0dc92269a8f176c6a340a38612028a6a1c10b1a854036396900c8c8709c432154418c2a5102b34c3772d2911d602a84748b4b07642d2565f8ada0f4284ac1b52129117626f845c92ef00a44bb4091855e0242a78c5ad2eed46de2a094f085ff0bfc8db557381b255ca499c667126558ce0e09632acbb0fbc9c649bd937a267ab2cc3c5078e3d92b2bc15505b9593e82590bf2c9b16b4a6d4fef888e3fbab24cc7f07fe26fab23d1c10a0e186439f8538ac8707049588dea864f00bc193563f9f1a11548344df99bf22ec41578c36ac770aec8b34fef88923fba7d7c43508963eba44fc787113d16c62d883d691772bd445d89fcac73233414e563591ba3b2a610d63518420acca848ae498432b0415a8c20ac6b2a54a848b58aa9f553c526562f874e0ea4296801703e1588e1ba96b2ac3b30e41788a46a277185ca2e91f4a24f44ec8ad448da24e0a9424655fb95e657ec562561181ae06c2120c24126352eae1558ba290ff163439e890110fd2dbe5b782b1054e2eaa706ce0d03ad580e4fc8add05de2afaafcc73d0d49289652682af1449576e1e78eb2aab303cc09e550d821a54348be53cbaab24f2aa86c71b190914d629a950c95772ac454f82ad15752ee65b48c5317d231541338bb88a6b14d417782e115795436503950d13ed571611f82d6835f1cbc0d74be78dea18bc27f452b8a562d220a6c14d17cd54d6a9a925eab770ae417795b585c22fc2ad4c8d325d95686317815eab3b2afc58981db1755565614392ae9ca73b3c72983b91cb13b3e1e783bb1d9d2efe59281db177d4f2e5ed8a4305d2308a6e1c64f1b85162e9e5858a99b330c4247849519b1562e50b8b5705de2dda431c86316d9162eac5858aab23289c1778baaab17138c2728a6aab07224c086849d24360502abdc65b181155a636188d307a1487690e83d0aaaf0a1c2bb55418e721bcaa9ac70f243954c612882caaa5f01fc1d4552d80a607c2a95c5950a71142e285831e850b19443d58843050a096c33f551f8e5a189ca8b900caa332be49d74cd18b2e46ac668550985620adc0345507850e4abc34b81df0a1953f635f83d0a9eb53d475f81f5204153d60fd81f71cf153c601696b8861f1cbc18752b38e1e4acaa73c0fb01e6008206dc30701b5538606a8430a9bf055447154dd8b2e01fc4715467860a519aa6dc5452c3a16fa3d1c7a31059535e9c6972ea97b174c2ea863d122552d60ec81ef0b4b337c2d254af8c4a1acc36454a98bea48ec6af4ed39da652e2a4cc6c30eed520e0f880171bd951ee56e84eb13f1519e6bf84ae8ea7060c0c2803111f510fe21f8752a7bb4f744fe5453833e0204466544b981a3154a418a50a88b10bc402544185aa035c127543d860e233401081b101ae0a82a19c365163935a60ad8d689ea70ecc7a9543189d62952a16c6a5026e2e62a0cc23924dd40be27284e3140d1386270902ea82f0dfc4848c3ca81f2be4320539986c65e2a58ecacf27322c72626cc4d0916314a642cc852ca214e2909d213186d50263318570a7fb0f0c1e38f30954f) (q (ReplayFast.packedGroup 6 0xacc56d435d8b6a0d748e7890086bb16d4756874f00aa179c2d08563218a0d74beb45b5af9e4c9409f925100aa17c4112821d044e345c76685930b1a55a45b7867b06965a8cbe0800f0032469c0d981c101fa21fc651839f0b6a13fc88f96bf091e26fc5948c8f1912321c5308c1d012e11725b7c055027e345c10e82251d9a163428581ef0b2655a49aa8b6f10fe03e488c873f0a0e3b7eb5f938a98af26cc1ff8c569d9b572cbdb8da5ad62336268bcd170b1a04fc2c995692f9e01542f885f306c648e49119621223203cc43f80f90e7e4a84ae38c4a9a2f01541b18c31021a4b049cd490183be17c42f38ead21b615140148367246e1f548e885bf0b4e2402651c34b2d4601441ca91a6949b4d74b51431da27e593a02ac13f044a166418e8da500aa165410e837d271a488c4f2c599044a32b428396bf175a11ce13992ca867f078cacb80ef87fe345a02ac055044a166418e8da52f9e04fc9288595043a089c1be938d067e2794239838b247209cc1ee901905ae133429a8501254a0e4c07749e5951a042c965829f2e66033ca9b4473843a089409f97cf063a01541be833f271a16646d292510be217cc2b980f3254211cc91c827307ba5ef480c82d72596133476c968903c61ddcae18a25149a19340dc82af233a1b645db44738b32089411383dd1db248e413992af259614046fc83931946279219fc58f0b3216542f885f32d622a3407d80f3067e11cca9a40558b2a166418e83d71d9a17c4112821d06fa4e347aa805517593b36112821d2d623d545d64da5827e4604be549d79946275a656d2392031328e1ff8ca30922120c65649d793ae2796248848313c90c7609f8595063a488c2f985f10b2a163cbe7813f24a20d3c11285e704a203cc07c837d27fa48e413997d705ae369423992a09b4b1bd46d295c714f9328e9e183ff0916328a6d2d0bf216e42ec6d290c0863b04fc2ca831d244603e42838ed924724aba18ec13f063a165410e837d271a3b7c91183b1027e5f3c928858f0b3216541a785f10be603cc07c842d1db24a8c29c97c30e7e042c14c8ecd255d4a8e11285e70e422be481392ab2fae571c53e964e9dbf087418e837d027e5f3c99292510b2a3894b5892230b1e16642ca85f10be603ec079833f1db2487218ed7cf264a04fc928858f0b2a17c42f991a707ae0df49e3814103823b7c8d9801909fe4a8418e4edfa44603cc27f847306393b662c7859511e61b0c28048a180d212444504ed19dba3b4476c8edf1b4b10f46d24055a5460a7c0d380552f915f661d28502afaf3ab486d8f2f29e24132beac30524561c3cad4872126355a26280969b14f90cfe299839d067e5f0ab29cd1d1b2e3794a788ceaab33566452653e98b4a54b21a2d65306892aa6086921d190a1c5cb4493e8952f2aa456282a5152d5f4e0e4874106355f469dc91669c575c4cb324aef8912123c577450b8e7a4c5c32e86a71c56183428557cf833606a40a055698e7a04fc08692090cb65c04693819b0c1655a4a0a57cd8e1e195cad457cb81f22a32be4d1a723655f1e56d8aa32f8b0aa4549532583324c92be1c539265e463ab7bd6f712a5358e95280ee920321fc39e85930b1a24046b186a6af83158c93b57bfaa12305c15a8b56af6f57cc2478df89be300846f885388bcb0f4442285e49143228403445cf8b9e489abcfd55d1c92576c1e781f92029573e2b1867a9adf0fc4056935e88eb211429c4345a7920d146b7856b053d0a6e14d8475053139f6ae797b72f3e39f2bdecebb03ea4072a4cc5e329312b3e56797bb88122512bdcc36706ca3b6abdbc1f703ea3b6abcfc1fb03ea40d2807cead21b20db48e78ead201e436479781f92df544d61dc9134a93302bc10b4f09a6fe14e2724d79f1c9207ec0fa8f0888e717c42f98d0f08e65262bdac3d1121219a2bd9d1ab05355ec60048326af5f546c93f57ad8052017abd5c5410a8a4392bd4c029005e3982bd3c16b2279402e75281f920155e96224844b1f715e8e7da90e7083241e2bd0d04f1d0e07e47fb579f9e6639340fc8f00ab4f447c38795a6af3b068410b579b81a6093abccd38d06f95e5e22490e8acbb597497951dba3b63cda30fc61f0ef95e56029935e9ac71a44343851515f2358a08ad6b103da4e340f781152ca15e4e2b1859eaf23034c1264c0b85ca0bc4605577b91ca0faaaddc41112a55676add959cab1f14d4242977b0afe2932541c4e509c62a0a611d58f1845587616f82ed17f129365268be505d2311a0e1c1c32c3a2d72bc4d78918320bc4520509b8186031484d54bfa97e08aabc7c3651bed1b3631d9723223d1a5634a8af90d995e361ee83d7097236eabc5cc55181a0bbc528546d982e15fc60a4d8b97f2308c1708a6a94fb362c53e946d18715e2617682eb14b95db6bb6834aaf0f12ec280578595ba0bbc4fc578187123042b04c3632c115dfe3bf82eb14a5500e5c98500a27f500c89f8b7696e32ddc5b8940326dd5df626784e318ed5bce45396f2aef714d4242857f2b315de688285ed2205362e6c58a7ca29b10241fa89a088735de48a684391fe55de621b844d1fb9430e47585f49963430c4d149d599620ff420889d4994b15fc0b94bfb97f64da46525727ae4e008294bc525252d5dde6ca85009f7b3e147bb8fbb00f63ef2bb9d6ed0be918863108b591432) (ReplayFast.packedGroup 6 0x20fa829c091276a414c048805509020894113895f27720f741eb9167099a2a34280839315862f8441f94f495875bdc9ec8aaf0202205c3e683ff1bb62b0a553caa715d9414e1d8809100aa120411293f29db319dc33c8f709cfb16b42d5905284c739f413182571f3139f67e48255210d358e1cf84fe985f00bc0148e6297cb233c3774065807206c403280a900410166465805897c30b7498d8273103d2c2e8d59166956b158ca8749e58c4e562248bcabf2c0651ec95246f18a6a29f4acc82b7055e5b020d7ca51035e2fa2303d78b26b90cfea4682d70342245a048c5f30be2089c02a854b01220cfc2d084a10ac2158c9ce878b0ac61584b4583eb035a12c425e80f325b90cfe048833f0c0e4b2c8b38d2f0cc21bc44f292dc8de3163c2a58055090217cc2f8881f16aa1bc455a92db0026093255ac22504ea406428396bf181e2ad46468c1d14c224446474607867e015424d858f0122152c11285f30be22eb45468f550c0e279607c89e4867f015424d834f012217cc2f885e72c42594c58588f3067e4abc96582752a312c2e2f3834f2ca64d7402a83730b1e152c24082250be617c4577938b16f2074c73e93cb0e7f03e45aa433f8be617c447992af0eee2be499740918a9601541ee83d7012253aca3485a1094215842b1939d291238b425984b1003a5a2c1d7409187ae152c02a85f30be2163c24d809111e64abc91c92e52a32181c13a92ca8123163c2a5821d0be617c4048810b270a1cfcab88b5501ee4b6a048c09100aa0dcc24d858f07ba13341eb854b0902087411285f30be215cc1138a8d03a639f430380df01f248e40b48ed90a02591c1c9864d067e14d46b1433f844e0cfa41fd59903c60abc5129465176d0cfe19f92a5185e289439381b9244e203c3b9890d16162f845f2883f173d181e97295c32f85024602a849b0b1e0d3c1eb854b0be617c42f39653012223cc3bb92af0c0e546413a92cb2f8502462f3834f2ca64d7402a849b0b1e0f5c1ee854b0902087411285f30be22bbc9c580911a5e4e14be7873f163703e496e409195de13342a585732f861c8430797cf25ba03e412096890a6a56641c4872d0c462c6c0488bb6af9f207c5aa95df0de229f2be6c40d2b0d5f2e4659290967f13941c4448d891a2cfc0344f09a24a085a59fcb3f055a2d5a378c6f11e115f269e484a094cb0d2c93b801702bd0c861a7895f24764f345328ce0846b08d419042fd939226fc4c9898113820bf44e157bf8b3216341a589152f81531606194c4af7b0f147e34e6586a23992bdbc15324855e86aef8e6703ea3de2bcbc40d12cd5e261d38f50af0b4a0caef564fa76a4fcaaf5d665240f174c2ea9206a1c3141c9fe4e2f8aaa38ba36ec6dd21d21b6c8705537aa6e4aac36c95ea98c331841ff89ba985f26b41ff8c2eac5325544a182e312814b36b4d84fc8cb31964be64e859dd207dc74250ada97a599218ed6212bbe0c7496690ad2c9e16b4b14573399de342436c8d04ae3733ac1b39652820306f408056fb8b26163439e868d07a21b0c28a9754ad470f3cb1445bb8b764952ac5c9432e362552ac3d56b2b0e24a28d8d7892b1546b68d891ad1f71593e7268f110052579aaedd5db1c9958a601693daabcf16b49ed4d6ba09e0db47434ad19ad62b42a29d1d306514fce2f395c728a64fcc78055c7a5563924bd08e098a8a3824b855569a7e6514a780c2270bce3c044a35453844e179c78083891285430e39c90c29ff7069ca294e579cae07ec0fa8ffa9e03571c78080b92df639da780ce4d005255a478055c79d6202e479955698aae55a2ae1c72115f209faab4ce191e6554de873901703f23ad23c6c78d2e150a6e13a829aaa6b4f145c989969f2f096c1328f96a78f0e24562538ba1d2414475a94f11e6d4d7675290bf1e5253c48254e7da4561c3c73e45bba3a616ea766d5e721a523b62a288ed246d38ce94d8e33263539f694d931b047e0b74010819f0342016202ad3551cfa015410e8225271a4e2c9e38ecd22ee57cc928935d027d3b369e380551cfa08749c5822526aa3b329e3ce7d043a4e3402a85e723965f5c02a8e7d043a4e348e5938b022a4d54618535da772257c9ae9370a7171cf4b89926111b252d2807c21d271939f602a8e2b044a015473e900f26aa4e2a55acc2115c22b044fd823925ce2ad29c5c05527725ee4b14535580aa0e0a807c225043a0e0c7664473975a11cc6104e7d80aa179c807813f1cfa0e0cae54e7da01e0d8c73e844924725e84724979729e23ad273ece7d06c64d529aec2dd02d14d56bd0979f2f560c943ea91d123ba4aae759901503f24392951c8cf255d453610e81f08b8b17140a04bf394c230741708bf2a1bb571c86e4ed1a65e1dda651c60f08552bbe57c968c937b5edcae54919a20e110487b45b595de4d52285ca7d092256621aed14d137901562f385f30be20154928813f264a5f3c2da92a30b261634ab4835d123219ec1a596a32f82003c00c91a703820f1407e92a104a221fc651839f231e13fc34383671da10d76951813f0a160d742da80550be20894955936b15a62afc07c89f925c6541cbc252ab80aa04fc11285b506ba4a8c285858d043a07bc2c985f124465964a83887f01f21cfc9c552a386ba01541128b6f0cf6345e2b1939a96df57cc2a592cf1b052406bdf8abf1526)))) (q (q (ReplayFast.packedGroup 6 0x191a50bcb4b16ae0b8450b49f585be27d2a90cb5d17be0b945235507a3561072a81c3ed07d602b4af149d1893e0b2a4e2c9d1138953560e1814d0c26303aa44c4511f9151ee92f871b17c151965c9948d07594fee1b197b8a2530a3414782d5117a06c25f8d3fb17e2559c52e4bf185e20b945f842b9857244a4b7782cd05d20ae250acc1518f60bbc52c452baa42553a1c7cc7d05e2296a0a6c52b142a0e3c0a649a187fa10444d0452b871e14ac50a4a6b94d60b9c51b52f583da49fc97a5455928a104456c5453881a102c4a8433f85ae067c19f543987ce0dfa5fcc2f105ca2fe2a04d74f2d8d28fe0548a3ea7e72d6452182e517b528d616f8a34a2db340c8b68c50925f0ff4497441d883a0b2a9ecc34128114e5e0ef836b06d234029c5c4492ca9487628394ad24394cb69968b72a6d70e244ce532d882225a2972d5cf0b3d05f60be817b03613266a5c8b1123712f5ea5c8b1127a528be5178bd705d22e9a5fbcbf714d20ba46504bc797ee325464c8655178d4aae4c08993138619544e0521d825e3b2a464c081119146de17186c89dbf02e48db4df59dbe37d2903c61527890b560d882d52f21233646682a0a2971afcb9d514982d63da28a3d4990455432e69b822a9c3b432c70e5129ab6a306261cd15f08824522278c4f122191bde37b822a980757d461c82df1805432e2278447228d42d610b822a9f87134c6324edf888e113c8834e7fadd646e41654be1821a11ec3838be08c272e4cabb86129c3b5d142248435229537d688084492219184e98d82d70c2651726f9ce1d1f8535ae12082d711b65e726acc37f273928aea1c8a2a9a671b0448e4be18e1e1c5c90e426f84de092c083813a945707bc8c994410b49280606c8a2a93ff27cc4ff8a010caa27d257acaf505d22ada5becb8114320ba45a64b11aaee2e4c8fa4abd96222af40ed8ba896e31c3c38b871b24392b9e1b181de81af035c1254a8fa77e4624a4c46f7a932462437b48e79ab2350241fcb7d0c0f101cb8745bfa64e46241bd4321847237cca0c42fda8a616fa048c5250a5a14bc473930e80ab024417e95eb00a90c7654789f105c22a4202ac09105fa2b9cb89849d09021c5c657822500aa20fc18e873d1bba0c84303913f29e9015617e809116e2481c2e486ad0d1201525b8c2fd012237745b8815116aa2b9c388950312252dc604882fd00aa127c24e873d044a20fc18e8ddd06424dac8d894f495cf0bf4b328090958757f422a84411fb92b06894932c922f07dc0fd8e7e907f024485682fd8122015434b868d090208942cc85930b1a0c746ee85f11b3a541c17e8607107e1c549729455258a4b7439f85352c8e37fc6fd8d212b5e33bc6fa96bf0a861b5c05c9390907f0bf40488055090217c4a8386970d1a127411285930b1a0c746ee87770d865cec48b92dd152e2d5441f4917812216342c980550d1a1ddc36182fd090217c4a83891685fb024402a84810be2541c3468d9d043a1a5c1128599063a377417e8cdf25ca51540fa92dd19ae33bc6828ce32e661cfc1e4854527221034ace42fd8122015424085f12a0e1a346ce8697093a08942cc85930b1a1ddc361973b15820bf496e92db16aa5e840078a7d283e44ba17ecac101221634113859300aa1a343bb86c3090217c4a838d9d093a377439f96fb0a025afc20682fc958302442c6859300aa1a343bb86c3090217c4a838d9d0d2e08942cc831d0e7a4e5c8c7831f0e422b0496e913f04c62dc2560c0910b1a164c02a868d0eee1b0c24085f12a0e08942cc831d0e7e5bec2808ede922f089439f85012df62b02303d36b0e7e245a18ec225063a015424096212c9d0c760488055093a089418e812925ba1cfc2cc80550b1a543c2c992a30d1a12042f385f12e3658846ce87772df65efc30393cb21690c765aa92e5044a024402a849d15864b6c00985930b3201542c6950f0e7a2f9434685e70be23674950831c9587024402a849d0b321634a87827f085e089497285930e7a2f942f385f12c425bec30397cf219511ce2f88d9c8123024423982250e7e414c239938b0bce02440b0923915862b9c04893b517c12b0e72492ab2f3e54dc561802d0b8234cc6b54ae7844a02449da8ae69c5338a4a6a8068a7172d542394ef79ebe3bda563c0f101ee05ec4548e2688e702442398ac7044a4e2a9e6d2390c5d289651293d8a73f37e4afd538b869e1ce49da8ce12476430c1a28a8ca6bb3244b3750e1961657ca829d7d115192b1e04884730e7248ec8298225158e438427f862f26ba2a348b38661273d4d7604890c308e543869c986f322ce1afc35e97891759414e1128ac708e6024482980552f9257ca829c73924760f744af93cd09ea505c00b97689e03459c5464ac7958e08940488ae717c358847804ae7876201542409568958f02442f38ac2928f10344a34a25944a0adc1558a2e907f1404607447388e620fc02a8481044a141c560d6bf15822b9c4fd8ae105de4b8a239cac7107e02441128e491d0653d41e78bad184211cc9658d2f2d9e141c53e8adf181d2b1e04893b5107e024402a82250bce2b0c24090e127d92b0ebcf95c6907f0894829883f01220154240822727720f741eb9167099a0e14b7b93d9155e0404561880d102e0e4c40187cd26ae376c563483f8122414ca7a822512be4ee48b38a8d17c2) (q (ReplayFast.packedGroup 6 0x189cbc49588af7f5d4c3bf8a53170a0bac97157b9951a24041a28ce0af5b0a0c54f57a1af3e5e023bcc77905620a9c5d8579f97760aac608579d89d63df25e9c2ab17a55d460e59750af3309ec2a985af0a9a131400785330c1a07c4a8355d7a22a27e452d857f14b14576aeb8137038e4572aebc223026e0a8c240822724420f7426695d6af1740344f45789a5c627a2bb8d58f19ca29f2badc5ad23a555c67758357225527a6ab889e8a81b02eca06806710a25d6c0f991890a5e15b4a70847eaeb7503403881c7239a5b1406994dd123557a6af9840b2ba155c6af49570a9c3071c42894e0ad8b5b148e657518c6e1ba437597b4917b1bac37488bca36b2a4c55f89f915a606ac56b47f38fe646d280fd0bb2102407c88681e522112bd685b844121812ade57a89fc917722ec55b814713f95d3e5c994a30a015d1656492e314055c6e2928c3cab4301fc1d5503b8d2e168a770d3c91bba128248bc9171dc207d481d44c58a4a13121d2c3a509fd41b6a5195a08fe31fc40734003800620d4836570f84ba4442b7dceeb04ca39baab0d561148109068d18240a3a7150c2e191d3237d5bbe9fd941f0cf55bb615282b317a55b5e1b383651d3d379e6f38b44a9eb363c9a2852d1ad14fbe01493ef2f590ede1e583b6a01753d480556cf8b4632745d690d0a2bb089c8ae50d1a1ce43447da80c5218d552e25d952ea1eb442475e81f9203d3fe69ad82172932552a79ccf3921e93c567fc8e88800741b478a802d109a22d40014e519ca23bec7b884191e451d462a387509e2b41b41e78834800750dc001816b1f2120d678a8f71106a3c8a836d06d1ede3fc48b190af005653328aec14327b13da68ae8f6f07963da28aec3cf079a4572b63d61124dd4636965918d2651462eb63840b2316280aa59c679296558362bb85a2a8db100cb064241848214e298ed31d28d9537e8818ebb03f240729eed3dd04dd05660ac94dead8f2b5c26a89f8a317135457d517f829e45fc8c59762ad83069c06e8a3ea6f34d94bcc4b7b96f64de2b0ec8f312bd2dee5bd80689847587461156a38b5a5a8ab44c5f3231d258e4c5968912c531061c4899e949329246205157878a455ab44c1db12a5597e25f83a8acaf3c0c7a05157878e3d0a76ecedd206e07e48ab4e47805a391aaceca0107a54dd6a0292689343268420893749a630f1c1e18d309b7f56746df56559eee09747ff565384b609947ba54ab89fa52b4a55846b29e52e0e1c4896685432e0c1ff896e82271c5ca5c82a102265bb2781ce4f03f23c0ab27ca7507fe24e22cdce670b362b0a99fc0f90a0d0cee0078019067532864ea86230b9913a699f84e9194135b60358d6c8dbf1c9436f41eb83d6237a6b9c2d7291a35ca921c1ef0ad2490cb2f564787ea10244e544e9a67e13a45445635a4b63b2ab18d1b306f902565c982d70342025220dd70b078e106a61cd6311871582e204899aac075dc45704dfd842e37f469b551f843a43c219cc3392da943de03e96d4a1e30dfc9c68054887f440487b8f3d21e210fc7e0541b995227742008cc0a7b3582ca0d4ac786122b1a8f1c3c923c5177e2ef93d8a9fb0c0ca7e411182225d42260c07f0981078612e81e0a5671c5c9594e0da8223832142c2a9050953760e394dca9a3112c95a440588aa101222ec1b708b950b6248951ea7cf1cdc9f351ef8e6e50b28f3c2a323cd2a0e54194d08b9b173420891ee99970cec94a4a8199962a242698a80910b08f48d5829f11b6221219dc33b2b692e96aef8ac303ee3de24bdcba5082225eaafdc93908222a1a464c19f034e2322497d6d7082224baafad57902e205bc778492f925e5b5aaf5ce6703f62b0aae7c8fb0305332e27584d51995565e384831aaaf33eac85d816d1e51481e067864b240e091a7fdcffb053955beab79578aa3714bc330951aaaff01ac47e4b8197022d641718b4caa8b01bc035802096e31c1c5b8441b805a106aa7fd2bf2d6e2c2a389c7130705491e0de94fe9daf3b5c923426384c65512a81c24b2cae092286bd0e321ae19cc86f497d856e0abc4be50f3806a234279dc0d3048d266eacb957f13360b8449c452b8a5601a275cceb901723cea875d0eb21e6415403d901e9aa7354c7a24b7b89162dea1f6d1a707da177c1a54d03ab5e4cb25fcc1a11ad20fb25b0d7cd23612d7e1f7938d2a052d2647291a6967b340c5fc465596922d8459e865516bd541ea8382caab9b0c1cb5a82caa94b004ca4fd49f0a5e5292ae3c1a107e20f82ae1c407081227b2adaca3f07e156be205840d12e956761828246a52b008451f9294934326844d4557198ce15fc63455698ace363a74cc3551d31559e49f894104ce2552877d0ef06ae3b0a774c36506ce3ba2668ccd10595197e32f917ca7bb091c30a82dca3530144058516d801e4b6a02cc05900413efe7df9100a0ff248c2088a1ca05f05b40b88fc49fd340bc9ee4c0ba0fe441c7f48259214d28f66058a8905ce28f28b5cb0309d628125fcd16d080e45aa535cbf914d541fe8d4826504ba41fa8d4cfa104b63f02632c42b1009295e00881d689db1cb433f44d789ae294462584db189d135e26b8c6509ba295226bc4d709da295a5dbd1ed11a246a407e4ba997522edc1708a309f873f0c635554fa95a58d42835537991a122c643541ba836101cae64b4baeb6) (ReplayFast.packedGroup 6 0x557486840bd838e069c09e80f311c1027e04f81430176050c0018095038e01b4468813d021a067c038939924ee149499d409f813e000c04a975d0285027e1118003038e050c036809f11a2504c0388095038e04f4085848d021a041c113933b0a52035cbc289e92f45027e05d81428007050c08f812b00e201b40338095038e027c16382c307da02ec0d8815b02b2108413680bd012a089c05989e900065822260c07123fa149403894d323fa14b429794e117c10fb604f82c305760b1c10d8143025601c4036806700b6025451a815b02b2108411380bd01b72b4c6088b2113d2353c5dd40bd844e2d1c40280bd140258aa04fc223038e086c0a1811f00e201b40338095013e4e6405d938d0362036c1658b1d15d5036eb9580db287a534c03f83ec813f050c038806d00ce027c51a81a109822c760a1807100da019c04a8421267621b429285291a9622f41a544c182b6089c9ec83d707ba130403f8d5f0a0245d4722409f8286071c10d822700e2047c1518095059602ec0d8885102b2027c8da80a31862440c98e89e895d701c4a6991fd0a5e22f251ac143038e047c6c24143812a071c0a1881bab4a05020a1c095038e569409d821b044628d41138279244a48e401a8d5d27f6050c9ac91ed0fce1494aa1881b01a20d24a968aeb29be4e2caea4aeb844e02cc5754a35812a0e0a50bc449060e0c0c6f48e3f06d257ca45ec10d29c25c02324c6a91812192240dd1b12516028a3bfc9090695176e4f495d701c65862191d4b927c60d3205ec6f52ee1028e50b80a1aac20bac51a409fa37244ec7694095864601c49088095064601c40e38143017a569404f80a109624b5491192dd2e35025611183230146089c24f96b70936206c03881c7012a5bf405e40958146071c10d832300e24d64bca849f0936206c3bf82272d7e0dcc09782a3069e1204af885db117a1d0c9f58c0f085e02549e58fbd08a237ca051c223064601c49ac8123038e0c8c24f849b10363324038837f007230f4292955501464e343bf8227025e0a8c24096bf117a1d0ca0793ed27d6505c6728c0f2e761b2cb4a96b309ca43d245ec5db0de9206e1138071038e59c491083d72f1a088c40d96b7075e22f43a1884513ff152c2ce481b80e2071c05e80a104464884b38822706fe505cb8388bd0e851dfe1918071038e050c11184cd044e0a8c24083891855176e111821b2f310c8e8ae877f0bb648440368cdf0e3e0c1c1848303044e0c8c24e89ff27b256b46a596690d4a333c31d85072d7e2c741b2978f1756378a191c5a30646378c4048c9c86470c1c1818c5f2be60c8c5d645db8efe404c03680671036127411380bb095e53d49ec8bf90bb6352a571c22713fd294e27f96be9037086c40d49ffa8da2b8a40dc22322ba206cbc4812109425034770877f044e168c05d885109fe1384ad689ff1bf258b4191962693ff404486f93fd2865206eaa997888eff457424082270436206c18183070e3e0c14908812d13fe2f4c24e8dd91fb61a5cb34966d14a61dfc1ee84cd07120aac81f8d5105de2ea26a8cdff08aa354281fca7d25493f6e908806d00ce06a40d681a30d4a51ac1ee91c10a0203746ca88e29bb348440368715223e4b6c667d4130d492f4e10d881b13fe484411383d717a60f7262fc5a3060e0c0c4f4939f1bc52f4e26687150e3e06b43868303090212845e98501176a1dfcb12838897a71bbc30d94130a9a18dc5e9968b2d752f4eb128c5e93ff086c40d9211060a1c7c0d683070606120411380b317a61274ba98aeb13fe2ed4a694bd3844e457410d881b242204b438f80b309425d4c575846b17a635342218dd897a70c1c18195e8917b13d41ee481b844e2f4c24e901300ce01b405d84af226e071c5e9849d202602ec0908fdb10a232dc036806728ce12bc096915d217a40fc45e940b2bfe333c32e881aa17b404c05d81211fb621442578bd322ba12040e3918b23de333c32e96c31037537485e881aa3df088cbaa818b07ba1de426694592f41462e05d812110a212bc24e95692e3a42f4baa5137ae6e59a489b48bd974a1a24baa83dd0c6618e41eb88bd2daa586a81fd56926b62e94349887b2eda1ba41ee4fdba02602ec0908bd3093a088c8ae8fdb044e5d4c090806d00ce1204a33885113fd3f6e11380b310f25b0c57549ffa31627fc8f78fdb081640fa8f7d74525c6102c55f513787ae39ccae350bda3de22f41ee50138446457424081c7044e488405e809f014212c43bf8a53202644dc5c2977f056242f496e93b4a17b4b8caea5013838e02f425880a1013e089c89b97be97a75e24090822322ba089c250940d1dc2554c80995f3081634fc5e98c42a027089c240915d04465e2409680bb02421284a068ee12aa6168c85e9013263a5cc430594e0a63b575c59f931ca17b4574bc4812d01760484250940d1dc2554c036806728ce12bc85e95df14020f5a85ec2272027168c4f48fb51e66404c505816b2179554e8ae81210942503477080bb00da019ca33812d0446120411395532bd25d4c2d197312bae0d947ed92e3157d317e3bf8a5318be1cbc0db83152b121f2c409978aaaa701b40339467095e048411380b308d62804a708aeb2aa65472bc4c1c7244202f48ae84b10142027c11385a3044612040e391372f724ed4aea877f14a6317c5c281b705d6))) (q (ReplayFast.packedGroup 6 0xdb4751475fa1661d7cb7090b10a7a28847518029078a48643ea90871e4e1d8e3c790488ebf421c7d490b31e4e0f240b58545018e01dc8244755804e02e481487630ebe1db43aa95dd01c93a3e3ed87672051391e225836b2279386e2a5856306e65322510d0b3144242c429e90491e4e37fe2d683c9005a2b9a6fcc34f06aa49248484a21a10e152cb708f271f520f24015816b209250ac3b387db105a15141e48137214e47742f3952314425c2a6f4c1ed05763122510c35321211e3e03b878f0ec24744510809305d236aa4f8c9f105e20bbc54849f193e20bb44fb4de385964f4c8fa94b88f7b1c1c3a0841c8f2350a416787910f7a0bda6ecc3292432391a6d1c5ad0b5641826c2c02f005a3bfa6aec54506ca17b4b814d4f80f2388c9c793809a973e5caa48fb89a671af42db4d1ba26a454a67dc0550455339619c888c999f000c4e24cad838232da5f2c7072edd2c6e0e08a9780de55fa19cc54b06711de63bc8a9686732f9458d8753030a5d24a028cc90672000c9998c9d012a333c39b8cad223e23e438786c10d761b9cb208fd319f5333ea9180032d6e168c2ce866d06f2158463296d5074e3d54b73433996365a3ca02875317ca000c948969f0d42168c2ce866d06722712664c1a32db132b62b29118993b1bac374863b108a167247cc8f9223d11d637586e915f211d25f2cc9d1dce2f9447992af0b2a163c2cc8225195a14e4813860d25b64cec007968f1992541c10e935e99934ca40f98054995b32747738be511e64abc2cc93b704f632b41bc9504995b3b9c5f288f3255e1ce42cc93b704f614cc65685950b1e480402a821d2c5e56a2656cc9d1dce2f9447992af0b2a166411293b3043a4d7c65680551afa09ec9db950691db0f144764cad86ee4dd264ecee7195a2f961138be50f153196a408c6497cb2c6ca02854b0bae1ce41f8900f0ac62c745f285a10d32015262fc40d137d1316262854d1c3530c637a86f3098a15344674c2b87723e72604ca3f1c4d2fe61a293d297c301e40634bd38d3635f20c7d42b271e36aa0bac18f016a05d25dfc31f2e452eae018813c96fb4a0c70e4b43a252035a01dc5290a4a00ea58ec00315d700cc9244ae78bda0d9417e4a6b82924b5a51ac481276615cc2c7837306f21a0c68d82a303e2015250bc3891829278e39894a6937b58c41c148e386d63962470c3cf018d17968c785e4917b23e472240c7805a031c9c047b38f66376a428c6232a2e524a40dc25d23f11d4e27d81848dcf004c00c80728927011c058409f813e124c88e4665868211f2260c36b098116d60d096c089830d4c7644293852607ba21ec43d21f5014e0298fe089530e2456443d5964e076c5e0436f879e595a0e5c16b1c2d071e2c08ccc835f3b0c1b69110833f067c9ea974c833f3f0479e816d220105667ae83bb2261050e39b80951a66391206dc567240902ee5358b7c813f15542ae903480e3392c1e48ea0800702ec91c800280371a5c0334003800602ec113801b00e204ac09681df1ba2168c50b8c5e80db237409e40678cda4eba001c01b00da019c00181c701760464078809f0ea502ee00d806d00ce000c0e388fc814b4e1c966409f91c205f204ac7090e221bba00dc0030dce000c0e3801a80870e1c79c8265238d000e0e38227012a000c0d480a5008601c42d1809f1ba248e409e409f844e029404f8042814b025400181df060e0c0c113804300b601c405d9565137a02941b78de28177010c0368095000602ec2a996b48177000c04a81df008601c4113805b15ce0296ae58cdf060e0c241818bbf0922036a021c1c7241e000e02180a50176071c0018071044e33740368095017a23842d188bd2cd2019c471854b2daa569c1f683dd27b102f608395588177000c9998042814b000c0218227013f01c4b209332808702540e3881b000602540e395a52dc204ea001c21b017a000c0a1806d00ce02540e3939901760564b898aeb014a010c429807f0195010e04a8143017a02ec9cc815915d6000cb8980a5013e1aa431a863b00da019c0e38227027a2d0c08391df01964a541d083ed00865afc0cf840b1915067e89091691b463a3c8a184a91ec105660a180bd012a02ec9cc8003013e088c03881590232214ca6b809502861304001807100da019c0e382270196214403f91a7039614041ea8f51008606ba0acc1430176000c111807100da019c04a81c7044e04f44f1819f020e0434ab494d324ee4d1429791df01964a541d0815927425d4427096bf035f2eb464e90de82b3278c12888052d9e4e7cb1040bd8006027c0a1806d00ce02540e380bd02b21aa431a88bd0196477c91c80710446025435492612536186c31d806d017a019c0e39739281606ba1f6c5011b2a141a0d7c2b9044e06bc1f685b50cca5e7cb968fbe8ccb5ddca1743edae7a440c0fb901c835f0fb48b78c6682b302540a1806d00e2000c04f8227044602f403381c702b2032c00e9239027a278c086940b2be651340d783ed9f5e43320d7cad3164227a4b948bba82b3050c0388003013e0fb40d7815889af0a643329370835f046413981d52319056604f814300ce01c400183ed012a01b411180bd10a6046406f81c72be6032c428815900fe3cac1eb8c0d18a6135c0d743ed8446094404a81c7044e04f44f1810d2be609fc217944513d2) (q (ReplayFast.packedGroup 6 0x24e453f849b021a0cdcb1e968525720e5464249398006593c245864f000624e40de872d0ae644041bc8373277e28442088a872766281c9af89e11b8a015452782bf14614406245864f000624e40de872d0ae6281c4f08a4f039244042c787410b2a17c49d9821f26be28446e28a3102160afc8f99385259604f403788ab08c5440600195faa1f70d9473650e3858a08aa86fc72d0e6a305a867c99b08221212866c99b081a0ae285ec73d2ee53fd6250813c9fe7514ca2a4eff80560ca43ed87711dfe031a7e7c02b2d5205ac77fc00b01cd39c67fa83c50a8a39c477f4fc9807a15141b681f9288d01861b6854100c13e56b4497609ec3012c0394e7186ce0d947388ff31fea151485e80331bf23f3c1a88eff9dfe36147e48f611f2942f61e28ff4a16714bc8d593e30d5a0932858c34b07e1429e206958c9ff34d6ca4c96051ff142469af8054a10f14940f8507ba0f645ec871507ba2f6110486747e38fc64c027dfcfbf05ad34ce2ee8d32a0c34afcb5b97b28daf421436b9080a0932f940a6503f8e7a1a9a81ad61126e137466698dd0a0530c241818fc0a0270d8c91b500999be0764096812f00a93f06001822a8dbb1b7486090bb0dae42fa7dfc305032a06840a890f288c300b4230432d805e03b4925832c9f7b000cb434dd78382127c9588d0b83823b2c9e7954524b530369ef8bfe980b070424f813d027e01bc95888ca8d47502466593f08a6f000c85a42db87d20dea052d3050a6e0294606811b01ee000c07881511a1622a416486a305b6301411546a385820b2409580f90382000c13791870c221a8c39e822a8a6f303408d8d0b01ee03c445482c9060a000c347822b0a6e1dda6c5c70b11e1303607c8c0d183f054490382d6981b03dc07880a502a207046ee91810b2e22a49b29261278902960a88305093a303498280f101ee389c51f93ad014a54d42179373272a13f2606c1c1181a4c0a239c68d08e530369d684fb01ee05441828e2701e222a407c812f03824f147a38705240e3774a9696cb25ed2fce1169316906b151c3184749818a1d222dec02f0b7a53a478c8ba31ee116f601786d908aa007c41a87d70faa20bc8e886310a4217b42de4b438e422d0a0adc15b08612f6e03b802b018605acb53943a974716b4573429581a60a54b939790852b034c14a8dd700412dfe6bf9278874b0e741d24b4da92a46aa11ec23d2a352c562a591909453001c01b8207041607c250cc54b26663a8a149c70f0e0e169414947338e0e0a3c6df418d8906105c267818d25d1062e399818b05c228645a68c1e94331c047de8d8b255e1ccc0c582e10006267c7de8d8b2c3a21762068c0c8e031ccc0c582e10006267c7df928914322fcc5148ba310ba403410e864d0e02203458a8b7f2c752e8e60f873303160b845a6c0030822267a514cb4d0e66062c1708fbf251228a4328885d9f7a362c50c8bf30c361ccc0c582e11f7e4a2442e857321852d36399818b05c23efc9448a290ca22fcc30d969510b9062e0c58c1f000610444c949e18e5e0adc4f0418b83162fa4001840d1325062e5d185731f7a362c50c818b25121ccc5ed81b72032584c30d82b7169a56225d1cfbd1b16430c50c418b858e3f6c0c548f98c7622f40c5473391f2000c49642ad8e660bec156865127fe222a47cca43037628647de8d8b11f2430c2b996131fb64a2439782b7062a1f1c3c28843174658747e08a50974715cc957861b0cfa19343288ba30eed3f6e31d959491f328dc60f46cd91f21b327e0c05d04052d362488bf2946f000c208892c94334fcc5a68a3705be28625a6c2e105d62d327dfcfbd1b16290c39b8bdb05ca2d6431d8be69f7b3ef4aad8a429f7b0bbcb3f4fb9a73247f49fd4faf936610246254fa9938e0d7415b89489f2f06640d3813c9a5b11546964f278fb61dc43b391d701cd3a8e2d192cf00a937e6001837724911e363c68da0905b0af4b574763857e08aa3afc5f12b6919e67939087105a3a8c3af80b30cf24ccc8588033267642cc29d83c9005a37e43b14f6186521e063c787d48ebf19e44168ea3266642c4019875f20f61e040fb90092166312402583c9041601cc824834f2de11e0633c882d1d464ccc8588033267642cc29d83c9005a3d840398781009a1f4ca2d90909ec319e4016882d1d4642cc1e4933b0a76421c1a787638ec60ca23c0c74b0f0219e499990b100661d7c83d807300960134804909106aa5614be2942480e7000c039482d905a0f24859482da092009405c94370ece1f6c04690b10a9620b48594ed3a2da4d7a416d049004a50dc3b387db011a42c441680770a8a25dc8ee85e71da5221e44394368cf33d8479386791d4642cc2a289cc9ec319e47518f27216600fc01e909120124e34105926320913b4e1a783570b3e158c848406180c2001c4bb467980063e5c858875f20f63d8409690a70cf21aa408c80f9210e3b4c01990b31e4e0f240ea90491f5208648c6940b201207dc4b1841115fd3ea629e822b041636848d088251b561b3cac78d6b009635ca7cbcf2721663d848438ed30792152ca9190910a8a00b409690a723061d8e3b187d49ec31d7c13f4ed38bce42cc79383c9209216b42a2802d05fa0d3c1a88b1d21213b269dc95f894435ec49f7475f94423a8c3af8ec921620d5c1b590911c36429a764c75f1442) (ReplayFast.packedGroup 6 0xc3c5420780063d5409b82bb006609b413d8279058604c4103821d0cca170c0358d7311fa44c40c58507168e580c5e18a61191e2ca40ed979c8b8701cc702878a840f0b0c09882c703aa3d5409b82bb0066023c136827b04f2094437b822b040e49242d193992b65081e1058f55069e01ac2df8d7311fa062c5a393531cfa170c1bb96bd08b600ac19592b50fa2002c06191a1040e41122e1c34f06f6544c69b80bf064d117e1a792492c01116e7a08f451e3a3cf4b7f92ff0fc111163d28020867f3b0c4038e9682ab055419f44238a6a01744cd401f8ea2007a1fdc53f08450f8e10581ee811f023c13c8efd04f20fec1f1808f1cde09ec7388ff10a7e3e4c21bc0771215108e36d844f10950fee09b83e3011e09ec13c8e7104da09447f38fa71fe217ec33983692e1a49740168efc87c70b1c13c808f08463f342a583e3259e3dfc02285a10a9e0fec7f3835304f639c42a38efd2e161f443a3833508b23362211c3e304f609e4738808f04da3e9c2fd83fb1fce152c1288563163a1684737866b06d618b21f1c27b04f239c4047826d1f4e3f1c1fd8fe707c63f3458e8e6f0a8e36443e8879d08460a0445c8f9288472c7473791891efe00f44e68efc87c7170c1a7808f04f209b47d383fb1fce09ec738825107c63f7c21b845b0fbe108c7bf828108890f8e197827b0b8640641a7808f04f235941368fa707f63f9c2b98e710a8e5c34318805b05764c9c7bf83e3064a0ec41d983c31faa35e47f643e38a8e17ec0e8825105461f443eb8747171220bc6c491c9284620d41f1845908be19c435888190e061e0c101463187f60df22e1c2c70b8518b6b8695e08b870d3c13c808f04da0fec7f3854b04f639c4128866d257e16747bf854f0ac63f342a3970d0b865c2c77e45c3869e3e9c3ef8fdf008a39c42fd8fc70fa21f5c3a3882f094e0cd43188fd508b21b6ca1f8fec88830ec47aa9593097228c21fdc279011e09ec70d8efd026e39c42a38e6f1f9a00fc4e6408f84f609e473882510a863e6436c808f07f620dc1e7802d1d0220ec22484410b8220ac41487d9105e0ca4316834f0cd6209c2a585a128d215842b185c3026e454c732482784f609e47388543106e0f3c0168f990db211042e0882b0fb20ca4413813721f5209e13d82791ce2150c41b83cf005a3e6436c84410b8220ac3ec832904a20fec41d844906ca5cba2e1ce711fb23f8c2598c648883179c13d82791ce209447cc86d907f620dc41d8449005a0f3c2a185ed0882454c194834f081e4e444578e6d02f239a2220c5e704a209ec13c8e711f321b641fd8837005a0f3c2a187d10fae1f543a3882f23a21e3c31685c30cd61474457882704f609e473882511f321b641fd883710761104047854b0cda16742d18563069e3e3c7c38f8b1cba00fc19a8459287d22be128827b04f239c47cc86d907f620dc41d81371ce211247c6483b8a8618c497f884c906f09e413d8e7104a23e641368eef078a36ac77648278bda3e42291c0b9004a1d6c3b3805f000e209a1fdc27b04f239c47cc86d90a8609b429085fb1dde0f242e1882b0fb22134290827b04f239c42a18f990db209b42fd8eef0792170c41587d90bf23e7c2fb808f005a22bc22483291f463e84a1f846b1f3604dc41b408f84f609e47388f990db2150c13691c70a4614842fd85c31dde3e744158079233600b43b287d9011e0fec194483786ae397a291c279238e09ec7388f990db2150c12885230c6220ec41b87d923a2170c2d5884d1de9148e13c91c704f639c47cc826d04a2148c7ce8dab1f11148e13c827b1ce23e6436c91c70a8609442d58e23105620a48e887d9105e18b43358ef9026e37641a7852321f7454c87d4ef99c4620ac3ec87651ce211242a18ef92e16466c01683fb2961148e13682790a961684967854f0a4607340e88f749b571b642a185ad1b5620948d0879d2275454e1b39218a27717eca3e4f8f889e3e3a7ccc27b04f239c41368f990bf607442a18ef3227600cc01683cf22a601cc026804b1f763ddc1a8832922ba1f428a9c27b04f239c42a18ef3005a0f3c1a783290fa244ec15d826d1f3217ec0e891531f8a4c9c58e8f771f7645765c485ad1f09454e13d82791ce2150c779802d079e0d3c19491438faa47448f18f84a27709e47798f851cc609ec73880770a86242a425c63125fe212a389d23f0e2544de9c6935f06fd3f2e0418ac104ca3f2a89acbbd032e2fb25a9c5cb041d09a6135826905462d4a898d61d255d44a60018d02a23b233c379511980ee151448551018006570a87bc07d147e0eaa7d9c0c30bf653da798c26d23e929ae1b58868876b0f241da44db89b629aa029c71b00a50b5638a82d48e671c5c3994de9809e5b4a332c04b1bd1198e331866482ab0554ae24dc580fe597a58ec377163906fe0df8003248d365634b8aee85fb151417e4ce9802e3652642d2b91909308e18195cc8c2b468ca3242d58c2a0b52526c563149912ae35984d309552e16b428b65072a2dc42ca93b89703308c5c0489589ee22525b5c539073256a254ec3451b011b8633b86e09513186c9514a87872a16da53fcb6b170a0ffc6744a718382573a527d22f152528c61d690f7074d281e20383f514e127c64f88acd153a0bac5034a11abea55e4798816b1f6524e6001964f000657ec2cc85951512)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6434fccf711d916e6b5e83650b723d1420c8f1c8b730ec41b296ff0fb61d9c2dc862da226179691a905a8b7302e41d8836508aa288225cc36509723b0c20c8e96897305ac72c8e5b08aa03d222dd2bd2d7a454c3e887db0fae1e743b88767105e116c0b58f231ee21154338445b86ce4444841910f1e82487c22a85fb018634ac40d92350ca220d442d82d30da61ed2222c44502de05ac7b544459e8605b488542c58ee2039215ed08502d63c920b9c2cf20dd03be077816f02da3d02077d14922110386464847d2ca21c3cad4405380a6152c2b180e1058e1682070c25104f209ec136808f00020ec4029834f1c3603bc5a3844501c240641ee802f24b63b2c28091c1094605cc20c907c82e703143f940ef81c20894029827b01c2158c70d854b000209b413c824107ba4064b1a8a7d23822012070c0530a96158c163859c80a70f741628053069e09e413d808f0002152c07782bd058e3b2c16185a10ac24e7424083b10546038427a91c081c313341a79469044e094421880bf225e03840b590c723f503861c485b880a7014c162827b04da152c15e82c701c2058424082270ae60a8c1ee83d7099a116c80c858f238214041cc86c3072614e430c82c30c9a06e4909817313c232c222dc48115a60b0c15d97a081c3014c16282bd07ba1334151827904f6023c000835301c2058424082270bce470436790190586115422d816b1ee63c642d688ec88b7354c9b543539dee05ac19fc4552551014e162848104f209ec136808f0002152c07782bd058e089c2b9825105860aec765813500a629044958a5b13f2289c0dd865113c1014e7658227054640642c7893907ba0f5c8e085012d360e6436185390c321934029821d067e29f4acc899b037a35ea19fd353067e3d3c3aa92a7141622ea162c27904f600042a582bd058e0df4a3488d3058619ec1be85a10ac251a4151837d22fa5b449b3877707ba0f5c1f884b9099a36ec00e974b19b25e0215ec0010a96116c35082bd0c5a09e4077922d0d3e1a3c047827b04360b141a98805080a0f5cad291c10bca13cc8a5462dacda0df4b3e42c588b61a84000867b06fa575215ec45b058a074c871945f0d420af4000837d151e39cc58a960d21960074bc6445b81de152c000826d04f219b42ce95f1257e168c2b080030586304c1ee83d70e26048ca1f80dd08b507160e2817e8c3b26542088bfe88b7074c86544458cf207f6061832681df03bc03f83d681df06842a5800101de14bc29985b107e2175cb3e859d0d420df2077c3dd07ae12ec0d181a10a960004b6a85b12f1a357c29697610aee16841be82bb09363b42000c2c300020aec019808f04da09ec13c81370006047c098845b03fa20145a383530c2a01ac077918911fa11141159499089624bc0b5917281df04dc22d81fd04f209ec402808f06a62d1c26682c70006000413695731c1e501430e969b09ea12cc29a899b2b32142c0df961f102e1f34b6490cf2e8603ba30ec279011e04dc0fe835308b609ec40295731c1e501401981310c2a0b1c30e850117ca44c43368c648c3b09e4047813703fa0d4c22d827b100a00cc098837b0c2b000c924957313a516e6206892883fb116c098811f058e000c09b8001057600cc02d808f04da09ec13c8251054618740fe806b088a16e453c8a7b148e27f4498857f0c5916e600182a304f209ec136808f0576000409b82c7023e04c422d803304a218740fe806b088a08ac02d86150b724efc4a58af108022ba230ac00304564624a4c85cc888b0f5c8988a3b0a020e6c22245b9843a4efc2dc89a3186a100461245b9a83618c43e387850b72080a0fec00300b618543588c1115a631a45dd86310f8e1e140fe820303b627a410e8b208d63000c3588003081a252a358c6b1179e30dc35b87870f92202a35bc1fd0406076c4f4821d166d1ac62c182030f0e1f24318840d134518c60db94728c3b0ec40b08ecb11fa01ac026957308f23364b0b909b218d185653d8a4713fa24c452a85830e5e06ec318445b87ba0002202c4551fde11448aa420782de05ac7b640f58db2150c88b4001840e09b430a81370066023c13d827900020d4c161813101ea01f403f8e0e86a7112c0ef40f5968e201407a8021009a18acab98185140103d640280f503160d4c2598a5286a73fbc8b24001826e0754047826d04f6094400083530d6e3cf47a18f1d1e2600bc2a386b103a217ec2d6915727b60d8c20285e708b619ac30e854f0b391ade1a98001011e09b412886b70186455c86346b7a10a41141e48e170d6e5d6c0b090810d9e141a1a9c001011e09b412883530db21dbc1e2975a8edf1b643a886b11e1d1d4636c83c90e0720ec29091d286a7000409b8033011e09b4381904720ce3c5c0b58807069e0d4c039804d20bd1c0e000808f04da1c0c792802f29991c0e0b580770a8e0f1c23040ed82d600ac06185fb059e48c4076400184da04dc047827b04a219e40e880c300021c0c8388f73059e00ac0b580ed0ed246843ce970524d91c0e06187031e3200bc426816b0edd1c0e06187031ece00bc075876d0fae404a381c0c3005605aca148a1f01d900067a2911320b600ac42680770fa21f6c3a2877100011ac62a3802f1f6501e684c8f2500f205ac1dd84608ce3151c06185fb290918c644f82028c5b222cb0a82028b87) (q (ReplayFast.packedGroup 6 0xfc7c996e1007e000477e8fc702e23fb49998e6f1ace058496d80230026152c0298f7f011e00f47e68e1b1fce0f1c1b58886811f01dc7e38d6706ae0f1c4bb85170a8e380473882cf00e23e9a029c00125b6003c2a585651fc24d7c487821b0432084c28a9586807f014c01f86a100024b6c007854b121e023c00d93b71afa05be112950680a700fc350800125b6004c007854b00a6243c0b785a31b7a4e6ca7582250596042c8598367116d05be000854b088a5b8401f92db001e1a84487816f0006014c30d848102c2004c00893330ae60a8c1a7826d289e1674af8827b04320c6442282bf09360af4950832b1c1a4b4c0c4835312c62654640896e865702e47a18f5d04ca151caf242bda43a14041eb83932f1909ee2a586a10b3a158433695f100024b6c007890f0006004c16590b503423f4c93c940284db152c350800125b6004411285f10be64064165921d0a020f5c1c9978d040b0e64939416fa55a408a029c0012666081201fc00125b6008cb709333007e014c116826d0c3605bc162820482df09740b588e302dd09b60478001088a5b8499996d10a961a641368279a61a1c74b5b847484db000434c96e126665b4411bc5f10be65462102d30b1d81014e02982bd00025b8499996d125b6004c2a5844500e2023e889816b1ee501c6399860d0c861bac37483d111a6480a029c03f00024b6c009800f0a964ccc226805302d6099415e8e5911c636442a3949f0fa24ad4af291a100163d748f591f50c2e0a341668f171726082421985a725825392029c00125b6004c0079333057a3b047a18547293e408c01e89cc807f3d940b591048003000401f8251011e014c038802706ce05be22a8547290d059e1a7859f0b46158c3509434803f014c01f8001011e01c413d82512d7a007c0b3816b01861154988832d06da5c220b3c5fb004e030c7b7845506da0fec988832b02de059c3e886d516ea116a00fc001007e01c4029808f04a21b642fd8367003d05be1b6801e807f0004047807104f6081401f91631ee605ac76f403f811e000413d82051ee605bc03880531c3644ac01f907101722f6a102c001011e01c4013820502d60d9c7479236840b09b413d808f00a6030c038816f04a2009c000854506ce48dc2de87d10fb6386c8d0879d0eb63c647a682cf0b5a479410282310416076c140927f1e1905be000808f00e2009c02980c304f609e4128816f22b65c341b592b501d614643b4879d046e0b3c838416f80e20d9c2a2808f00a6030c12894d104f209ec047805300e200042a280270186094495a906902de0f0e3e8923682df4684a149172800305bc13d9113078a05bc13d8f4504f605bc0388001222202343ed87670c59000613d816f2226151403880011e8a0f3c90c87db0ece1792000c27b02de01c400090ef06d6386c88342c586d64d4a0b7c07100a6023c1b3841881eb122cb0f4071800201c413d8ec3011e094402980c3218e0f1407a407181ea0f14000827b011e014c07a816f1d2601c401794511cb501c6038816f84a217ec36c845528e220d207ac0011d2209ec0008eeb011e11540298ec104a203b472c401f805e115400f40798a3a1612038c16b1cb5014e000808f04da09ec128805300f23a5c038867880f30d9c136827b0cf2023c22a802700a6094403c854306561f548e887d7105e0f1407a407984da09ec33c808f08aa009c029854306561f6c3b38f1d246a4112029c0530ae609b413d86790002023c12882a3210a3a846e58027058a429470d92df211e151c22a832b007e1f443a3816f066a116403c416f88aa147c2ad85592b82007c39286d11c1501e61368251011e09ec33c8053210a000475082c5214a386c96f816f21560af422a80270a8e0cac3ed8771210a46ec988909f017e10b403c416f88aa151c0b7913c858b09b413d86790a8e023c000826d1d42094415e8e4680e3115436c8e4b00e21c0a029c26d04f619e40298001011e094416286f50786150cb6b841f21520f2c841441f88aa00bc2a1832b0fae20bc20f86d70849107e22a802f0a860cac3eb882f0d610f2e1e58670878742bc8428ea1215614fc01383710db605bc20f909f0786114c62a43b3812a2232162c2c504da09ec33c808f08aa014c00083b32dae312c1e38f2487675b5c1e28c4a858b09b413d8679011e1154b5e802f00a609441a78d2d0fa21f6c3eb87ed0ee220bc1d982c4884b17b434f43b3818a5764212850523750b16047826d04f619e41a78d2d0fa21d1c000837f0706115402982c5215e3a8484f85b90d6e4264b2e83b3200e07e457046b7885a0074b3542c5811e09b413d8679069e00041bf8455005e014c16290831d2e0f142f684b91916403c7ff42c59a5a1f548e887d7105e11541e282c48ce31154b7f87d7105e1f548e880f48b7311642359427211d114e22a834f227202fc36d83fb08a6128c2fb843088b71e7440d4053811e014c22d83b1237e1f6c3b8845504a203a2162c25101e9014e047826d04f619e4061802f04a2116c1d880532d7a000477496ff058a1f6a25cc36d0971116e151825104f209ec136808f0002014c22d44b983f25be222dc02f2d7a0ec422d83652dfe1f443ed87d70faa1e743b8882f23a212e42dc816b0ce219e47b980c30bda1704174970515cd19c61b2802f08aa19c415e86b18bda) (ReplayFast.packedGroup 6 0xa0c16781f7153d024e66f83071b36364c6a28d97050605ac0fb89f28117022c686870d0e2a1bbc66f8305060e0c246908d191a7234f468a86d9059e2af2045c0852d7a1c3438a86ef19be0c1418383030116024c71d8dfb01361a946f281f7151a14d407c8cc88137007c09b8c22812700cc1e780931b5a515c71f8df724661b64412975b23423584a1492c51b8d024e1e7802d06120c0c6ff8d9b1b6a1b64001822b0bce170441587d906520d3c1aa92491b3d022e01680852d7a1c3438a86ef19be0734908808b079e024c6808ce31a125ccc2ab85ad2eb647148f08cdb272e33cc2fb85f9284233e2049c3cf005a0c14181808f1b5a515c71f8df70db2063c8e281610845023e1e7802d19be076438f81ad060612e42f390b481175af438687150dde337c18283031c76390c6828dfb1b620db40fc80770a6a058466480c7258a37340f28cd3101101860fc8060810b024c045808519be076438a83050336068c1848303000608ac2f3805520124ccc1bc817f011e447c34b90cd1bf63544b518d9a811f000c66f81d901160c0c184822b00aa024c1bc86e7163a066c0d1900902fe4ccc2a58715060a0c1c38d94690b42093c13f93a12a824e7418383032e2a38b427a8f55175a023a049c08b19be07640d4871b06120c0c001822b00aa2c74999847d0126166466f81d900aa00cc0cd81df03521c5418281ad060e0c0c09e806b247203e4a7392af07da142c69883dd175a374a049c1df0352066c09e92391ba23362047c3050606374c4048700811706a40cd83070606022a042c1a903360c1c1818d211a1a3464042808badc2000499982cb0d4204ea042cd15059e337c18283070e360c0c68e828304a62a7c59d8b9f03ea0adc0e98cd7174e37e48148caf1a4a0d445d040718b5a0bf202fc6e90dd61692029c5652f5d010e235944c807f1eec3b5400780a600fc00092db0046004c00896e10a964ccc0038d051cb23a44760807700863b8c02f8eeb2df6151c22a80ed08c23a841d88ecf0e665b7c7ca87771b1a059c9898ed480bf001c000933325b6004c011803f00a639647488ec100863b8c6828699046e023a021c077079a114404d84610eba145c2a391a104123bac16682cf2a163a82003c0071c36000496d800f0026010ca4f902b0e6650443508053007e008c008854b266601c4001805f0616089410c8319062e059c2ce866d2be2383462c8bd70a9e2d0c1668b93086654e41ef977b2ec60ec4042808b1ee644ac838914f0666073c03b8748811746fc13282f30fb502168898f430a8e416422a807708c1017e00386a10002000c021941125b6003c009949f0a961ccc01f96e100be0214af8822b216a5264a02892e810b17c42f9858f2456316202fc00700021a8409a804305960a34a0892db001e004ca4f80710a961ccc70d8053007e008cb7093330b4636f4a75939b28d217cc3bb8b4321661104a02805f0a8e11548df87db0ee2039c074800b04ca11847a1405faae246c48894043800e1a8400092db001e152c48780430b4653ac0b74043800e1a84021866d0b5e152c00386a10086167400092db001e243cb5b95070ac257c4336800300a600fc009805f067253f4218975708aa110c8a7405f8a961a842ce80012666513c96d800f121e5adca838319108a57c4001803f00260044b70805f067a4a8415e8c0f2ead017e0e28d112f6d010e1a780071c36152c00092db001e1a84487902b00a600fc01196e1044a541c29991a30c8e010c80c938926a601dc0a68185243a0ec4a1580c70eba151cb5380c30cf1010e7a58f251ee60d5c403400780025b8499996d1000e1a640338699046d001e00396e100860b148824043adc25c34000800700a600fc96d80230a96017c2a3804304ca158434794632279017e33c907122b60dac04240078116017c00096e126665b44029803f25b6008c049807122b602e4003409380024b6c00987330087014c22a85470116017c00096e126665b4401f92db00460044021903720ce44140e6803d00ee09942308d2907624594b7a80c51f2a36348a2404388aa151c30d836b1c8e29ac77f826521fa0ec4021827922f1022e02f80012dc24cccb688053007e4b6c0118f6511c6112c7a18f17010a3c940388f730a8e0994723407180024b6c00987330a9601c4a85864300064a64b6692790d5a068485a40858186096407388670ed2145c28c8ec480bf014c01f800125b6003c2a59333298e017c7b288e31e4a201c7b98699121d017e00092db001e4d7cb7093332da2014c01f80230022152c13683b1010a001c8b296f52dbe21f42bb890e800f0dac225809300be001c00487f10115024e3ac87570eda1d84b3380e6810b0004999854b2dc24b6c0078023007e014c13683cd07760ec47f094c70aca5b44008808502e2024c225827b10ce039c28b851b0a8e1da43a291a11452000496d800f0a96243c34c907084f7030c06290ab2132427c13ccf951b1909b60b8809308963c9c3e74093a98e42944038093121d05c6a1a900f02cd024e34c915a80a70004b708efd007e4b6c0118013266605c47388f9300ee3f1c029851704da49b43c98765078e024a136c2cd059e542c7d3417180024cccb7085471f26014e77e84371cdd00fe00096e1266600fc7378efd0172014a047c54b00021a6413c4053adc2))) (q (ReplayFast.packedGroup 6 0x89c47986e70066212c35f850d00e6011cb218fdb0a920fec23a88070ac6543466c91c30d5a36a412883b707e62ab40c5843e9097089c80c86e71095214e47580f901f603cc13e8be50e72089c35683d10d7e23cc02a81252386057c38d484b84fe2f94957963b25e10c7618e884b13ee0b94558484b85d627d2302ca072d7111be23786048a3b197428e48458a9210942cf483b801e005c00c871a8d171a2c31d923928262d52345c0030d1618cc31c873710765a1c46983d10dd248940c2483b8d161cdc319863911b60f443749239030920de08d88f4906b18dc31f88e481270fb4049446388c658e2315c0f70351085610a862a85234c9c148482f821606a2227c44f291120a67f78405011e3f8a413cfaf1047100c62f481b8afe50b2405d72d286231aa1dbc3b71a35202689f8f472361201e2a484530a711fce0e493f68fe310942d047ed806201ca1b4c36924cd1f8601687df8a8a525a2afd4eb28d25a342a493af0abe11d23ebc21926111f26037806b11ba37aa3ddc5490d2e16723dac7190bc91e4e4af91d88e4322dc390478d98062d745a782e3171d1c863908c628f0f06ec4f0477f970243023bbd4991f811dbe38896df234d1db699c969e8ed7003c00b8d6c8ed30b1c60247619d96053c685475781ee04640d4406d8382069c02380a900d913068bb83690981018603087568caf337432b903e8ebb04340e081a917564822030c0030eba08ac6ad80608ebb0184001895d11860ffc596475586e6007c1bc805480c31d74030800312ba1d542048b288eab1d5400191f70f96204c545895d03761d743ab8b3707fe2cb42eb8b851662193c24580f513c213342b985f5111a2e5c59c84d316651d563ae80610eaa2cda3aecb35000610444ae47598e1a23fa042c1bb01091d5e5908003081a25723aac2b715151d465c5835b19811d2649883ff14d91d160df919c8c631cbca3b86308e671ce40494721982226ccabe8c68878f04dcb10970903ee0f1c1e28f0a8c2b4e4c94c83eb29fa16f2006c00d0c291c7e0068e0e8e3b0034bcd471b801a362a38ac00d1f290a5600682948e1b00346e744c5801a1312385c00d195911d600684748e07003464e4143801a050a380c00d0efd1b6e0068b428daf00345a546d5801a43ca369c00d1e751b46006952c8d6f00348bf46b1801a490a0bec00d02f91a960068bb68d3f00349014695801a328a338c00d15dd190e0068d948c5b00345324065801a0192315c00d27d1183e0068aa88c0b0034bda45f9801a4a822f2c00d2f21170600697c08b7b0034bb140d3801a034a2dcc00d23bd1696006918e8b0b0034a9d4577801a555a2b6c00d281d032e00680ca8ab7003471344af801a12ba2acc00d22e914fe00691928a7700347124521801a23da01cc00d0071147e0068908830300340c0451d801a220228dc00d10f51456006891c897b003425e450d801a343a285c00d1a0d14260068cfe8a0b003467844b9801a32da232c00d18b1116e006860e88a7003457c4445801a274a220c00d11a110de0068822886700344294425801a2112211c00d0eed107e006872081ab003406a4419801a18aa1fdc00d0c090fe6006857687db003428643e5801a14221e8c00d07a106c600681b0879b084caff43cb801a1ce435f884486a74b6c007909086670ccc1fc8db6866710346db432d9976330c61a93a514f10caea34968c86132a0c26a84e509d632fa183c0031fe50c16000831a811f11440474303801a547430742f3834e55d2162c011233d0af601887e6851b03e4a82427bac762eb213cc5dd2e6907ae2b681ea84db4b949fd423784b2096c73841e5801a03c407b817b1811077e00681250e150736001899e835b18dc31f8538835300340e08464834727742088cc083375c945a4418f87d20f5a0b8c449089639c20b7c53b016502de01780b682db070447e416784ca1d4209dc3cd02da3bfa076c60b0b5d00ee000803b03ad039e00686950c890316000827e8167000499d409b8a6621fca34401f8bae4efc6b740059f8e00147e2801f1de50016001809b1cc60014059834f109102ce7e3809b1cc600149b2820b1f0a3bcc022c5450f19001604d8e631f8e15147bb97bd01662c747798fbb005a3e1402285ad018a0ca417e87d10fb61d1cb5387671b12100400240c58136398c0598b1d06a23eea059cfc51de63f1c00fd143003d026e1b38fc70a8a3bcc1e792190fb61d9c91a8f8481270034a8c408f889e39c2045c5d7149a5d0a042c58313c101861128b16807b19d473840298a4208ca00fc541118900360428cdf039a022c049801f1bee38ec6808545005200f4a358d352e4236b46e3807728a21e3c0b0816b001a358405f803504fa03f200fc0930116021418383030a9a51ac030801f244a361a030c09b19be039c07680c519d6023c0598060818b337c1f28ce319de031467340ed99be34141f28de481cf20241e78dfb01da36c2049c08b010a066c0d1923928d610840bf80e710125c8404d8093079e37ec076cdcd018b0b3c06240e781ce36b469a8df71c7635846e3802d2bed039e0cd81a302fe150404d802d0126039c5d18dfa81cf337c182830301ce35246e68db902d607dc0c786cf0a69039e16780c51bca57dc6a640c599be0c1418381f72f59026e66f8305060e348468c8d151a3a) (q (ReplayFast.packedGroup 6 0xfac19b838a953f13d435f954095232bfc2088a8b8006254a541c1c92b6d29fe10e811484f709ec6104a6d930210445e24a6b833e143a049c70f01262f92533c74f08960d9252dc069182e0bac52d4989881626224e9c40d1829245648a8bb316c60aa46214915adda379a462c3132682274a43fd5390d49209e2c7952a8f175e943a7465981361a3400191c308461964bc6878a8cb3000c2c98dbd0caf00cc9f0409b8b2602cc04d45d38a6259ba146c6ef0a0d026e1468003032a1b9c2c6873d26662c74424887f01364dfc6ee85d3049e09fc46283d714990a3600191c30dce164c39e8031025604b4092811900e6492420c84f314ce0a34bba819d207e195c48a80f9250609cc98d815f1a8e1964aa58b7d104d24562c99222851b00c40398125083204b409585930b1a1cf43438a6b0a6616941fd95a9122a0a345194a6b8b1a1cf4534c5f1100d299e00186e7238604ac0188073024a10641eb812d266648e413980f910fe5dd41cc93a6840f28fc0108207234d299638694e68987182c2614a6387123062530c5c3044e15cc2cc8fa92b12271a52fd35f2bc617d23f3d3f5040f01fc0d840bb8a1e02ec1038d730fce39c224cc507181e5afcb734349869212641a64a558b2a1664035890e94a3591cb244873893e21ca526cb3d2e861e2a523c5d90bae530a142c28510211ca6394969920e9290e297852903e24bba51dc147259115a69c6856907e128de06295069453089cb314a27800635da510d6111ff5282e11282ca940f0e54bbd42d585aa108a195c32b20751a4e34986eb1ae121260018848940301b43ab497f92fe5f4c6ad800313e628042d19249273128060e4814124160424b7749f3806600d409f497f92fe27cca824991800600cc22f497fafa6356c001897f13221d3c2d19103060e07dc0fd901d10923aea4c8c1c906361c1c6ad8a0092ff072418d870708fa356cbe98a0705a233643a7800312fe1f7e3ef89b892ff000c5058411128a26ec49582af05d225fca0c8990941731ec56c8a5905d20abc89a4a079ab60b4450381c906361c1cbe982d10006340c001847d14160bc450fc92b08222962505cadd056a446c3a74a07871e01a24f9c1c906361c1c6ad82d101f222dc32289f3220e280666c847d821a221c23e49f383920c6c38380f713e603e49038d5b2fa6168c0e4831b0e0e03dc4f980f905a2191445b800322e219e45278a012416336499682530e9d280607b800300e64924025917d19b240e43a781f722b122765498abf1546227455949fb84e64b72238c56308e127de02f93a093eb0614735850e93e747cc7b091669247248c4bc896529c6344a433d40503511f7e2088c788f031914a718e708ecb1c1c3878717278a11920b9c17322210986130825f1ce1106e0b5841a8e9f1f7c756874f00661e0486c90db1e5e075c82690b90a7a17b41e4807723ba209441591a10eca50a4b548fb08f03473c3c085e710cd1fb68f687ec90cf3cbc01690db0fbe3ab482685ad163a558c17e4781a1b615148e787df1d5a1d3ca9190c506a23cbc85c904d2e1600b43c047dfa1b63cbc012805b10ce1f7c29187da90cf0d3c756835713e6219c86249f38e9e0d5c1b690c52f264362238c37308e127861c996848fe3142c3f849d38e5e1ca4666499f9d7a44240fd90ba81b30364a80498b8822327a4bec371017226ba4bbc4032f75258e01580271c9d2476b7b897d12392576b3e83ea9273000496d424384860312358c53f02a61ac2496c49d250524764a989ab0556262a485c033024a1c34065490987ae3d5428747578eae05b247ac0030a9600cc03991910b4654940238d5b21690d96778802d06ca39841b388f486cb0d947da802d163a3eb41a888f486cb0d9401688f491ef126c71a48f59f6e3eac7788f830a8a48dc1e7878090a3124442848e38d5a141a463c563118d231634385a5100d22fe2fd825d2b8122ee0b8963e9173284428746838dd21bac1e8450f9172231445f89fb0a1e298c3278227125a1a0c52188bb07fe297c2eb8389037a27842b9888d0b1522fe28788e314c522ee45c88f511762312287c50f117d23d61128a428a1f1a0c28748c5917223d452f8227125a29a446188c491eb089c1ff892c91c7120c53048d1a6b6007a464c2870a1523162068a50917f2944001840d1259143e5218003125a043428789fb07fe297cb498a69034a298208bc1c9021a0b24b499583022d1a0e001892d044a1044533450f93f6143c15182b714d222fc45c450f800624b40dd810d07fe297cb498b650e6a29a432683150f8e210c208850f14ce1a0c2b993b891770adc4fd48b9946e299a457c389152121d60ca887504fd06560ca90c8913f0004146488baa6e12442418c948f5b072408587ac910f000c086920924be04f402691c311fd22062dc880490f71974a5a4867a01e015242dc149032512266268489092a3252429c3d10d8616f2425c8b717762db45f5822f0cf11cce6158fa68d5b4c64280443fa14e29fa195c379044e1a5ca8786e7065615842b183cb2e2a4e721f9c7330c890ede31c863311b649c21d2c853027e212c47583b727261c3c7ed854908ea157c037806b00420ce41d285b6876f214c09f884b11d61ce411383fb07a2201c35f88f32386158c3738033076e1d7c6dd43b790a604fc475873907a2) (ReplayFast.packedGroup 6 0x19144f481130cf222dc71486270c52071a089c237000a09740d790251d8607e452740f981f2420c132867881f30964b8740f7844a03c60018b3c81af00dcb1a40658e76480201cca8d0e9d00de07b80f903ae149491c800301ae05a496e80f1006e596c37a8be502f600e409783e5173228fc6f4841d044a271201cd23901f200dc37a817b01ee075c294800306224a7c5f280952cb6149406b816925ba03c40e097592ebe4dc40a08a8d24be20ec38d874f03e6222c8658f2b0e1a015201bc0f701f2075c29485270a4a4b7406b80f103820194096811d025e00e4089817b158e05f40a086d106362bcc382803709ee43dca7994ab19c23d54ade8bb8806f0194089811d02fa13f401b93f511b900de08984fd076203dc07c81d70a524a7c0e08065025e050418d8707044a1494563817b0da2000c0f2811d02fa00e4096852725ba48e4b5e80d702d2058401b801700a20ebc9ce834f029e060c7268e49127a396c12b8e4a83073a34063415180ee2b3a0a7d6bd029e511cb5e8e4902a201dc06341519cae413a0a7c14f1c5239240fc81fb018e01dc7fb414fa88e07e40fd9016822700e4032812f025a03dc07c81d70a4e48e406b816925ba07040c1814f02a6044c18d870726e21f5c98f8f5107b6326c5bc903d22c2457c7e48ee4822703dc07c81d70a5207040c180d914e200e4032812f023a04b491c80d702d24b74078816102a2044c83d878c82a32a3457991cd00ae0dfc250403980ca04bc09680f701f2075c294923901ae05a496e80f11ab64c5c496849f00721de40a08ed7187207ec0a8889d09e210f40d7415180ca356c0a080f101ee03e40eb8529125a48e406b8169262e00e43bc92dd187204b476b849f06e244fa0a0c12f025a03dc07c81d70a4a0704001817b158e1b4467d403980ca127c07880f701f2075c294892d1ab604bc096852524724b7406b81c102c2044c3c6913f20f608d40bd81e500720d22089caf51e5242fc70b904a80cb03dc07c923925ba03c400180651ab6044c45494be822703e496e923900ca1aa408d812b0546035c0b493171ab603dc0eb852907ca05f40a980d91c3a5bac3c6954d0706218a032c0f701f2075c294923901ae05a496e80f10382019409581190226054494781410a0a06a470e806b00961e344c88af3091a2b6a0a0c12b02d222a426b8a8d028105460898065025603dc07c81d70a52035c07881c125262a340a0811901ee10cc0d480d9009a11e20a0c12b2472068438d807d1e564fd45bc877e8227019408c812b000603dc112897f00d61f243158a0127ea2712032c0f925ba044c032838312fd019607c811323e6070411280f703ae149496e923901ae03c408d814111f62374315807d02a21c4c032415189820e041eb88b7070e2ee20a0c0f925ba03c407b8003028228fc02883811aed050600b811b01ee03e40eb85290a4e48e496e83e502fa054c06c8e1d263e3d441ed8b792d5a1294644411381ae05a407880f701f2044c454814102360b2c50d8836828303dc07c81d70a4a48e406b816925ba07040a09209021205441c1834a822703dc07c81d70a4a0704001822b0226171402a4113800608ac07c923901ae05a496e82cb126605449c681130f7a17d20a8c4c1070222dc4048aee81af03e400180d702a24b74115895f278905460a880f9057e307a0a8c76501af054407880f701f2070445493c505ae165c36280d68ecb054407880f701f207040eb8fbf0a4a307c3b286d122cd2bce995916695df33648834aed9376104463d4ae798ee133c6354ae596c60b8c5a84adb8c8a22dc40490c0959f5af44704acb84b636aa55fc533265e16921cbc39707ad2af69eb91e70e9d139e29484e694770b9451d4ab18bae4a52036c06d26491da607c8768880b037c2024aad84c2352a554c01119d10cae1bc832a8cb3166432c4aa38a964afa523c227148d2a1610c938c926f2a142088936953f11449464295852a035a529c3b114a52a4639d906c9517112467a4a878a822b9a35bc1530d6d28161dc967893870f146ae49b58772353a23ac54908e925de1a78fb882eb06d40ba44d78216135a4a9c17122e508e611c8298928f124c0d8486b87262d7a1a3c86b093a0d1a21dc9471fd610ec7ee494788a25d1a273c5330c1a4c3a226cacf12ee251a201c003089a170c2668b3d0bae100c35f8739171a0e7c8ec84532d2214e41e5888c8807100c206840918aa138c625440392a6139c20189ba92a7272427189be8e53363c268d35b00a911362688227089a100c2058c9689a31134201840d1386133c4df444d889a313c2678c4a889b102420384d1136a089c63943f587ea1ca48b58b03140a2a1c4a98acb1522113454f8afc92a7088c4a98411044a2bfa543cae508122a2a394ca91044e254c2048a8715c90fd61fa8b030006254cadd840915fe2b941128acb15461ca21fac3f5043a2bfc10d95ba87eb000c19c8aa904561ce47738ae507ea48ec5764aa9844a2bfc773840715c91ca657984e30e512a8e5438b0306160bb4177971900d252845024a878e72089c4a9840d07fe2b6c576961d0bae48ec9578425150e201a394d2a5044e254c1ff8aed081a2b6c5c2838a889b052439a822712a606f41778729254a42542268af2953f089c4a98a9f16060bbc952840d07fe2b6c57685d70726)))) (q (q (ReplayFast.packedGroup 6 0x1bba0e5c54900361c0c18841b1848e291c3694151a71a007a0a7c00313ad04ee9c5891881d700dc6eb40c7806e1fb205dc4d72815023e10c8223006607240a7808f0096212433293631892421ca0582d10a5a042c0f5930f04e61eb417c849901371f9c1eb408f9ab6053c0e48029013604b409b8e7105a20c6c38391670176023c2a28d85018e05ac1e7884d1c2e11843ed905100161dc412f80ea818f00a479b8f0d1e3216b4063837929d22a1c7b840c791ea3dc40fb8306811f39c40148d85011e04ec0638ef723823db209dc44320d6470483140c7879e39c40b5854500ee51446ba80c70cf20b341a791151a8223d4afe40bb9ce200a47a2905b01764aa404791c1221902ee2d683cf005621349ed87db0ece1044a1b409b8392088c0198029013602cc49c8001025605bc15f85291ce202ec0a8845f204a3d145a3905b0276155c01583cf109a16b470b925329b647143e882cd0bd217ac1df82492a2a17fc33c4151825639c40198939005206c42028805001a0d3c4a988bb02d605420d8c029006624e405d8e7103623d9c0e59068836339c40148d8506d21f6c3b8876701b23c642d694e9150d03661e78fce817739c48ac8f7120de44440b881ca8137072418d870722ce026c382803303ae14a4a81867925b65af44bf834f029e086411180bb01b239c40ca8f97027a07140618437020e5d2c95a40d980d6242c16d887e8177026c4bf806b03920c6c38282d1029e00cc4778387027a036406680d109960c2428083dd0176443206cc1c9006623bc09e809b029e03f204dc1c9063625fc0358709044602f404d811914ca03620adc5570aaa40b206cc03307ae081c4e2409b806625fc03581c906361c1471980bd0e0e459c6ad80291ce209fc43a8d410cda026c8ac8f7120de444421c81ca8137356c0e480bd06361c1c8b3870510ea19b47cb803312fe01ac0ca84371c6609fc6a08251069e0b440a780290a7a39c4a22809b07ea2adc82e409babca43540fb90328053026c019813700522124821815b22c643a40fb800301b1056e01980291092026c49c93330a9604b40398d83026610646de88f504fe17cca2087f081ab06c406a815a81b33fccb318ad0813700cc8ad802900e601348958209127223d42a5897f21d2026c1ac80d8841300a40198073009a44ac424904322b6458c1af83e502de04ac20d8e7080530954019802922c608240eb85250a52444c119812b00d604948748abd0d520dc40fb80692086094c6f482950cf108ce0968254841300a48b18255000243a4104904303ee04b41b8420984aa444c13986790052458c7b9804b025a2994838915b22820e3471e402984aa3dcc019834f12724ccc874825104e6444c8388679059e00a41408283264e410a014c07704665c2c3e891a10f3a00a410442338a2e1464104879f0465106e83891131ee601dc20d43e5a2c62af435490e903ee0fd212ace71069e09541bc915b1ee653a4838911300ee1f3c45a96a884ab0f948748e7100d600cc1a796bd087a19e412a80c32bca4ad48a7970d026643a4738867904aa09fc8388613222623f47b982cf142510f6b5e83e521d239c41a7843d093610bc8a795e504be444a21ed6bd21d239c4b8691131ee6097cbd343e59ce200bc003813722c6456cb8683690fb61dc43b391131ee653a47e74371957a0d2635483f486231a5c9d087ba85f3126c21742638fd224c212ec4e70cdd096e067803701f900ee000803b001e529212cc6b5236d066e0cd96d484af224c08b82c9110d08be5ce87af01e9079639b863b1a4d071e5f28b64838b2ab413141af9bb651249ab4183806e2d520bec2bb11bd05ee34591d9050e1e4a0acd24502b105ce034958100d2566c623416997c62b920acce55079e3b8a06cd4eb259e4382032c48b27a24b0c07a403f806e07040b080030616356c11280d9069e040c16182bf029e504c2a685531e92035c011848117a6527400d80ed030a4c0c0e286cf0e76019427d84cd0d6e056401f96e725562f1c41f8169000a110c75c416982d210445fa416984b208bc1678bc5154a15fc7c8403fa38e3ce4061825901ca00fc17c415982b205ec0b9816882f715142a090ae82e705cc434909e82e721a46d191c482b31ccc7a9854110d2056478f89b5212505a67778be11f39053e08182c3057e0a8c06c803703824ac41128d5b0006053c0c2940509ee13ec9818d0b0da604dc24d870b02d20dfc8c481731dee399c2cd80b907ea559c49e4173930621bc2088cbb196a330c6068bcc82d35adc2a583732e22229a0a7c103006e070495882250006053c0c29405243a1cec377876f1389053e06c8141806e1d82089c7190da5040e06c80f7806e070454b8b5481b3070406c831b0e12000c01b8b55044a195c51340d981b204dc11282bf0586356c081873b186200dc0e09303280a1b4ca0980f68207036409b8225057e0b0c01b8d5b030a191401b81c12606501436980f78006340c01b81c10006302c66c8033144e4924006847681b30afc01b81c126060c6410c818501ee13ec35880d71ab612841618645280a1b4c0e2822527ca058400181132c3221bc56180d908d617dc72881031f4a115433c41038c8a040c738916320de05cca62410380d222dc31180831d161e4408141138c8a044c07cc0f91ce2001412d8fa48227) (q (ReplayFast.packedGroup 6 0xd5c031854d0b5e41dc0fa8361200642a4029869711350266017877101ca02fc074844305121efc04c833505ee095c36782cd0c1a153413a82a90c8d0b3687c8275059a542a138c27128f10bde19a80990c1a00bc3b880e5017e153413a82570c8e46140eb86e90a360edc00795e31bb90b3616682f6866b00bc3b880e5001603a4221844b0ece037c19a8f59070e448219ac09904ea2c4204cc02f0ee2039400580e90ece026406f8805080a5b942258455224e4e047b34099805e1dc4072800b01d2110c22a876701323d7c1c3914e81330264017877101ca002c07482890ece10bc2358455066a3dcc9c083bb08aa4504b72924c866b55dc25183871cb647ec7b696e51eae4aec3f18390813300bc3b880e50012002c074845505121d9c0198029071a10bcabb846b070e3db404c84b706f2000c0998444813310bc22c85451e9a3db47b883550aaa0cd4b728747257602621c6c45500523d7c1c3c3cf27010aa6305892c851b0a3474c8e9e851b0d5c1b6908c851311440744269806e541212bc54d04ea32aa100c0b305824a5a067d333127202f2010c0cf00063d54b5f825700420074b6f82012d6e0eac9df826904560c6401f869f051909a60678f552d7e095c010801d04025adc1d593bf00061b9c1bc87c90a0e0b4411542018006033c7aa96bf04ae00843738379003a5b7c100887d07f21f2428388f926650806b5f822b1f7a1f24100425780060ddcb3497370b46470c6c696ea8043033c0018f552d7e0084b9b85a323860eac9df822b1f7a00fc100c2d10a0d00861bc80cf2d7e3d542a59333006602cc035889f14ca00847cb82692daa53e410094ff06f24ccc06796bf0a9602cc44f825704d319b447c850684af4c9c0678f550066000c035802106f2152c059933314ca3e5c44f96bf2daa53e410096b72be2218445285068403447cbec8cd4819f000c4e28b3d06ee0de49df936500de50240678003167a502412b8a6d138a0ddc9df826903b60de402d857304021e0c3d4828905520dc446a810d04524d1a1b8cc9308222702154c003167a01bc49c4269965610444ad425780062cf44e28377277e0de412b8763277e4d946ee8d8111161d3a12bc003167a0de412b940884bf00cc49c42578006271459e8377277e4de403780cf938a4efc151822b04ae29b408592cb0f5a5b0c06795b484af0abc6ad936c836306c428a417f95e2095c50181c1006e097c5648269160205fc1fa846926062ae20bfc2691602097c564817f15f6095c5018af1060e0da43b482a3153218a4a7642698006095c501826907ea1a2cb2d940884d3095c501800304be4e5455c803715e205fc57d84cf12a206f433588590922390440684a915ee200c15195d12d8a4da45aa950527920e141ba891a84bf095c01f8a0282ff095c50180370382054c0bf425795e2000c4a88899036a095c57b825f07ea121c1548ab909ca2164407877310ae173c1348a988553097c1fa8af106e22a6431380e304ae2bdc243800312a206d40b089e309ca2164a30806510222b2415487f71556115c9428415082e0efc57d437184ae2bdc578800312a205841b88b011c262bec659838d2d2d0dc66d48af104ae2bdc12f83f5090e139419095d10951097e12b8af715e21394241825f06e22a646ad8da715922aac97488110ffa1ae41c343bf82ba1b2c2639373071b141c1c9971686e32bc412b8af7090613946ad83be84bf2bc412b8af7090613940018951036a2ae41b88a9901c6490412f87731592203c164922705a22c021b8cab915e2095c57b84830006254444c82510b9e09a65808da925ce2b2212bc00312a206d457884e504d22c041c68a9906e2095c1fa89e310b2189ca3088111592210c39d81c9250a0c6c55582a325f9095e1b8838d1532127432d83e50392095a1f2caf109ca0efe56482eb25490e361348b0115e20e3424883f5058e07921c6c269160236a45648af109ca4ba440b87cd071a07941df95d123ed0efe1348b011b522b24578832125ce2ae21c6cda915922bc427292e9102e1f3415191f684d309a454c8371244e205c3e6838d05460b0c40a8ac8871b000c4a8826906e222640da85cf15722a6457894bb15560e3420a96eb07ea4d0cae881c906361c1cb418ff2871b489c40688032b3e0e1e5c98afa86e32bc40868003091e124456c838707e909a6578810d000609a41fa96eb082a0dc42478ad9070f5a4c9f84371a44e1fd4a7d426995e218a407182f109ca000c4a881b50dfa2164154881115561e9c333826886d300dc602435f95c20adc646429595d20adc654428393ba268c15b894a84bf4b8490692e884ab08749b1423399c24e641a780030266048409b9459238608cc019884900e61114023825528261dec14c825f215a28a4861828328de16c212fc22b216a4efc2ee85e10c7a0a5212acce1069e00cc039804700064e640998445109204dca2c91c30466095411590b5277e177438b89130b62459c141425584aa33849cc8137215a097a14ac5b1050708245d6425f84660d3c6709399000604dca2c88492772459c206891c84ab33841a7884900664e64001813728b21b9c11982552196599482942558e2e244c78042338466516411282a300064e64670834f1aae092601981332b2e4f82119d399026e3382104d6bf2a963d52103c8cf0e76) (ReplayFast.packedGroup 6 0xefc65a83b51975022626682ff0125002e0058cb5054a33040bf8089055e0e34661872504a2000c4ed814b14f206d448284eb0916019411795470b9e186c11682c317fe5d9436e400b871a052c00189db021a1034633849b04b20b0c0e482192412102400580e484b3052c53c838d19860a946608c351bb61f2c1da83bf197502265e68089032e2ffc0e482bb071a330c1528cc104a2052c53c800313b6241410c831b0e0e173c8b384810916045465a4089979a0a94660838d19861c940a58a79186a101404495b9065a331c5ff4089871a330c202814b14f230d40bf82a519820adc5e687250006276c0da808904b20c845ff42599bb61f1441c87c30f621f2c3ba82ef0d6a1ecc12c82d3121a1b8c8f48d2b0f464772202c14b09d629e21c6c2a506c3000c4ed840d0126319a152c2a51ab630d2152c14b14f20d8400189db071a18ec20280e5054a127c95b8e36880b000c20489da8127000c4ed8409012603921f2c14b06c229e21dfc00313b6052c53c81b509aa05241df85cc876b000c4ed8409076a03921dfc40d077e319a0a5c00313b61034633840901ca173401f8c3507ca330c0e08037083613dc981814119762ffc24f814a87cb000c4ed84091dce03920a5c4d31982000c4ed81bd02960efc3e587fa820b1cd400189db037a018404b95bf254a1f2c245819319820414202436199861c9c00189db05de0f941b087cb2b7d0f9666182ef09d60584393800313b61024072840d18ce17345c582cd196a0f94280934d00c256fc3e387ab02fe21ac44484059bba2f321b0c4eb10264ba4240800313b61024072840d18ce173416682c7196a3d6c202833b19760d8405494e71f2d0f9617787270006276c20480e50b9a0f945e69317045a10e43e587c3080a1ec465d8de126962ffa21cc0032b7e276a202c2ef10261dd4974817508b90f9617782fb0006276c20480e50b9a06f468f9401020a1f2c5ff8775269605d442d8cba85ff0bfc66184eb01d629e217fc00313b6102407285cd08361cdc53c84d519761afc1da839307ca52da049cee714f2024c26a84048127330400185cd054a3b9c53c8093186a276c0da82ff0f96204c97480f508725a1465a42ff99823b9c53c809305fe30d2152cee714f2024c61a800313b606d426684f5197605242e682a519820efc3e582fe877f204c3e092e901ea120465a83372d0a526c1c2841509590a9600185cd1dce29e44ed8093186a1cd426684f51976052417d81b5093e1b345c58591059a0bac5e68cb51a3e0a9408287c3077e4e8a17fd6c902fd024e6d48b8b0e76000c4ed85cd081a319c6ad8cc101261bccb6693930d7e2ffc5b28cbb2a4e32d2049c00313b60864030809705a20afc5e68d5b1982103463385cd1b521cec27a8cbb05fe32d424d833716ca1c5c049837a880b101465d43b58006276c2e6840d0769101600189db081210140724439872a12042458cb5021a0cdc914963d190a0dec38785490dd9106e01b8184880b000c20283930b99101627a94b70d7e000c4ed840d07fe319c65389e1172e0f962618e7a8787041465a43bf816a1d321dbc33707262a6a1dac9e118cd0e462668184871b10346334387806e4a421b0c003176a17321afc8292d7e03920b6c03702d90d5e45b8e7086ab0a2c515433d8d3615b219ac91f09d6255217bcae308990b3632d8b6485531b3c3c042898be629a212bc5fb0ef908860bd8737012a391437a9335162a0f5ca4c821700fa5e320bdc68b0442095c27d817a84af170c2eb868b2b2a2232110d65b167903960728c4b0006208a072c0e5183a000c11296e681cb03946468003137e06ec1af94730f8e1eac1858ae104ae5b9c52893b30bae0a241c4848111160434b0396372c7a0cdc9a38bc300c22354054822903b60b2c11095b129ce19c411680c48513095c266858b2756326a12bc0032dce095c5e180e5191a000c4df81bb06be51cc3e187970f8e210c570828918fe592c10e806085131944397828911160cf45b293b90ae61654544867c8513175c37d85731119095e0728c8d000626fc0dd835f28e61f1c421872f0822322c12b849b190e294432785d7146a223212bc00314a21ce464689bf037651cc3e388432c0e222c643838914de133430d961d0dd908f60018a5081d300dcb1940e5800626fc52888c32dc50376035806f0ead02fe01b8f4881334b3c93f873d047a234c46c406383424e0a027c10701b9010e0f6804f0ad1002e1ee83d724f6140425d839b128d00263b880e9005e51fc04c844b001203940058767214a0e1c790400980121dc40748455005e51fc04c867901ca02fc005844305121d9c03182a9065600bca2697150086116425182571c6208cc16682f72002401c2d583b9150d0bde2a0823305ee3d54b7f42f78fa21f543a391d12392423c7109088859b425c802908d215e0ed43f2839084af00bc85590a92006422c1aa91c90e8e0f0a031c0bf00160aa4a26849b109100263b880e9005e51fc04c80e50012110c031825685533c7c1c3909e84af3a6c84f8545139a3c7a031c75b005e1dc4a3f828901d2112c22180e5001202fc04c84550cf2018c00587671c62095c79096f52701095e2a69715096a5134305869308da0f44496860b0a9a234c4728d7109ea13e43024063805e428c74e909d0c165134021846d2116))) (q (ReplayFast.packedGroup 6 0x4c5c47a822b19aa4c9c441402f8a9200bc2f89512805f019c00d9239027e0414033801b13e615240eb8275247204fc7cb8b1d07e20a54035890f259617cc2c78289005e0ec47aa96bf157e099c46a402f8006006c03392391f2e04fc58e83f1052a163c14485a70be6114cbe985e713e61524035890f03ae09d4965834f032a09a430d8573054a10dc46a80e122fa06cc32682ff07ba13346b886cf005e24749cf919d07ea0ffc188cbcb055630b2017c3650e9e00bc015831102d6112c3a4431191da42fa017c3651e6a00bc53385ba85ff143c5d6826714210a9614480672fa617cc00d89f30a92075c13a92cb247209a43348abf08460fec1eb89090d86140c13d8a10852b006c0339239027e000c2a485a3238616842f984252f1a170a141c21d26f1096680e8435203507fe26686411ae218242638308820b07fc2a480212d6e544c0824221ac16062a033c22100021a6403382cb0216154c00786450e720964299860d08a6176452142598a920004451422180365b84000941326ce1a64033854900064afcaf890b480cf000434c822500cd07fe2a493a128de0a242ce41d990ee0d920e5c1bb036e24d2013c5b52da9006e00d802703960f72013c2590d2e163c2f885f3051219c415286970be20fcc2f9867104b2006c2c782892ce61af42db839d0656088402a8de907f6114c47b8d432ba60b4c24d86951b520e1432686cf06e6152450385a7069e133448781d900061a5c240861b0ae6079c01381ff052a0a0c3a28b190e8a4a94aaf8a0e852b0a543a292a514e60b845fe4295984e2f746168e4118510a0e6ef879b0f820a0c1ff898f26d2269a141cddf0f36204c97441ff85060ffc14a8c24804f0cac00d83b1090215cc06c8027278e01840ff87890f061f043cb8ddf17f5009e1b28027238a3b32169c55b01e6057a12cc32b0d2e1524a3485af1d4502a69fe88b88037006ca878697274202a400d85c28153006ca87852f0d2e53ac55a85490b465dec1e58a3080370dcc12c82d301520bfc28384ff0dd21bac2598d47084a201c0d685d700350bfe12c83390d2e51bc9d08289039502a67aa80a885a7096434b80a90006072c11082251f525882133c4b31c6200741d44259ad7e02a600182ff05a6096405488f3247902a639d83730f762714b3d80a90c29096613382d306e61a5c2a4861b06221eeca8996b70cda27142b0825886230de4240875500aa0d74b748a61070e06fa17fc2670d2e120430d8573099a072c3aa8227044a271c7d4832c85a71a5c188858f28de0a22133c2d306220b4c3dd85610d2e19b4b5b85492a260dcc001826685a70dcc34b84810c3617c42f9858f100e0b4c32184cd044e0a8c2b982ff138e0894196cc4127f20d7217fc5f107d60e7c19c84fe85a717c42c785f3100e152419e82a5a7260fea133c9c504b34efc11583eb29fa28c2110c5490be217cc22980010cdd0366aed80d9069e3acc11087d50a8a48e47528e4d1d0e5ea43c742218fc2393206cc54901b21a5c75140d981b215243a795db044216842b18ea706b2314c24880d92bb60392110ceb30a921a44343822104b23aa41338c5b140a1f442f387470b3e46442b18e77094e3a9a133c74f088e299c21a8eaf1d56505425a84231089096606c95db0e9e03942238a67086a3abca458eaa81b303641d8834f1d663a9472687e10faa00b42a2878f1d0d08be02a96e9070d036611083b10a9239340168eb30a8a0ca43ed87710ece48e475183650d2e3a9453380d884430d8c1a8874f156a3a9a10dc3dd01c905d632e927e8297086c1104085869e02140a5854b259d052e042821d0a3a49fa0a2d35f02a2005cbc64093ad7e303c0724085869e17c404980850a92052ca759337028a0f2c2b18a31069e4cdc2b182271499052e14383ec828b17c4a75810588ea0f72042c1450be21ce41a795950c5e1bbc5f285c9010a596c08284a1044e01541eb91c30dce5e340af84bd2cee12bc2b19660810b0d3caca94eb17ca1ce4377862f028a089c0a5848100aa470c373812d075a5f4c8b38f5525e207140628a95168225ac0348b590ca202120a5c34f2b2a04140a2c14b0e7218bc0ba81450be2339427f41758dea052e0a2834f0be215dca7580930e72152440383cb0ac628c42f8834f29d6201c2b1854912ba170a0a2c5f1044e15dc1a783dd07ae13d40a28657069e0f742f885770abe345c2f88577069e19ec25082250b9200046f14145869e53ac1d7971f002e01f48e194c10a1219ea00ac015266d04161138a190a964b3c75186e70749024e29785330a521484a344089803218b2005c0891ab63304044800b06c2330c3a886450432052c53c800b17160bc404481c902fe0ad404982bf2181024e030814b14f2002c5c582f1012605fc5e6826703b62ffc0ae853f2049024e0498361012659140444093997602240a585011ab6052c53c8cc309be002c5c582f10ea2191488640898112319c001840d13b5022600189db029629e40da8c3500162e2c175817f05620c343e587750f860bec2e6822f1986022465d84d50292024c0ba8591059a1d341e18bcc811308bc661800313b6052c53c8c3500162e2c17585cd0812039417d89e110d62c1c9a68cb5028a0224082422f8006276c0a58a79036a30d40058b8b05d605fc158830d0f961b3c1f28cc10ba2) (q (ReplayFast.packedGroup 6 0xde49b04063838200dc12782270362042c9659167027a2bcc38386e701a6530c1bc923a809b093c026811300c606c61128a8c80c7018c0c0c49f08ed044e031806f00d600dc127882f25f64ee48b382111891018e0e08037049e089c37381132606091c0858871044e1b9c089818100c6013412784650e820f7461041818382093c39e80a50362119408588708227018c089822702f6111c39e86e72386070412781812756196491d8ec914665c7c1ed4113809a093c1128a8d043a135a031c04d038200dc127806302260894546810b239a3fd2089c03703824c0c11386e7049e091c126810b15e614bc12a4063888e1cf41138659238613dcbb4404d844e013403191c3089a109420d84fb09ee10d4089873d0cb25da2089c121044e1b9c0e08037049e191414781c52aee2fe412581130a5e184417944258916093c01b847f2bbe109421c448b806e093c2268753044e006c322873d247610fa23fc2271039113611391c3006e00cc6f54063806e018c7cb80dc80c701ac0378121006e219a026c0371636070401b8447009a06547cb844c809b00dc765804d006623ea026c0371d96170c2eb8447009a018ca75845c88ef1664715446d954e0c4618882af056e2eba230d3a1291d093e1278849049e012c037816c849f093c01b8b1a849f089c3738037038209a498181d508c2370432c824e88c31174134424f803651a412780c488bb1174a0990ad08ba504c2a6822715d64ee48618d712739117611386e7025a212422e933b0a524ee48b3824b0871117676481d5025a09fc0198073008e089c57593b908ba5b540efc1df0b85117630b939c88af1ce473d4451a2fa0a3a226c4af086e12243a744478cb21cf421ed23b0b8507c654691ca83bf077c32c8ec883bf089c112833315a24ef415b81df043a07c421e41df844e08941998ad1277a0adca759469051e089c8e188a724361b9c223812d03be526cab9945d2b39111e90d84470a962dc2223c10d08fe109413f443d844e08941998ad1277a0adc9dc821d28160a3c223843d0871111e096812508f910f612883b107ba0f5cb728ba521a2160c62b41f1a772089c8e1810b22ce5b0c02581f1111a14b4b798bf9051d10e6113827f086a071421f4435844e175c32b442587ba5b941eb440586320b0c15f8dbe813308749bc8098831b089c1a7818c86970154751927f0e7a5cfa11cc3d701c907ae9db84c4831b2bac1194147a25a2fb2087cb7317da0c84af940ff812e31e415b8ad8815b03fc2f195f3015a35541518003012e42d459e81d50d0a07a429c81e703a635541ca903504e6207c14a40ff8006025c6bb40ad909257cc00180970546459c38b86e7006622a485a409785462dbc0568c172be6240410e93b928322f64113899d02160a8c58990c3012e306435a8725021e0e1c15c8a41080a051c07f880d109e10d2087d3b91092459a056d5f30546000c4808425087210f49de84090bae314c087800f003222c405695b518de4c641978c75031a31a2087c003277a175c11c8013003a1b9c079810f047607ac25891cd216108e600193bd0bae2ac407d823906960fc42508f9686974d6c1a5856b22cd08e611c8bef0d0a042c9e4866710d62d7c63a838518d210c4267847b26d21204401880d25d110f600184392be6240415182b715a20bdc21e93c910d6403cb62443d95aa10f443c84d0887b08e4559974307262b5c7208ad28473042ca0c94bb047223449dc44398fbe0adc7f9443589d61b849134425928a0adc4dc409d936202744ac4405836a06ec520428b8516399a1b6cec706da448a1fdc06d0eb90fce57483ff12950fb6206898887cb36cc6304043a77e010a1e5c1c10a7617021aac01d002234da196c7e7075d0a4e322884a851f3364250874e82870d541128805026e399c1518227181e13349d4814317060a2e05c8ef68287089440283c302861a84165828f1c360cb49ce4143867e3de41128805026e399c2f38ac32d7a166c14985570516161c39e8821232a37bc1408143026a27c498181b0865b08944028c0f0d4217cc2f8858f20321654165832d051e1c542db86c710c90f0e1e5833e86ab0cfc112880506aa0f2c1e1821d00d20a4c7698ac28527201409b866b051608742b9859b0526403c6ac428b844a0a8c60784cd275222bc1fa822505960a044028135026e399c2f3862707ca19e41458f79067e0fb456196bd1dd216221f6c9390be617c4009841f0db60934a0285c913e10f9611b92a887870b041e143cb846e42821e1c21d26110d5610e85510e7a04d41aa433f867e00121dfc6a1043a2a8a1dac1712e5d0eb60168510873b1e3498181c2871b0534002436b874e0ea42938a5686c70dac6cc8801092d0d8627f94fd0a0d0d760fc8e5286630cc483040c9859e03221acc57d0b020fd21a8ced701c903260648906867b0944a4e425b84e6096a196c539083e28da195c29d265220b49c9946e85ff0c3c3e388430ffd059e22a8166854b2684b5593f0852b07a411d8df081df03bc7f54289818e000c0188073009636a414486e7012a432a144c0030062031c3738073009618fc31b8da9000634ec115415f8dce11148e1815e84cf2a34165878a820b2c140ed8b4481b721f406d40e18b4a0f5a017c0670036152400189f32472075c09f8f9704ea00bc32c8d5b0c6a) (ReplayFast.packedGroup 6 0x25c22840c78002000c3738aeb006623d4017875f03bd0306060865911e903060008003006601cc02388492e2642b485a40b5a666000c57581f080ef1aa4001845f239627c42959509056a160c55e849516ce1b648ac400d818e04b4095897f024a00dc0018033109209f413981d500e611140238077216a08ac38b87111ad6236c0af8619097e00341ed8b3c80ef04940018033088a470c57580f300ee19643af94eb0b62170a03bc12b1092000c08c827305322bac13e8077025a25fc01986a9016a0634af940b5825a04ac4bf8125006e04648e5828f101611e4309800d057242ea03bc037006605dc095812d1092000c13e80f303aa2bac14492a3074a2f942b84045806a096a020cec1016a01140178ec31c9e150c1e48e8923ba20ac3ec804125ba46fc0024041816a393c0208e89079201140178ec30a86477441291a11b42082c2d68e9703a2000403b817f018239e40ee82568183014c5514077800202d472780411d120f24022802f1d86150c8ee882523423684105882b0fb2152c1a5834f2e150116060854b008a00142f380411d2e059473c802f1d86393c4b181631d82151c7448d2d0b5a01dc0f087d082cb152c02285e723222a8c1a7866b005e00140208e97117e3b0a022c5e700820304b70854b1d82393c74481651cf24afc8c8834f00a6082c022405382ea014a0b2c5e701823b0474485ad1c9e00bc761803525b60944b708ea500823a5c2fd85430a96074401681631516089c75d855d118e3ada0b1c34f04da231c89740c1836217b47604041808209cc01a92db016b3b040d883c51c9e00b454385ad1d11010602081b11d82572461792370faa474472791e31d1101060178c2f000a08b47278ec1078a3b0c8df87db0ece1f448d0845519da3a2470b95e724a65d6c6d0943702ca058c6f080b50f721edc0c9879901822d4c02096a684971124af34229878a2a1a113d3210fc1088e0ac89f483771cf4a679261043a21ea0dac02f277106ae475888d00aa1594017854b254505de8f68072828f0ac415983f4821f0fcc9e18cb10f0e5b72086c72f05fe0c3c3e3884327a226141ff8bc88207042c031838681ff03fc4dd4101805e4aba07fc22701fe1cf40368c61247600bc0809319072614c4693808a820303fc1258c6b0202087401b82270e7a318491d8add061605446ee8bc10cb20aac531848109065a84638410198d603fc1258c77044e1cf4630923b15ba2974280821d02a237745e083d5055640440d582c716ed03fe0dd830b012e0c543e5881301fe0404086810314b9043627b93aa820731f48068c6a820306ec1858097062a1f2c4098c7d15ce216463540ff844e01b64dd840918a9005607f81b5001601b40018223182a35dc0808c7b0e6e05ec52c8b3f0902120c636810d2af6198c6939737002904060368223182a47dc3e288390f961f043ba8813000603fc6bb8b3d136e002c2048735036a138c0808481090631b4449834307f62964081810f16e6038c3148fd102ee1b942d4808705f901b607f81b50016000c0a380a5006e05ec5f68c7b09c6088c60a82e31aee4a94240848300da065429d8c6c828f03fc6ad81468447356c07f41e58392127432d847c828f002c52c84e5000626dc0de8c150e6a2cf46bb8103254a0c4c24084830f9631b43e0810f16e60ac40bf410f836a03fcb758229082a07947ad8c7b176a567c6394103982a296407f82eb05c228540a38b7281ff002c63c80ff14b2040c60a849109ca2cfc9739461021d040e0058c7901fe29642488103050a2dcc6d48c7b0c46344c5f6819704450a1663c8103056a05fa081c1b502060b4463d410398f2002c31180ff14b212440dc8d7b24ea344c9a1864d16e62fb4a0c8bbc81ff31e40058003136e12441ff8c5d01fe040c0058a1709c6133c2018c7b26ee31ca111cbbd055e05fa07fc10301fe3052081c103036b06d4151800b00060b0c16389b7182a31e40dd94730f96204c111900d14b1088e00189b7037651cc3e58813001600dc204888f050a31420dac1b514b22dcc151800b000626dc0de82231ab60afc63c8bbd0c4e12449a1865118f613b439d88472402204cbb58c72844706d452c8003136e00dc5b982a3182a47dc20487cb0f8a3144409883904460a163a98c7a8447000c4db81bd00160bb4460888f0d6a31e40528bec836b2dcc1d682eb182a088c4db81b505ca2fb410c8b2305e231ecb6684cd294605fc1e084810d3604dc0978c79115a1cb45de851303b60a121e0cb73075a0bac60a831705ca2fb41788c7b29460f043068223057e4614373826e87832dcc1d682f118f60b949698bec875b002c5b980e302c200140978035247203f4068c0d102750d2620a9766835f06dc9d281af05de0f049bd42f39e6a17b479942558bfa180440c424baefa3f0a10fc00326d9002600487da8363443c2a283c503623d0410f85e7031a5c2c3ea91d123ba415a10fc1b11e821514001821f15d62124876823320425c2c3e887471b120f7c6bb421f869e0f142a290570b5a3d0401683ad08220bf20d8d0570a8a0f1475f91530fb61d9c91a8f40827b41741a44113911a00bc2e4406380c658840264063809a0ec40318181088d018e03181c1006e4c0a031c24f00c60874624406380c6070401b824f044e087c546810b22ce04f457987070dce))))) (q (q (q (ReplayFast.packedGroup 6 0xd3c5c28199043a0e0c8788481026a048c151895f0bae223493d83dd07ae4c0c0b08867280a3724266839503a612e407381432d7a12a41ce8eb910d200120ccc15d006206643aa813e8333165446185d70676243c000815d033214cc2ca82251186175ca83819b8be6107a0ccc5950062209c0cd8a0706e64d9a0aec2250062230c2eb806f02ba165452a837724d25d0cada92fb00ce06641ca882704860b2c1229506833300c40ae837724d24bec0339019006205741bb926925f6019c1bc81990a0e0d7a0ccc15d06f205020aed3b916ca175c446806f0062230c19d815d2a8a56d451f8ccb11560dd4b378d6907421c7c27e806302f905762eb93b916ca01bc01888c3067605748d383eb03320dd447e85d7111a06a493d85068353175c446817c82bb041c9dc8b650bae2234037803111860cec0ae837507d206a4471817da4f65afc4458a6a82bb057400e93b90bae2234112803111860cec1bd813700c649ecaa796bf04f602a20aec01d043a4ee42eb806f06764d8ca05852502fa4cea067c0b90a461fac20940798c421024275403180621ce401b927b00621ce403c80370a0d01e691c85d7067600c439c96bf042a230c3a080cf0e0e2d940ae8078842b00dc2c5415d806e188411080f31afe32cc0728a3f0ab6536470e4079ad7e179c1a78f3f221a442c2f996bd005a0ca498381b10fa642ec543874b0cea01e2067c03701f649ec2c585070c8a5afc5bc8621221900c62eb85f500ae05749aa803106ee0494067875e82bb175cb7085f482a30ec424d813500ae006c11281370546179c24090190be617c40008939000e0f740098023099a17e40a184a9073a010405c80afabce3c4a001c0030c9a108a053c0111271015e096812f023a04a402a856502ba2d7c00f81510eaa02bc39480572312029c33391cd29ce0b520aec215025a04bc02a8565025204742d480f301f6057446b94eb0ab6170c1eb87e70b6116a6096812f00aa159401b91ed22990b4e2ad8129023a00dc1eb83dd0fce12ec169415d803604b401b812f0252085424d875500aa159407d80f311ae156c0ae81ab044a16a41eb978707b916a628382210b16157485d415d82ba1724a6c850114a60f74072907b0aba17cc1824215825a04bc02a85650252047400d868d0d3a21cc24e859326b6007c2e183d70b4a1f9c6f685b10429169e2878b6905ca2fa2087c0e50316143c5bd80e30009000e001810e821b000c08640ff800603fa036c00300d916860018a1e813b000c04e43e580060f921f9c00307e5072e00181ca8b3f000c3ef422180060882152c0030549167600191a886e3000c1b8433580060cd20bdc00302f5165e0018aec84c7000c1314591800624da2c4c0031499161e00193bc87db000c1f645818006530a2bec003124515de001897c887f000c21f457180064f0a2b4c0030e91157e0018c568347000c0d1433380060cca2aec0031f51155e001861c8aab000c35145518006432a249c003092515260018ca08543000c1504547800625ea2a1c00313411506001956e8a77000c83f452b800656ba290c00316c11476001883e8a33000c303451780061a92288c0030ded1416001958a89f3000cbcb44f380062472278c00315a113b6001962889d7000cac344e78006271a26fc0031291134e001899a89a3000c65844c780062752262c0032ead130e0019214897f000c4b644b7800624ba25ac0030b9912a600196dc894f000ca0444a58006470a24cc00310dd125e00193f0891b000c90b448b800620720c4c003031111fe001892688fb000cab54479800654e2232c0032ad9117e00189ce88bb000c9e040b1800602c222ac00312dd11460018964889b000c4bc44498006259a223c00312d1111600189708873000c4a64435800624ea212c003127d100e001891e87f7000c4a143d5800626621e4c003131d0f060018940875b000c49043a58006255a1a5c00312b50d0e00189b2862b000c4ce4313800626ba187c00313610bfe001895885fb000c4e542e18006252a159c00313bd0a6600189dc8513000c4ec42858006268a136c0031329096e00189a884af000c4c04249800625d2116c00312a908ae001898c844f000c4f74209800624a20f8c00312690786001892483bf000c49541dd800627aa0e8c00313d906de00189608327000c4d2418d800626aa0bbc003132505d600189ac82cb000c4e441638006279a0afc00312e50466001894e818f000c4d340c199320dcc5eb40b7836e231205ac1b103f6010203bd0bf20965e0c7944073805e1aaa024cb3f01c9011e0068047026e11740af8a270006003409b8248808f031c999400d806601cc02380770e3e03040eb85270a4a504c99980030dce470c5758849001a0124164808f007e2a4411988b68093451c2d88977041256ca006c03300e601dc09880c103ae14a4293852528264ccc02480030dce2bac00688490bce089405a866b09e65c8c9f3974b073a00140d8845f1c5e02da05ac22500e6011c09882a30092000c37382cb1b025d2c66c847f18161ed42f285c90386117c390407780660304a09933300e601240018aeb001a2124bae897f2a0a057c08c80b500ee2f9414f411992fe04620afc8490006057a060c003109200044bf80c102bf451c51340c18002031c4bf800301822bac0c68119a772) (q (ReplayFast.packedGroup 6 0x1384aa0946f06a620a465e8cc501ca30dc0d78a7a82bb00b410e962f00a901c632c855c805b01c40168055201e0dfc2e1415982b23da204cc05509820e040dd809680e300b45c98070810f179c8258f29217e4cc470440778bce37d48bc90552c9a442a038c047044a4ee40388caf0ab901c6023834f00c6179cb10850f031601dc8258f29217e021c038402d843a2e4c11285e70be600bc0ae862f0132011c127865906f2157411096210e9e43048258f29217e00b41254099843a05742a5802f043a01542b2927f2906108c04c829700ae09fa268c15300c512362b883f30ad2134424687870c9e244465c44a98c4a538c2b840ffa1be03fc60c433987ea0ce424892a48933189c11b86788917027467e8b1e88df49fc32e802f0d4d11268c480548877161c27882b7066502c603e80b087ef054c1c34361844622841c4426384a2098a1aac03f06c108a603e859c82cf5d0414740d99d6639340168e870b5a059c75a80d904523ac20b3ce872bb6059c1aa836482cf39340b3804086ab011474a8acb00810796542837e82b305640fd93fc822f045c0f242d5857e086497a428798723da407241cd839a0a1c16a42df80fa1c7a16ac85d03990a1e60d80310a81088e27c8b5708920ffc2088b5b00622d8a10ac209081a0ffc2088a41148a00c4525420f8b8e083a0ecd26b00a9067e64183890ca9052e039814b117a2f9424f8b98829701cc04a8215033e07640398e45042a356c7e0814b1c720b0409181351ab63f041eb87e7151e5e320a5c073029508560ec80731c8a1af435d80952eea5c8c5df8fbd162a0d54bc68d5b0eed0766039873702f62f9a0cfc8c9111901ce01786390c76075c39b82150c7218cc0088013006a067c344911d0a9e1a6c14380730cd61bcc35f843103b210ec16a82230b7a07ec7a883f685ab08541ee419f842a01cc34587370de659d48b49165033e0f742874287850e127c0234287805e108431c8633042a18ec9c98648842b356c10a427b89be031a10ac6330c7209ec469821484f718ec37485590a3618e414340738c7201cc13d863b0a361564143c9f303ad09ee319863911a6239425a40738c7601cc22a87110822002c448846e80e71b046ad863b0d1601cc131c2df2a4101ce6ad868b037e01cc3d887c304f6002c9a082d480e7356c35f86c10d5e18ec345828704c601ca143d52117be30cc24591f117e62ec2131c68b0dd21afc360863b00ce0a1c005849904c60b7e16f82eb1471098e0d882630bda442a131c41104c5122e51d932314ed0a1e033895e80e701cc13dc28712bd01ce387873700e6002c24f840b04f511be31d848a88d70704adb40658e5a01920d7c4dd035d05968808164811700c404541e58592079206cc06701b1119611293e488bf00dc765402980523baa1a3c49f068d0f4623783d088371b0c5b5440f8aaa0c1a1e5c8852f650efe2998a4282cb262c0b24367808a3efa1adc0372f950ce61fa8aa107f654a4566400d8002097c0064291843a124a006c00d006e0a443b6835b0672070401b92db02a20614958800f2a9d0d6e01b82910eda0704b5b8fc106721d0c2a583bf2be250146684291801a070401b82c10b32127c7de876b0522097c7a4949913790a861508031093100360a98179001906961a781a5001b00dc0069634867f178c2f08976834b0d3c0d281531dce03c20d2c34f02a60694350849d04663fe47de41a5869e0004a3c813702a606940bc8ee8834b0d3c0008153069e44a40d2833f29c6068a19fc40b199906961ad840f08c905ce10e80b082a705cc39e8037034a19642528ecb087a054cbb441a582e60b1c20d817b099a089415181a50b8610fc19983e509ee0bb422f80410d661b2431483670abd069639e80370a62175c91d83f10d42496c1e541738002050e20d84cd006e08940e085a909f613dc0a19303280a0cfc3c68173227e103427681a524d20cca19fc4cd054649a421f85870666117ca5783e48287011c01b8ecb24b6128423580371d96496c24081c12606106c2d484fb0c8a133411282a3028644fc19f97808287106c2d484fb038200dc765925b0902191426682250546050c25493c7073a017402045a9806e501476585c308364d7401b8ecb0b86175c20d94eb111a52b20f8c40b03e1148e1f38cca89fb356c25044eb8392207c09c934f1195137e20b8192889f113c6f944b98e5617ba20fc1e91f81104e5478a2686bf476c76c928086a7435ca59915f0cee454219dc60f19b10ca6bb380c685ab1044142427b802a09e6208834283e310340f84043a312010a122cb9b116628742e78b508487178413c423f86ea4efa10ac8db1f8106d62a68d7c83534c2402a41998576040a0aed33306a500f601e8364822b274c12d41018062137cb79968281cf039c031951e81cf165424d821d022a039c02a806b06ee235460987592565039e24d821d2d62165409f819506ee2354609865f036a4dfc6a0827f2675033ea48823f2a8900c601881990b2a163c4678100806300c40cc85951186175c19d890e80630664073815d044a00c42eb833b07be0d3c02a89390022001c00080670bce553c11181852d7e5354067858b1e7d06660ae821d21e20a8c1c184810bae0cec89b888d01ce0894018921d030a5afc2c593ed000201e487a40e782ba089401885d70676) (ReplayFast.packedGroup 6 0x166402483d90a0258748138a0b0cc2108a001c01f0b3215cc024802d00620f5c1ee822500a6120402b849b0036013400184f509660152001c22500a6120400f802d00ae126c00d804d0be217cc1ee84cd0b3215cc02480310a021a54b0e95df000501362f885f3005a007c1ee83d70b1e1654024804d00f2021680c850080fb0f2472080c680f31b0c1024055abbe1232029c21d003e00b49aa806b005e0f5c01880b12262007c037802d07ba0f5c2c7859500924704280839b0d860e6425d95451196108c41384330c221e92026c01f0b3200c427983ff08d901260268049044a0032026c02d003e01241eb803107ba13dc026838306fe070405f81230fce5c1c1d7800f0a4e00040eb404d805a007c02483d70062070403580dd023e1f9c0b94049805a007c01883b1009a0154024837f01ce4bca024c02d07620134117401f80a6089410e808500f2012403e801f005a12847708667028a108a042c079010e012403e801f005a1d3c04b843b010a49ea043c07d003e120410e8da480f30874023804900fa49fc02a4049814e0894057821d00fa021c26884a500f2012400f802d051e4ee486183d724f6470428084bb092612bc92f4087814e01f40248055043a074c0f6801706b601f4024801f00f20154053821d03de27dc0d58225231214045c980c12be60ae404340c1846a2b043788082815f007c279840d012d029e03c807d003e029c147804901820664770802d201e5b1427a80ae8183029c03e801f005a0a3c8e693c90cce2a7492f886b2aed029e00f80a7044a1ce491d843a814f01f408180c1014e007c1128233012d030603c80af80fa4f2401680af068a5a9435640afa3824f4a053c07d26b65f4204ec4570059022e249871e80fb0004024407987ba00b2029c4d1006e014a024c079003e00b402494eb28d228642a592db2356234c96782250026108c20e83dd237a093400681130a01014eb4783f6809300b41eb83dd00fa012439c83b309ea014ca54404980f2007c03e810b043a022c9278adf0092154a045c04700fa007c11281430a4257240d88041043a00b41ee84cd00f20a042f396bd2776022c034844726de19cc6a9408b803e03fc2908047005a49ec25483331aa6027203ec04700aa00b41ee83d700f2007c112900f0466025c0b34079803e282c023821d0351007e112801e80a700442a9401f80a6599400f8053058e52f200fc5d90b8e014c00f84f1066610fc158804702960f9417681b12b9201040fc848a80a717c4029807d0cb201e402a407d803e0fe401680a72f19014e32c86a100aa16342c9850b0d861a346ce86a1119201f4899821d00a501f6346873d01c200b203cc73d043a11ba00fc5d7003e01e429883f080f3175c39e802d24760f5c1ca831f08b6007cb75941f00c7003c49c401f8e7a00b491d86590b2616342eb80631192142c23986c307ae01541ca801f008644cc23896ae80c71cf4016923b005e164c6d7819d072a022a016c063000200b203bc3cf077640c2024c00f077d00b6024848100c601dc0168047084202cc09582250a5203947f793a9168e05042838b11130e062a016c02d0092120403e8383087900b603b80630092120403e802d0e821ce49fd838302a601e417b83130b8606c402081f90b16141c05c8b5f1e0d026622981eb02961e82024c02d1eaa018c11281cd054602640318225039a0a8c024850e813300dc1c8838881273d8c0978efa80fb01f4b70806280fb17cc2f8806300ce0a8c01680010a963d541128093011601f42e181850dea163c2cc858b2faa043a049c5f300c6000496d800f043a297c01680930b12170c2e98d16812716640608a0a80fb018c00092db001e01f4033802d011646cc2e1837d2032487203ec25f00c501b678283b91e15018e112807d00c606fc01680771212073403680310302157427394730f96204c806823c80fb01b402a8093006206042ae807c81270a0c1c1407d80da0154018849b25e608f41bf96e90036015c1c391ad0be64cd203bc02d1ea901b6016806d16be170a036c04700a900b60168031008e01b402a900f00ee007c0164077805a01b4018804700ee12041128055201e0264b10806d005a00c40238077090201540dd8a7f091101de016923b00da00b4018804700aa403c2eb873d0e821ce41f882330342025cb10845f289501b601685d700ee599401680770062011c2eb800100fa154c1128153111a01e4ae481b10082455c0368b690aee314c3128f4480fb008c000802d006201dc15180470bae179c446822502a601e4ae481b10082455c03685770626314c37e80af1e8501de01685d700ee1cf42c6868f0b26029c4294077805a00c4112946929d64e6c68b80010a9624e42b285611462541c00991bd084501c616f9544805b00b4000821d00e201f423c9511075501c6016800106d605741d58527244601c42848dc5097614cc29385c30cde024a038c5c3069e00b4000815d0756149c1b586c70a66089403881af01d201dc2c2864680ef000491191d90b16535403b41af8b8600b4000815d0756149c0eb800f06d6089403884b31cfe26f20aec02d000201c4008807f25b614241c185c280e302cc29383ab2b420b7a016c02d074e265c1d4960f2a5e01f40ae80630e1a12bc03884ff015101c611280712cca0894038806309fe))) (q (ReplayFast.packedGroup 6 0xad411f80432b6a092c11d80ba872b12cca1f842d0a660ef21c8c3ef00ad091612281ba85030a040b14359827e03ec47843278416015a14dc411002909160ec84ef044906b607181d8830f0d3c5338365064e4ad41d880212f55028e9a6805680bf05fc208840280970d640bf40278146006c13e82750dd61ba4025802f0c6e18fc0e98187035a017c28f81730bbe50fc0134187872a05ca051c6eb0dd2012c00d802f0c6e18fc03980a306fe0e0c28f9725035a16cc2d283d1234a000414d40a38036012c27d86eb00e6186c05181ad072a1694326800104fa36a40df818703b2058c13881af054a15fc31841878016058c13882a506ca112ca3a40a38dd61ba4025801b005e13d428f837b0a5a36a409981210fce0ebc9df8056803700bc00d804b00e64edc27a86eb0a9a02641f38a57075d006ea09804b04660dfc00a8073276e13ec1d886e90dd6153404c8647030e182c9ce833b2ef2006c05181d7001e027c10c95e2813f027c039854d0c8e17dc367801b2472036c76e8545250e41941c58f8c81b72acc4fc82e51525012e03986eb0dd2012c2599201072200bc12293b707562e4c2a680992826061c06d9439273a08cc19d80152cb2169cbbc43918c6e18fc02584b304fa09d40788205106a0e7c3418475035a15ac1bf8033004d012e27f8037072213fc37486eb280a00045c380570306074c4818217009620bc2bd439180e64edc648845f09fd091600887dc8007000c122438b8006176a1c3c003083d0e06001841286e3000c2d0436b800627fa05bc003016d0056001801486b7000c3bb433180060cc20e5c0030395036e00180da868b000c2cf410580060412152c00305490ce600183708017000c0054021800600820bfc00302fd0cce0018596865b000c2c84169800605a2047c003011d0c7e00183ec822b000c08a431d800624520b2c00302c90c0e00183028347000c0d1431380062a8a188c0030aad0c1e001871285ef000c29b42df80062c52163c003081d0a7e0019060852f000c2a842918006278a147c0030dad0a2e00195d68507000c4f442818006152213bc0030a8d09c6001854284bf000c2a0425b800614ea127c003225107c600181f0849b000c29540f1800603c2125c0030a3909260018518847b000c183422f80061442112c003098d08860018cdc843f000c262421d8006130a102c003199d07ae00184be83bb000ca9e41d9800612da0e8c0030cd906ee00184b4836f000c25341af8006125a0d5c0032d6d05e600181788353000c13b419d800639ca0cdc0032be10666001953e8303000c69f41738006289a0b3c003043d058e001845c82bb000c2d1415b80061d0a0a9c003143905460018b44829f000c5a841458006301a0a1c003160904f6001825a826b000c12441138006292a088c0031721043e0018bb28207000c6214101800630fa07fc00303b903a600181d081cf000c0db40e180062f1206ec0031619033e0018b9a8183000c50640bf800628b2057c0031875029e0018b2a813b000c5fa409780063112043c00317a902160018ccc80f3000c0b1406380062e5202bc0031f810156a51873b057e1452026c49f027d01260018fbc807b0c7409e4039919e4bb2018ca3d00d100b62a291d524a900ae00184850822134a00fc54d24b2190400dc14b0a9a006c13a92d28037496432340038036000c0168739111a23ac1ee84f52ed200443ee83b28037089400f801b009200b41ee91c100064ee4b4183d70a0212ec1cd80310056021414884ae8057007c00d8049005a0f7400183d70a0212ec1cd8031026e14241bf805102e5006e024802d003e0f748e0800327725a0c1eb850109760e6c015803107060dec0359623217a00e400d801f0062053c3a7403980064ee4151916700a900ae02b804d005a007c1ee83d700064ee40248031238214041f98063073600ac1c1880500de01ac98394e708c600e2015c049005a007c1ee91c100064ee402b804d2d060f5c28084bb00620fcc1fa834f0762179c03c8085025a04cc1ba8419095e2b0c77b95df007a02c433a802b0422056c70c40858006007c01881d880f3015c0268063003e00c401683f300920f748e082a3026e04bc145850480c700b400f83d700920f74280839b0732000c9dc81010715015e016801f07ba0f5c00180490062140425d80571122175403184770706523c088807080c7127c00f4057803e00c401683f300920f7428091c10c36000c9dc93a12d06523c03c80630216015a03cc645274200b400f83d700920f74280839b00620fcc30d80032772523c031805724de0aec14f823b25e655141bf40638c8a00b400f83d70006257c9dc94192d3609c4067844906fd015e01683dd099a012429a833907ea01245128aaf157612446894055803e00c427983ff0621014e10888cc809b007c00193b910e5006e10e808a8007006c00f8003005a019c024808507b9006e016801f003616542c7841a8037000c016801f006214cc00d812b00d6047c037813107ae0f843f3871f00e20ebc2148a470336013a00dc00300ce006c04e804d0a66007c0168595009200c41ee91c128f6018c4de404d803e000c0a8802c803714cc001802d003e00c400d8123026a0cb41eb401b8a66007c2ca803100360ebc00b801d0be617c4286947b1379006e001801f005a) (q (ReplayFast.packedGroup 6 0x1ff43cb8803008e0e141f783a50b965a14222864f082e381c233832f03220fac107807b0419011e0a484cf03d6093c70884ad088a105419b88d4807b104422a849103d6093c125866b07260f4c27b84f50afa5a14b4b4033803a011a018c1b107160012014c5830095008628f80890e0100761a7806f003a00a401e80310842504c017923904a25eac010836514ce1f443ed91a10f3a1efc019804f0d9e4b4cbd3800b1e223cd47998f1b0b5a0b3ca3e85e9018608c4600826d05ea180c156404f86ca00bcbd5854d227a05ac6b88f111e360324796403384a241cc99881fc806300f4014801d084201bc039805b04a209f41b28a671ab600bc02b926105b209a40c38a7d018641ca014c01d0a9a108403780290cd600f402d827d00660a7c8e6819509ae4b2c0859371261e07a4b0880312a8a013c19580271ae100ce00e805b04fa01bc210819500663e5c03580710392032c040831b0e1210dc05e82d104d200bc014866b08c2007402d827d005219ac019806f19960e84281817c80e300a43358181082213ca02dd413003900f63bd801c805300743bd801d006600a4210806f24723e5c035826905a207246ad80cb007a13a45548a80807b00f400e923900de10840148d5b07ea09a410c80bb005e0cb47be81f701dd00f6014801d0842072418d87090e0e48e4037819500663e5c03580cb01020b44134850107360d52014c01d00661f742a6842100524c5c342937114421904013939280630e8ca474029805201bc2df402980de0074019842124723e5c3ee802900ae090c17b4029803a10840378269006648e47cb87dd07ea153402b802f05ee35ac48188db2b32182c0d8939f03ee0962010d7ab06ca299c98a401d804200c400e806f1f2e00a40a0800b007a59ec1b581a3157a41741af85ed043e05ac1b28e710cee3f9201ec031037500a603786a925a20ddc1f881ba803b02cc2948001006624e4010806f02620074014804904025c8c43697392a0637f2014c01d026201bc0a08033127205bc00082a30062002c010805b007a00a410c808f0f5a0b540308e290b9601c40d882030f061e143cb87a91062022c42f84b90db22f42045c00b0b960a644198bce80e3002c2bf8069179e331453d81db05e217b4811402980de0504005805b00ae0e7410581b1005215fc20882988053002c1fa8ac513fa38a4395857505f602dc01490ff1e8a416c3e185e904aa1e5201ec01d00de02cc292803312722f9492f803d00e200ec1ad948e80e300f4035803316fe01bc00e8141000224e4151803100420d3c5f2925f0dea1334367836104c603e44e19352807b02540008033127200c4005802100aa0a8410e81a30afe03e200ec131023e01ac05985290a4a00040198b1101aa37a400e803d00e22f9404a94fd083901c601e801d00de0504010808b011e470410c8033026201ac08f80b30a5203540d0806f0282000405480710162109c0be40a987b64be2045c03d01661494019813100d6047c29480d51bd20004588806f12720d6c165832306f500f600e80b30a4a00cc098806b023e14a406a8de900de24e4164804906b622a4213948e803b00cc098806b023e02cc29480d50c2601bc0a08527085610c400e803d0592052c280931f029900f603780b30a4a37a40008c99034200cc49c82cb04324ec40454031804200cc0378829100a2d1c309803d01660004292852900d6050408f813101aa06846f48105006210ac2188c99003a099c10c8501038e022a018c02100de2d1c4028613007a000401980b30a520504082852500d6047c09880d51bd23cc4018801d01520afc82488cc820b19ac0a58120815301bc40288290282099c18c862f238100c605985251bd23dec01988050a5224e41da86131e6200045a3974b1152326402b8049011e0c643178e29006215fc24c8104807b0084037803d168e299c130880511ce0314999975d076a01a411d8a8c807b01bc0a0806b004200cc7cb88050c262d1c69783cd007a075458880a926e100f63d68057100a34bc0f481951052075c13f8685052a5b9401c8506804304ac092803700d60114019806f069e35cc09982c5266603f499d84412eba23fcb5e80cd0a4a149c6f492cb004205b410c9499007a2a341d783ab21ba46bc1d883250016070c3e881b1209642fc86090b70af2348a0b6c44105b6145a010c04502564b2c01b803301fa033403582c511fe01bcbae8125069e05b4168831b0e0a0084265850082db01bc54690dd1e5608e20a6c3db1ea2062c6fa80e4826701ac0998a65008a0754b63822f040a01ac53283d6826701ac532806f008a00cc6b9812b024a00dc1a7821905a2356c18280bb0e0a00841eb933e804300cc26483db1ea20c24010835317ee407a090c14d1ab600c2054c70717ca49f40a6406f826e02a4037823f00ae0b4401f927a80df095c099806b024201bc24d812d01521dec1eb83dd02da1f9c01383952a8a1e942804257893e126c096813701520de41eb83dd072a06ec0b195df15860a9411dc675011d038636e816481530e640db813706ea04b424f806f024201ac099816701ca081411f80a904960ad41b280e311fa143a054c2050476038402b82d1007e141c05440e1855e038420882568477135cb61823b2b690e660db813706ea0de4b1083c7093e01bc0b38205079a) (ReplayFast.packedGroup 6 0x23c1578276811f28bc58783d5028a2cbc701408981b2554404481f921ce439483c8acb209d022680a8ffd1fee2b2c80b405180b2012c07980fb025204740978089025a01141eb837f0136148c474978d00a24c6c1694089825e020602c849f062604b40258035008a0754044808102aa0902044c059093e0742040c04500960754198803500b20dcc017812d090200dc079849b093e4a3c0cd82972b6a36a403cc1bb03b2058c11282c7050201e41578d1304ed01e606c8af51e6e414487482e924c901ae0ce82df042d016601b806b00ae0164014814b0a0e14049a6817280d70164014811709f9016602c812f009600dc09480fb01e636a4283850106361c2400a829b07fa0c3c51f8bb480b31334025848100ae010c02c814b015a0e2202cc4cd090200dc2808b9305724a92025c04b0112020401b91ed00b201ac2b3856f0ac601e40c7834680f312841a081728097022404081a100f200dc8f682c500b2126c24f83d707d2012c1ca978d2e0e08648ff91af02b5022604081a100f200dc8f682c500b2022424d8fd707d21fbc1a64089810200dc162805901120fa43f79660811302040d080371fae01e2040c129006e1b5203cc037025e01cc24d849f07ba5afc072800309020ce40b3864f0c4e06dc15a807905a207340df947480f31914070407387ba03c202cc12d00b24b741bf405980b204a4097803723da00d402286d51ae608446f4809126110166096812f0006016403992dd046a0a34129808280e70164039823280b3011402c407382ba08846ee864a80b34b7402c812f025a00dc965805705a2356c44b8bf100e6293a02cd2dd025a04bc10c92cb006e00d403c82d7291a0684066805880f3000c050889d00e7402c0d8406b831e54ca032c27d000500a6032806b069e00a402b800900e60adc24a8389081a102c0f8817301e213549a6807880fb000c07c809529461452014c07300660204001807d00ca01ac01481f1285a102c005408180fa01940358029069e05746d482c31d6201740f881b9081603a4428800a80fb0d3c151897f00d601cc15a800300fa0a8c1a784a1010209cc8e6408180d60abc18f407d80d601cc1578033115a0c7a039c34f047901961a78037034a00cc235405b831248f2004c0430012016c005848f0906005403280ae80b71044021805b0326120c142405b8012010c02d831500cb0b34138405b891e0a12021c009029606a402d81bf00862924289880d100609c410a8065082205d404780c680cb09c402d8215035206fc0218a490a2620344018097011e040202dc00901d60292000c0010005010e13880a304bd0026052808104e2010c09e8103037a1cb4004811300b60ad40058491201a1394313881100ca210c057867f066e1934609405b80860024089810304be09c405280030016124480688110ffa028c080805b021e1ae4039405b80b61a14057900d101a384c0448097283a2392004c04304be040c13880a500120a8c07b4009801604f40de84911dce025ca49881110860024039c0a9015d010e040841104be06342bf807d00860a14248942d0c4e0824340884110723b9c0ba8851036600dc98183c90d6a0b9c460404384e201cc021835a80e7000c03e8081082206342bf873104e2029402d82bb03260074142873f1b86082442380570f8201ca03ec411031a097c13880a501020ad4279800300b6064c1428057269a0c8403e40a9ac6e015a052c0a508220452052c315081604f2047d357070a0e42045c0330705022620b84870ff2200cad18e11065e0e141f5408182fe10441fd407b82b615b2039c4e504e2097c1f79637269a0e1413d832880e300cc74140298cd600a2031c1c500c501ae205840d01fd01a68c4837f0701018e0628002809f4e84a37930f03e5012e1f482288013193c243929c80070024125824f03d6012c0278151001601a40a984e5201a000c406849b13c25a14b4e880300c60e141a440698016013c0a8804b0cd604d40de803f00d20c749a180ce800704440058491026a058480688110ffa1ae43298063065e0e4cb4b8a9b09ea000a034cee70495013e005804b03d6093c125805b009e054c01f80370382088c3a99303019e11a40a7405b8936581a027c1610096002c24881eb049e092c09a8111009e018c1c996970006011e02384f5172d013e025864f0016403440688030f2e20443fe84e5092204d41ff824903d6136c96c8e11082e1bfc1c2883d08ce0fbc0c8820d0285012e034804f00d2012c034814b019e07ac127800b267a1f2c4098135037a524c24182cd0221013e6ad822280970c2c0a580cf05de05a40528152808f0e4c5838e7b09ea52dc0ab83b7289900f600e80d88013104422a800900d200f40a5844c807b00f40af824f001201a412581eb0726011cb4981a72691011e01e815f049607ac1c984e3088a120c02386cf112a49ea023c223254a0b8cb4b8450807b093c0048069094613640f582cd088a120c709825b06d2029415182c90582067a004c24b0822011c0048ee7089900260048047082211543358037055100260258385008e0584208803d02be1154126824b0cd63b9c322844d29c6013c06f8d85001248da027c6b3099e1b7c22188550f8212aa025c3d70495011e2088455007a057c2678491049207ac126824f04b640340dc8811101a)))) (q (q (ReplayFast.packedGroup 6 0xb40a586cf000a005418c802101be046c91c9225279a2f94a518529253e11ec01d80db19b23b74021828b0afe0b945f7404381263b6caf790648077052c0d8813b05050086011800104a20afc3eb802d0296001418c83170fe6496c9b39279011a00c406d80350076006c036802101e100ee0a58cd9181500d60a58c308063052c018402d80460b24000800500460944039803500961914016974f07162fc40d8403580461be40118001000a0c5c12882bf0076489401a852904de0d9c07e829317e2034201dc2bf06660054128925b26ce00ec04681b10bda4d4a01dc2f106e1008e011800500020a8c0d28015007605ec004833301ae1204a6582788077008c0d28005000200dc004803b03620bb4199875301e100b6322835680470004128802300964fec00280430046049c0008251058a037c002802d247200d402286d500ae0b2c5f28052805b09448d882a3116e09ac3d380090f8e028a011c0050002008c0148049058200b424e869b1ff23f2a016d36709820cfc0164023800a0004151802300870b040484023801206fc00a82510046496c2408279007606c44f28a5a804709440119279014200c201dc23d014e0052016d18905ed008e00a91b10362029c11e40058066008c01f800480470e0c0008251000a012c0218184800b029418c8383000a0d3c0008251093e018401687dd0a9a51e400f80990432008c14786cf287201b401d890907ae0b940bb8411013900ee01d9350805b00041c180a500c209440258005015e0be42cd821f005a0bc4047809500a902960008383000a015ca4c825113a2012c091849f06fe029417c81b50376166c0d740bb835a06ea046c0d327b901b67a9835d00d900b6b5e834f000201040d88f0326a20dbc78a81f9004a0234a7881cf0b5a00b481287d10af2187a057c0f9015e08dc33c82652ca602e60fc8e5e815f01040fc9655204902b6004825105da0bac0ee847d2932100453a40ab85ba1c4417b4005800a0e0c0f280438546010a01dcf391cfa4712002c1e5007600041c1849f001209440258481054602ac076801f000a11fc2088198800b45e4002821a8157094437a80f929aa113c9098ca50015029e2bf8344814b4df40558322804f240c34180271a662d32002ca9f000901de0e88097044101b603b806c81470c34a7781ca813f015c01480ac813700cc18340478622023c072834305fa3b9c023821f19020a22040c219002d018610c805a80bf036405c82f280b700fc02f805b0102005c6ad83f5007e06e40bf841102fe1cc42e58301045a0cd4212865100c22034a03881907821acc5c98118810305fc39880170b9600fc0e48301057e02046ad819706360fd4383963b271a304c02f81b9013608b419a83c1087203d435a864f258d020615f80a880b70b4415f82a32c8a0a441fa873b002e05fc2e5803f0602026c20184250372194402d80611022203442188190d5e1bbc170861b0922465a02dc4cd09aa016a030c859043900663a7804b06c9005e00b80190812039a00cc407002f015c051803f002e0a8c02482c30052000c00c8081025604bc1c18b25141202bca1680608103015c00b82c300060124151803f0146018404080bb01c60014172801f014e0372010c6f905864edc0148319039200fc0198099003e153461887f30e2213d41c1833b0042027ca6f408180c2015c00b82c300060afc040880523d605c460540818146005c09b80610032015c1618003009200a418c82bf039200fc05287d70b36239c07c80af0936020429785290606081c93d40af964a15fc00a408188564a0c2dc8e7b24f6160200cc057002e0b0c0018319057e012401f80a5005e11940e88019025e126c030932f033624e41eb83dd2e9e145400984bd078500660198017009207440178057039200649b387f31102018200cc01700ae0b0c96e401780ae07240528019015e356c0ae808100660d649058017072e26f2040c05703920c6c38280191ab607440ae80a500de020445680b6810302041ee40b7805e018c97d881f05ba1c72057c019005e015c0e480a9015e012c03180330272495c6ad81d0815f00cc00c92dd027d00660578019016e015c045897e816f015c6ad80bd0902000c02b82d1007e028c01480b6817b012c02b82d10392028c037949d103e0184031853f23d62e9205bcb09164a2c9c50482a724e90066019801900ae0b4401f80a50146074c72480b71c2a12c44658aa9017614047358a11122e07ec81740bb818210441d640b7a47209cc04480711cae02d42d68da12342209491980b39d0a07ec0fa90408033015c0e4831b0e121c143918d5b005202bc168803f014a028ca0581ed03de14fc007801924a2207c02893a101620a6c17f40b1999609cc98d8225048a1b74042899e815f015c0e4810b01520c6c383829d006609cc45640a9815200cc45640a9809647cc26b803f0579029e40d8b0e814b029c208834a814710d404dc41102fd025e0198097093e0df204bc04d13f600bc1b992d11ab6013401992dd25d6015c8c48f08809b00cc02640918702015a047c00b08220aca028c051009603ec079933f1b52015c454855b23320fbc1024043899a12041c48042810b021419682af017e10440f040858902023c1748087055e02142088226810f021c208822a811f06e4289880d0f2e) (q (ReplayFast.packedGroup 5 0x40140fd8e74807b0ec41aa81588007006400281c906361c2438287070e46020402d95bd004e0094015803b007a00c402983e3009e14bc928928f00a2000c143815903f60d4201ec019010200140e4831b0e0e56f4013803b0062014c1f1804f0a5e494494780510dba41ec0474027803200fc00e8027003202040028093039204fc40f84b105a204e419e810700c6375403786c505b9009e0198019010200146ad81c9027e207c01d95ab0086016c18d804f02121c8c382802d004e392402b88cb00ea01846b881ff007a02d4042891709d6141a01ec34f007a0d94aa897ab2bca05ac47090d280c3006400281c906361c14040805b2b56207c02780270086042402b8e49027e00ec03082f9174a5af4005821f011e025420880b505d209b204ac34f007a0d94bd39550809b018421795ea8033006424f801b0d5248e400c801b0099005e056801680b7082c02d409384a2082c0544003841602c4001406b80d6005a042c20b0109012e128804a8123027c001408d84a20412045c017224a000a03fc251071901f612889f080f73fe400b406f84a21b4a036c321000501a612892dc80c309fc00140579c66000a02ac2512f8d014e9378002809f082c29f4049ad02000a022c25108f9010e70a8002807736a40014039842e005a01ac275000500c61398002805b0754001402b81e6000a013c1d30005009607d800280470944123401f9e520094794904b036242fc9988da10a7a510a00cc019003e0084001401f8036022c0378183090200640ea8057224a008c08e8051008a09f42ad86f5003e286cb63807f29cd007e0048a25273e4b8c00f80691ad5008e00d808b00de015c892800903aa060c2408019103e008c17b888301560f2c512939f25c6240c00f4023811601bc00d881f00ae44940e981d5030600641098e1f0642042c0f383870d0a14e40118027003e062c01c96bf1ac630f2013c0b5036d008e0f3829500c6009c027401f8012078c29a4019803e000c00d801d0306002402b808b0902012c00c80bb151e008c015854d04b9008e005821f05d645ba00fc01b0116007c91c80510dba1bd41ee8164803f006c00e81830116126c240825100ae4494004962106fe00b430d801f04ea00c417b94992596240c011403184ea0754109918900f6042c013c027065500b6031802b05f208740d1800b0afe4342015c06305f2577a011c02b021a058a010c1470011006e019801b00460b24014401b804600fc000825100460afc3eb802d06320014010804b006a00c401d801b07ae03c201dc2bf0296094404a94a300fa08dc02a80db071602e47ba40218046000412882bf0fae) (ReplayFast.packedGroup 4 0x140a58183262e01b4018803514fa012424e804c801700040198029064e00140a58003030614d47f48b930c26001e28096eb00f60db2002d54d0106127403d40038066006c0008465064e05e4b70936700d500060198003005e001c00080690005000600280030002025c0d58077000e00fc0e482d100560094ade831b25061c14384802d062600c41b58b0b2636158c00584812b6a01e2005c097060d001e000800300ee00140008003039222b418d8705016d001600e80030002025c189800500d2066c19384b1007100160008003012e0c4c0cd82f7064e022a000c0051ab6000cb7080012db6001c0cd80130136000c240800503a2019c1518573069e00fc24d840525060f0c0dd81a3078a039400583df24f61b3ca518411008d001601980032dc2000c006800300025b6c009800f000a001c03388bd0d4219ac160936724b63e04055835b011a008c03f8041168e302c2a2836308b226f2002c00100060d3ca9881ab03a200141b983130a965b6c0cd91ab0022004c193835b05ee3f4c0d0927917260b7400b8dbb0a020c2452990ea800b4d9c189819b05ed000e0138037006600646ad8003004e012c1c14003804e019400c8005004e072401d808100b60c6c38387090006459c018803d011202d405980711cae1b64565808703b6))) (q (ReplayFast.packedGroup 3 0x17402240119ab60c9c003803300060004045806b046a01ec24e95ec801f00cc06c800905da3ca485f91192095002e019926301b1001e01980030002060c003800d001e00a401082d10102024c0058055056a0e3a007cd5b00120ac411e400d8a9600bc11082df2db601a46c1806300263752003c03300060004003809112fe2a0c02c8072801702d411e4007800e00cc00181830002356c0a58009064e022c035823d06660aac05a959100da0ae2003c001006600a46ad83270006022c03580050012052c0c1800b055600340078b930c260c24003400f97520bbc1718a22801b000401980291ab60c9c001808b00d6) (q (ReplayFast.packedGroup 2 0xc003800905a225fc1998a832472016436e400980020014014801502ba000c00383270012029c8728f330016413a004c0010479001601980030306001c06c80010296356c0048327000a0054199800f011601ac00f82ef00be077a002cd5b064e00240a580330006060c00380d900020044006800500fa) (ReplayFast.packedGroup 0 0x1401480010066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38971 : (runProg 6 (evenMask 217) (s38971,get4 s38971 0) p38971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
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
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h40 h48 h76 h82 h84 h86 h88 h98 h104 h106
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,Z7324,(R u1 Z3 1)⟩,⟨(R Z995 u24 24),(R Z5068 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z2040 40),(R Z5691 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2929 49),(R Z6532 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4152,(R Z7584 u94 94),(R (R Z244 u70 70) u85 85)⟩,⟨Z1341,Z5185,Z1341,Z1341⟩,⟨Z2242,Z5791,Z2242,Z2242⟩,⟨Z3095,Z6776,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z525 15),(R Z4652 u106 106),(R Z7723 u94 94),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5311 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6018,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R Z6920 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4829,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1868 u98 98),Z5558,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2666,Z6272,Z2666,Z2666⟩,⟨Z3500,Z7067,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3793,(R Z7350 u94 94),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 Z1218 88),Z5114,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2104 u33 33),Z5723,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2976,Z6660,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z331 79),Z4340,Z7622,(R u79 Z331 79)⟩,⟨Z1393,(R Z5236 u84 84),Z1393,Z1393⟩,⟨(R (R Z2289 u106 106) u112 112),Z5816,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3117,(R Z6816 u118 118),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z600 76),Z4753,Z7790,(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5466 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R (R Z6058 u70 70) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z6966 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4851,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1912,Z5588,Z1912,Z1912⟩,⟨(R Z2697 u84 84),(R Z6316 u85 85),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3560,Z7102,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3859,Z7396,(R u1 Z102 1)⟩,⟨Z1268,Z5138,Z1268,Z1268⟩,⟨(R u34 Z2144 34),Z5746,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3012 u106 106),Z6708,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4448,(R Z7642 u94 94),(R u1 Z408 1)⟩,⟨(R u76 Z1430 76),(R Z5259 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2341,(R Z5850 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3154 127),(R (R Z6837 u94 94) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4772 u84 84),(R Z7817 u118 118),(R u76 Z616 76)⟩,⟨Z1808,Z5512,Z1808,Z1808⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6106,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3299 127),(R (R Z6989 u70 70) u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4870,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1934,Z5616,Z1934,Z1934⟩,⟨(R Z2777 u22 22),Z6428,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3613,(R Z7123 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,Z3886,(R Z7462 u85 85),Z164⟩,⟨Z1301,(R Z5158 u106 106),Z1301,Z1301⟩,⟨Z2204,Z5767,Z2204,Z2204⟩,⟨(R u127 Z3057 127),Z6736,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z477,Z4580,(R Z7683 u118 118),Z477⟩,⟨Z1503,(R (R Z5278 u84 84) u106 106),Z1503,Z1503⟩,⟨(R u48 Z2359 48),Z5968,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3200,Z6878,Z3200,Z3200⟩⟩,⟨⟨Z671,Z4810,(R Z7851 u118 118),Z671⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨(R u113 Z2622 113),Z6158,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,(R Z7027 u70 70),Z3375,Z3375⟩⟩,⟨⟨Z937,Z4889,Z937,Z937⟩,⟨(R u40 Z1978 40),Z5657,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2850 127),Z6480,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3647,Z7162,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3745,Z7331,(R u1 Z9 1)⟩,⟨(R Z1048 u22 22),Z5092,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5706,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u113 Z2943 113),Z6588,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z262,Z4168,Z7597,Z262⟩,⟨Z1366,Z5192,Z1366,Z1366⟩,⟨(R u48 Z2247 48),(R Z5797 u106 106),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3100,(R (R Z6782 u85 85) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4668 u106 106),(R Z7727 u94 94),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5433,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6026,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6929 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4835,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,(R Z5566 u106 106),Z1885,Z1885⟩,⟨Z2670,Z6284,Z2670,Z2670⟩,⟨Z3514,(R Z7074 u85 85),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3814,Z7367,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u88 Z1228 88),Z5118,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2128,Z5727,Z2128,Z2128⟩,⟨Z2984,Z6676,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z341 79),Z4384,Z7627,(R u79 Z341 79)⟩,⟨Z1398,(R (R Z5240 u84 84) u106 106),Z1398,Z1398⟩,⟨Z2303,(R Z5821 u106 106),Z2303,Z2303⟩,⟨Z3121,Z6821,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z604 76),Z4757,Z7795,(R u76 Z604 76)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5474 u106 106),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2527 113),(R Z6078 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R (R Z6971 u70 70) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4856,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1919,Z5597,Z1919,Z1919⟩,⟨(R u49 Z2705 49),(R Z6332 u85 85),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3572,Z7106,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R Z7422 u85 85),(R u65 Z116 65)⟩,⟨(R Z1283 u81 81),Z5143,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u34 Z2150 34),Z5753,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R Z3016 u106 106),(R Z6715 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4484,Z7662,(R u1 Z426 1)⟩,⟨(R u76 Z1439 76),(R Z5265 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2345,Z5866,Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6853,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4776 u84 84),Z7837,(R u15 Z622 15)⟩,⟨Z1814,Z5521,Z1814,Z1814⟩,⟨(R u113 Z2569 113),Z6118,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3319,(R Z7006 u70 70),Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4875,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z1940 40),Z5626,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2814 63),Z6440,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3617,(R Z7127 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z174,Z3992,(R Z7482 u85 85),Z174⟩,⟨(R Z1313 u18 18),Z5163,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2214 u47 47),(R Z5772 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3068,Z6743,Z3068,Z3068⟩⟩,⟨⟨(R Z482 u12 12),(R Z4596 u106 106),(R Z7687 u118 118),(R Z482 u12 12)⟩,⟨Z1510,(R (R Z5285 u84 84) u106 106),Z1510,Z1510⟩,⟨(R u48 Z2363 48),Z5980,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3209,Z6882,Z3209,Z3209⟩⟩,⟨⟨Z686,Z4816,Z686,Z686⟩,⟨(R u34 Z1832 34),Z5542,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2633 113),(R Z6164 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,(R Z7031 u70 70),Z3412,Z3412⟩⟩,⟨⟨Z961,Z4896,Z961,Z961⟩,⟨Z2016,Z5663,Z2016,Z2016⟩,⟨Z2860,Z6490,Z2860,Z2860⟩,⟨Z3686,Z7166,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7339,(R u65 Z20 65)⟩,⟨(R u88 Z1161 88),Z5101,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5710 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u113 Z2953 113),Z6608,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4216 u84 84),Z7604,(R Z271 u22 22)⟩,⟨Z1375,(R Z5224 u84 84),Z1375,Z1375⟩,⟨(R u48 Z2254 48),Z5802,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3108,(R (R Z6791 u85 85) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),Z4688,(R Z7731 u94 94),(R u79 Z551 79)⟩,⟨Z1629,Z5453,Z1629,Z1629⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6038 u70 70),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3254 127),(R (R Z6934 u70 70) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4839,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1896 u33 33),Z5574,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2681,Z6292,Z2681,Z2681⟩,⟨Z3522,(R Z7079 u85 85),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R Z7375 u118 118),(R u65 Z63 65)⟩,⟨Z1256,Z5126,Z1256,Z1256⟩,⟨(R Z2134 u106 106),(R Z5732 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2990,Z6686,Z2990,Z2990⟩⟩,⟨⟨Z349,Z4404,Z7631,Z349⟩,⟨Z1405,(R Z5247 u84 84),Z1405,Z1405⟩,⟨(R Z2319 u47 47),Z5836,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3126 63),Z6826,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4761 u106 106),(R Z7806 u118 118),(R u76 Z608 76)⟩,⟨Z1783,(R Z5488 u106 106),Z1783,Z1783⟩,⟨(R u113 Z2532 113),(R Z6086 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6978 u70 70),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4860,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1924,(R Z5601 u106 106),Z1924,Z1924⟩,⟨(R u49 Z2719 49),(R (R Z6342 u85 85) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7113,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R Z7433 u85 85),(R u65 Z127 65)⟩,⟨Z1288,Z5148,Z1288,Z1288⟩,⟨(R u34 Z2154 34),Z5758,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R u63 Z3025 63),(R Z6722 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4520,Z7675,(R u65 Z441 65)⟩,⟨Z1470,(R Z5269 u84 84),Z1470,Z1470⟩,⟨(R u48 Z2350 48),Z5890,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3184,Z6869,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z647 79),(R Z4781 u84 84),Z7843,(R u79 Z647 79)⟩,⟨(R u40 (R u34 Z1819 34) 40),Z5529,(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,⟨(R u49 Z2595 49),(R Z6126 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z7012 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4880,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,(R Z5637 u106 106),Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6448,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,Z7146,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4012,(R (R Z7488 u85 85) u118 118),(R u76 Z185 76)⟩,⟨Z1318,Z5169,Z1318,Z1318⟩,⟨Z2224,Z5778,Z2224,Z2224⟩,⟨Z3083,Z6747,Z3083,Z3083⟩⟩,⟨⟨(R u76 Z486 76),Z4612,(R Z7707 u94 94),(R u76 Z486 76)⟩,⟨Z1519,(R (R Z5295 u84 84) u106 106),Z1519,Z1519⟩,⟨Z2368,(R Z5988 u94 94),Z2368,Z2368⟩,⟨(R Z3226 u94 94),(R Z6889 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z691,Z4820,Z691,Z691⟩,⟨(R u40 Z1837 40),Z5546,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2645,Z6242,Z2645,Z2645⟩,⟨Z3420,(R Z7035 u70 70),Z3420,Z3420⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5059 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z2028 u104 104),Z5671,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2892 88),(R Z6512 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3704,(R Z7170 u118 118),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R Z7344 u94 94),(R u65 Z25 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5106,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2086,Z5716,Z2086,Z2086⟩,⟨Z2961,(R Z6624 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R Z4241 u84 84),(R Z7610 u118 118),(R u15 Z309 15)⟩,⟨Z1388,(R Z5232 u84 84),Z1388,Z1388⟩,⟨Z2276,Z5809,Z2276,Z2276⟩,⟨Z3112,Z6809,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z593 76),Z4724,Z7783,(R u76 Z593 76)⟩,⟨(R u88 Z1650 88),Z5462,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2511 49),(R Z6050 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R (R Z6945 u70 70) u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4847,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1905,Z5584,Z1905,Z1905⟩,⟨Z2690,(R Z6304 u85 85),Z2690,Z2690⟩,⟨Z3540,(R Z7096 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,Z7391,(R u1 Z89 1)⟩,⟨Z1262,(R Z5131 u106 106),Z1262,Z1262⟩,⟨Z2140,(R Z5737 u106 106),Z2140,Z2140⟩,⟨Z3002,Z6700,Z3002,Z3002⟩⟩,⟨⟨(R u40 Z366 40),Z4432,(R Z7638 u94 94),(R u40 Z366 40)⟩,⟨Z1421,(R Z5255 u84 84),Z1421,Z1421⟩,⟨Z2329,(R Z5842 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R Z6833 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z612 76),Z4767,Z7811,(R u76 Z612 76)⟩,⟨Z1797,(R Z5493 u106 106),Z1797,Z1797⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6094 u70 70) u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3292 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4866,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u34 Z1930 34),Z5608,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨Z2755,Z6402,Z2755,Z2755⟩,⟨Z3595,Z7117,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z139,Z3880,(R (R (R Z7442 u85 85) u94 94) u118 118),Z139⟩,⟨Z1294,Z5154,Z1294,Z1294⟩,⟨Z2189,Z5762,Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R (R Z6729 u70 70) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4560,Z7679,(R u65 Z450 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5274 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2354,(R Z5956 u70 70),Z2354,Z2354⟩,⟨Z3195,Z6874,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),Z4803,Z7847,(R u79 Z658 79)⟩,⟨(R u40 Z1823 40),Z5533,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2606 49),Z6148,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3355,(R Z7022 u70 70),Z3355,Z3355⟩⟩,⟨⟨Z917,(R Z4884 u106 106),Z917,Z917⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5653,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2841 127),Z6470,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3639,Z7158,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4028,Z7575,(R u1 Z201 1)⟩,⟨(R u82 Z1328 82),(R Z5175 u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2237,Z5786,Z2237,Z2237⟩,⟨Z3091,(R Z6768 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z497 76),Z4628,(R Z7719 u94 94),(R u76 Z497 76)⟩,⟨(R Z1526 u22 22),(R Z5301 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2384,Z6006,Z2384,Z2384⟩,⟨(R u63 Z3232 63),(R Z6896 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z697,Z4825,Z697,Z697⟩,⟨Z1864,(R Z5552 u106 106),Z1864,Z1864⟩,⟨Z2654,(R Z6250 u94 94),Z2654,Z2654⟩,⟨Z3460,Z7062,Z3460,Z3460⟩⟩,⟨⟨Z980,(R Z5063 u84 84),Z980,Z980⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5679,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u49 Z2920 49),(R Z6524 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3716,(R (R Z7296 u85 85) u94 94),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,Z7328,(R u1 Z4 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5070 u84 84),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5692 u106 106),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u49 Z2930 49),Z6572,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z249,Z4156,(R Z7585 u94 94),Z249⟩,⟨Z1343,Z5186,Z1343,Z1343⟩,⟨(R u48 Z2243 48),Z5793,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3096,(R Z6777 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z530 15),(R Z4656 u106 106),(R Z7724 u94 94),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5312 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2398 u112 112),Z6020,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6921 u70 70) u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4831 u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5559 u106 106),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2667,Z6276,Z2667,Z2667⟩,⟨Z3508,(R Z7070 u85 85),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z35,Z3794,(R (R Z7351 u94 94) u118 118),Z35⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5115,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2107 u33 33),Z5724,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2977,Z6664,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z334 79),(R Z4344 u106 106),Z7623,(R u79 Z334 79)⟩,⟨Z1394,(R Z5237 u84 84),Z1394,Z1394⟩,⟨Z2295,(R Z5817 u106 106),Z2295,Z2295⟩,⟨Z3118,Z6817,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z601 76),Z4754,Z7791,(R u76 Z601 76)⟩,⟨(R u34 Z1723 34),Z5470,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z6060 u70 70) u94 94),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3264,(R Z6968 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),(R Z4852 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1913,Z5589,Z1913,Z1913⟩,⟨(R Z2698 u84 84),(R Z6320 u85 85),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3561,Z7103,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R Z7397 u118 118),(R u1 Z103 1)⟩,⟨Z1271,Z5139,Z1271,Z1271⟩,⟨(R u34 Z2145 34),Z5750,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3013,(R Z6710 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z414 1),Z4460,Z7654,(R u1 Z414 1)⟩,⟨(R u76 Z1432 76),(R Z5260 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2342,(R Z5851 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R Z6838 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4773 u84 84),Z7833,(R u76 Z617 76)⟩,⟨Z1809,(R Z5514 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2546 49),Z6108,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u112 112),(R (R (R Z6990 u70 70) u94 94) u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z786 79),Z4871,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u34 Z1935 34) 40),(R Z5618 u106 106),(R u40 (R u34 Z1935 34) 40),(R u40 (R u34 Z1935 34) 40)⟩,⟨(R Z2778 u22 22),Z6430,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3614,(R Z7124 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3938,(R Z7478 u85 85),(R Z165 u12 12)⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨(R Z2210 u47 47),(R Z5768 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3061 127),(R Z6737 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z478,Z4588,Z7684,Z478⟩,⟨Z1504,(R Z5282 u84 84),Z1504,Z1504⟩,⟨(R u48 Z2360 48),(R Z5970 u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3201,(R Z6879 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z676,Z4811,(R Z7852 u118 118),Z676⟩,⟨(R u40 (R u34 Z1829 34) 40),Z5539,(R u40 (R u34 Z1829 34) 40),(R u40 (R u34 Z1829 34) 40)⟩,⟨(R u113 Z2623 113),Z6160,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,(R Z7028 u70 70),Z3376,Z3376⟩⟩,⟨⟨Z940,Z4891,Z940,Z940⟩,⟨(R u40 Z1983 40),Z5660,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z2852 127),Z6482,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3661,Z7163,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z7332 u94 94),(R u1 Z12 1)⟩,⟨Z1129,(R Z5095 u106 106),Z1129,Z1129⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5707,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u113 Z2946 113),Z6592,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4172,Z7601,(R Z268 u22 22)⟩,⟨Z1369,(R (R Z5215 u84 84) u106 106),Z1369,Z1369⟩,⟨(R u48 Z2248 48),(R Z5799 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,(R Z6784 u85 85),Z3101,Z3101⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4672 u106 106),(R (R Z7728 u94 94) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1606,Z5443,Z1606,Z1606⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6028,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4836,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R Z5569 u106 106),Z1886,Z1886⟩,⟨Z2671,(R Z6286 u118 118),Z2671,Z2671⟩,⟨Z3515,(R Z7076 u85 85),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3816,(R Z7368 u118 118),(R u1 Z40 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5120 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2130 u106 106),Z5729,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2986,Z6680,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),Z4388,(R Z7628 u118 118),(R u79 Z343 79)⟩,⟨Z1399,(R Z5244 u84 84),Z1399,Z1399⟩,⟨(R Z2316 u47 47),Z5825,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3122,Z6823,Z3122,Z3122⟩⟩,⟨⟨(R u76 Z605 76),Z4758,(R Z7796 u118 118),(R u76 Z605 76)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5478,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2528 113),(R Z6080 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R Z6974 u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4857,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1920,Z5598,Z1920,Z1920⟩,⟨(R u49 Z2706 49),(R Z6336 u85 85),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R Z7107 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R (R Z7423 u85 85) u94 94),(R u65 Z117 65)⟩,⟨(R Z1285 u81 81),Z5145,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u34 Z2151 34),(R Z5754 u106 106),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R Z3017 u106 106),(R Z6718 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4492,(R Z7665 u118 118),(R u65 Z434 65)⟩,⟨(R Z1442 u84 84),(R Z5266 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2347,Z5868,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z6854 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4777 u84 84) u106 106),Z7839,(R u15 Z634 15)⟩,⟨Z1815,Z5522,Z1815,Z1815⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6120,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3320,(R (R Z7007 u70 70) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z792 79),(R Z4876 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u34 Z1941 34),Z5630,(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u63 Z2815 63),(R Z6441 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3618,Z7142,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4000,(R Z7485 u85 85),(R u76 Z176 76)⟩,⟨(R Z1314 u18 18),Z5164,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2217,(R Z5773 u106 106),Z2217,Z2217⟩,⟨Z3071,Z6744,Z3071,Z3071⟩⟩,⟨⟨(R Z483 u12 12),Z4600,(R Z7701 u94 94),(R Z483 u12 12)⟩,⟨Z1512,(R Z5289 u84 84),Z1512,Z1512⟩,⟨(R u48 Z2364 48),Z5982,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3215,(R Z6883 u118 118),Z3215,Z3215⟩⟩,⟨⟨Z688,Z4817,Z688,Z688⟩,⟨(R u34 Z1833 34),Z5543,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2634 113),Z6168,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3415,(R (R Z7032 u70 70) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z963,Z4901,Z963,Z963⟩,⟨(R Z2024 u104 104),(R Z5665 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2870,Z6492,Z2870,Z2870⟩,⟨Z3696,Z7167,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,Z7340,(R u65 Z21 65)⟩,⟨(R u88 Z1162 88),Z5103,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2053 40),Z5711,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u113 Z2955 113),Z6612,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4220 u84 84),Z7606,(R Z272 u22 22)⟩,⟨Z1376,(R Z5225 u84 84),Z1376,Z1376⟩,⟨Z2256,Z5804,Z2256,Z2256⟩,⟨Z3109,(R Z6792 u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z555 79),Z4692,(R (R Z7732 u94 94) u118 118),(R u79 Z555 79)⟩,⟨(R Z1630 u24 24),Z5454,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6040 u70 70),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3255 127),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4840,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1899,Z5575,Z1899,Z1899⟩,⟨Z2684,(R Z6298 u85 85),Z2684,Z2684⟩,⟨Z3524,(R (R Z7080 u85 85) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3830,Z7387,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1257,Z5127,Z1257,Z1257⟩,⟨Z2135,(R Z5733 u106 106),Z2135,Z2135⟩,⟨Z2992,Z6688,Z2992,Z2992⟩⟩,⟨⟨Z353,Z4409,(R Z7632 u118 118),Z353⟩,⟨Z1407,(R Z5248 u84 84),Z1407,Z1407⟩,⟨Z2326,(R Z5838 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R Z6827 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4763,Z7807,(R u76 Z609 76)⟩,⟨(R Z1788 u33 33),(R Z5489 u106 106),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2534 113),(R Z6088 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z6979 u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z758,(R Z4861 u106 106),Z758,Z758⟩,⟨(R u40 (R u34 Z1925 34) 40),Z5605,(R u40 (R u34 Z1925 34) 40),(R u40 (R u34 Z1925 34) 40)⟩,⟨(R u113 Z2738 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,Z7114,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R Z7436 u85 85) u94 94),(R u65 Z128 65)⟩,⟨Z1289,Z5149,Z1289,Z1289⟩,⟨Z2155,Z5759,Z2155,Z2155⟩,⟨(R u63 Z3036 63),(R Z6723 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4524,(R Z7676 u118 118),(R u65 Z446 65)⟩,⟨Z1471,(R (R Z5270 u84 84) u106 106),Z1471,Z1471⟩,⟨(R u48 Z2351 48),Z5918,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3188,Z6870,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),(R Z4782 u84 84),(R Z7844 u118 118),(R u79 Z648 79)⟩,⟨(R u34 Z1820 34),Z5530,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u49 Z2596 49),(R Z6128 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,(R Z7013 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z4881,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z5650,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2834 127),(R Z6450 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3633,Z7147,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4016,(R Z7567 u94 94),(R Z190 u84 84)⟩,⟨(R u82 Z1322 82),Z5170,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2229,Z5780,Z2229,Z2229⟩,⟨Z3085,(R Z6764 u85 85),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z488 76),Z4616,(R Z7708 u94 94),(R u76 Z488 76)⟩,⟨(R Z1521 u22 22),(R (R Z5296 u84 84) u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2373,Z5994,Z2373,Z2373⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z6890 u70 70) u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z694,Z4821,Z694,Z694⟩,⟨Z1852,Z5548,Z1852,Z1852⟩,⟨Z2647,Z6244,Z2647,Z2647⟩,⟨Z3452,(R (R Z7036 u70 70) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5060 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2029,(R Z5673 u106 106),Z2029,Z2029⟩,⟨(R u88 Z2903 88),(R Z6514 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3706,Z7171,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R Z7347 u94 94),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5108 u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2089,Z5717,Z2089,Z2089⟩,⟨Z2965,Z6628,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z315 15),(R Z4244 u84 84),Z7618,(R u15 Z315 15)⟩,⟨Z1389,(R Z5233 u84 84),Z1389,Z1389⟩,⟨(R u76 Z2277 76),Z5810,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3113,Z6812,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z594 76),Z4728,Z7786,(R u76 Z594 76)⟩,⟨(R Z1655 u94 94),Z5463,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2513 49),(R Z6052 u70 70),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3259 127),(R Z6959 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4848,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1906,Z5585,Z1906,Z1906⟩,⟨Z2694,(R (R Z6306 u85 85) u94 94),Z2694,Z2694⟩,⟨Z3542,Z7098,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3848,Z7392,(R u1 Z90 1)⟩,⟨Z1264,Z5135,Z1264,Z1264⟩,⟨(R u34 Z2141 34),Z5740,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3004,(R Z6702 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u88 Z385 88),Z4436,(R Z7639 u94 94),(R u88 Z385 88)⟩,⟨(R u76 Z1423 76),(R Z5256 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2330,(R Z5844 u106 106),Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z6834 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4769 u84 84),(R Z7813 u118 118),(R u76 Z613 76)⟩,⟨Z1798,Z5509,Z1798,Z1798⟩,⟨Z2541,(R (R Z6096 u70 70) u118 118),Z2541,Z2541⟩,⟨(R u127 Z3294 127),(R (R Z6986 u70 70) u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4867,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z1931 34),(R Z5610 u106 106),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2774,Z6404,Z2774,Z2774⟩,⟨Z3601,(R Z7119 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R (R Z7443 u85 85) u94 94),Z141⟩,⟨Z1295,Z5155,Z1295,Z1295⟩,⟨Z2191,Z5763,Z2191,Z2191⟩,⟨(R u127 Z3050 127),(R Z6730 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4564 u106 106),(R Z7680 u118 118),(R u65 Z452 65)⟩,⟨(R Z1496 u94 94),(R Z5275 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2355,Z5958,Z2355,Z2355⟩,⟨Z3196,Z6875,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),Z4804,(R Z7848 u118 118),(R u79 Z659 79)⟩,⟨(R u40 Z1824 40),Z5534,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2608 49),Z6150,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3359,(R Z7023 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z922,(R Z4886 u106 106),Z922,Z922⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z5654,(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u127 Z2846 127),Z6472,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3641,Z7159,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4032,Z7577,(R u1 Z213 1)⟩,⟨(R u82 Z1329 82),(R Z5176 u106 106),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2238,Z5787,Z2238,Z2238⟩,⟨Z3092,Z6770,Z3092,Z3092⟩⟩,⟨⟨(R u76 Z499 76),Z4632,(R Z7720 u94 94),(R u76 Z499 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5304 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2394,Z6008,Z2394,Z2394⟩,⟨(R u63 Z3233 63),(R Z6898 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z704,Z4826,Z704,Z704⟩,⟨(R (R Z1865 u98 98) u104 104),Z5553,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2656,(R Z6252 u94 94),Z2656,Z2656⟩,⟨Z3463,Z7063,Z3463,Z3463⟩⟩,⟨⟨Z990,(R Z5064 u84 84),Z990,Z990⟩,⟨(R u40 Z2037 40),(R Z5680 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u49 Z2921 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3718,(R Z7304 u85 85),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,Z7329,(R u1 Z5 1)⟩,⟨(R Z1045 u22 22),(R Z5071 u84 84),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u40 Z2042 40),Z5700,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u49 Z2932 49),Z6580,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z251,Z4160,(R (R Z7586 u94 94) u118 118),Z251⟩,⟨Z1363,Z5190,Z1363,Z1363⟩,⟨Z2244,Z5794,Z2244,Z2244⟩,⟨Z3097,Z6778,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z531 15),(R Z4661 u106 106),(R (R Z7725 u94 94) u118 118),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5428,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2399 u106 106),(R Z6022 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3248 127),(R Z6924 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4832,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1871,Z5563,Z1871,Z1871⟩,⟨Z2668,Z6280,Z2668,Z2668⟩,⟨Z3510,(R (R Z7071 u85 85) u94 94),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R Z7352 u94 94),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5116,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2108 u33 33),(R Z5725 u106 106),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2978,(R Z6668 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),Z4352,(R Z7625 u118 118),(R u79 Z335 79)⟩,⟨Z1395,(R Z5238 u84 84),Z1395,Z1395⟩,⟨Z2300,(R Z5818 u106 106),Z2300,Z2300⟩,⟨Z3119,(R Z6818 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u76 Z602 76),Z4755,Z7793,(R u76 Z602 76)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5471,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2525 113),(R Z6066 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R (R Z6969 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4853,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1917,Z5595,Z1917,Z1917⟩,⟨(R Z2699 u84 84),(R Z6328 u85 85),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3563,Z7104,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R (R Z7412 u85 85) u94 94),(R u1 Z104 1)⟩,⟨Z1277,Z5140,Z1277,Z1277⟩,⟨Z2146,Z5751,Z2146,Z2146⟩,⟨(R Z3014 u106 106),(R Z6712 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z4476,Z7655,(R u1 Z415 1)⟩,⟨Z1433,(R (R Z5261 u84 84) u106 106),Z1433,Z1433⟩,⟨Z2343,(R Z5852 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z6851,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R Z4774 u84 84),(R Z7835 u118 118),Z618⟩,⟨Z1812,Z5518,Z1812,Z1812⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6110 u85 85),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3317,(R (R Z6991 u70 70) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z787 79),Z4873,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 (R u34 Z1936 34) 40),Z5622,(R u40 (R u34 Z1936 34) 40),(R u40 (R u34 Z1936 34) 40)⟩,⟨(R Z2779 u22 22),Z6432,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3615,(R Z7125 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3980,(R Z7480 u85 85),(R Z167 u12 12)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R Z2211 u47 47),(R Z5769 u106 106),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3062 127),Z6739,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4592,(R Z7685 u118 118),(R Z480 u12 12)⟩,⟨Z1506,(R Z5283 u84 84),Z1506,Z1506⟩,⟨(R u48 Z2361 48),(R Z5972 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3202,Z6880,Z3202,Z3202⟩⟩,⟨⟨Z682,Z4814,Z682,Z682⟩,⟨(R u40 (R u34 Z1830 34) 40),Z5540,(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,⟨(R u113 Z2624 113),(R Z6161 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R (R Z7029 u70 70) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z941,Z4892,Z941,Z941⟩,⟨(R Z2003 u47 47),Z5661,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2855,(R Z6486 u118 118),Z2855,Z2855⟩,⟨Z3663,Z7164,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3758,Z7334,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1153 u24 24),Z5099,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5708,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u113 Z2947 113),(R Z6596 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z269,Z4180,Z7602,Z269⟩,⟨Z1370,(R Z5222 u84 84),Z1370,Z1370⟩,⟨Z2250,(R Z5800 u106 106),Z2250,Z2250⟩,⟨Z3105,(R Z6785 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4676,(R Z7729 u94 94),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1627 u24 24),Z5451,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6030 u70 70),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6931 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4837,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u33 33),(R Z5570 u106 106),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2678,(R Z6288 u118 118),Z2678,Z2678⟩,⟨Z3517,(R Z7077 u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3817,Z7369,(R u34 (R u1 Z42 1) 34)⟩,⟨Z1235,Z5124,Z1235,Z1235⟩,⟨(R Z2131 u106 106),Z5730,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2987,(R Z6682 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z344 79),(R Z4396 u106 106),Z7629,(R u79 Z344 79)⟩,⟨Z1401,(R Z5245 u84 84),Z1401,Z1401⟩,⟨(R Z2317 u47 47),Z5826,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3123,Z6824,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z606 76),Z4759,Z7803,(R u76 Z606 76)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5481 u106 106),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2530 113),(R Z6082 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6976 u70 70),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4858,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1922,Z5599,Z1922,Z1922⟩,⟨(R u49 Z2707 49),(R Z6338 u85 85),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3578,Z7109,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R Z7429 u85 85),(R u65 Z118 65)⟩,⟨(R Z1286 u81 81),Z5146,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2152,Z5755,Z2152,Z2152⟩,⟨Z3018,(R Z6719 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4504,Z7673,(R u65 Z437 65)⟩,⟨Z1447,(R Z5267 u84 84),Z1447,Z1447⟩,⟨Z2348,Z5872,Z2348,Z2348⟩,⟨Z3175,Z6855,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4778 u84 84),Z7841,(R u79 Z645 79)⟩,⟨Z1817,Z5523,Z1817,Z1817⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6122,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3321,(R Z7008 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4877,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u34 Z1942 34),(R Z5635 u106 106),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u63 Z2820 63),(R Z6442 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3619,(R Z7143 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4004,(R (R Z7486 u85 85) u118 118),(R u76 Z178 76)⟩,⟨(R u82 Z1316 82),(R Z5165 u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2218,Z5776,Z2218,Z2218⟩,⟨Z3073,Z6745,Z3073,Z3073⟩⟩,⟨⟨Z484,Z4601,(R Z7702 u94 94),Z484⟩,⟨Z1513,(R Z5290 u84 84),Z1513,Z1513⟩,⟨Z2366,(R Z5985 u94 94),Z2366,Z2366⟩,⟨(R Z3224 u118 118),(R (R Z6886 u70 70) u85 85),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z689,Z4818,Z689,Z689⟩,⟨(R u34 Z1834 34),(R Z5544 u106 106),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2635 113),(R Z6234 u85 85),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R Z7033 u70 70),Z3417,Z3417⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4902,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2025 u104 104),Z5669,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2871 40),(R Z6500 u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3697,(R Z7168 u118 118),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7341 u118 118),(R u65 Z23 65)⟩,⟨Z1174,Z5104,Z1174,Z1174⟩,⟨Z2083,Z5714,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6616,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4224 u84 84),Z7607,(R Z273 u22 22)⟩,⟨Z1381,(R Z5226 u84 84),Z1381,Z1381⟩,⟨(R u48 Z2259 48),Z5805,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3110,Z6806,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z556 79),Z4700,Z7775,(R u79 Z556 79)⟩,⟨(R Z1631 u24 24),Z5455,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2509 49),(R (R Z6042 u70 70) u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R (R Z6943 u70 70) u85 85),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4842 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1900,Z5578,Z1900,Z1900⟩,⟨Z2685,(R Z6300 u85 85),Z2685,Z2685⟩,⟨Z3525,(R Z7081 u85 85),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3842,Z7389,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1259,Z5128,Z1259,Z1259⟩,⟨(R u34 Z2138 34),(R Z5735 u106 106),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2995,Z6692,Z2995,Z2995⟩⟩,⟨⟨(R u40 Z357 40),Z4416,(R Z7634 u94 94),(R u40 Z357 40)⟩,⟨Z1409,(R Z5249 u84 84),Z1409,Z1409⟩,⟨Z2327,(R Z5840 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z6828,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z610 76),Z4765,Z7808,(R u76 Z610 76)⟩,⟨(R Z1789 u33 33),(R Z5491 u106 106),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2535 113),(R Z6090 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z6980 u70 70) u118 118),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4863,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1927 40),Z5606,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2743 113),(R Z6346 u85 85),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,Z7115,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R (R Z7440 u85 85) u94 94),(R u65 Z129 65)⟩,⟨Z1291,(R Z5150 u106 106),Z1291,Z1291⟩,⟨(R u34 Z2156 34),Z5760,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u63 Z3037 63),(R Z6727 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4544,Z7677,(R u65 Z447 65)⟩,⟨Z1492,(R Z5271 u84 84),Z1492,Z1492⟩,⟨(R u48 Z2352 48),Z5922,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3190,(R Z6872 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z656 79),(R Z4783 u84 84),Z7845,(R u79 Z656 79)⟩,⟨(R u34 Z1821 34),Z5531,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3352,(R (R Z7014 u70 70) u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z4882,(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5651,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6452 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3635,(R Z7150 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z194,Z4020,Z7573,Z194⟩,⟨(R u82 Z1323 82),Z5171,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2235,Z5781,Z2235,Z2235⟩,⟨Z3086,Z6766,Z3086,Z3086⟩⟩,⟨⟨Z491,Z4620,(R (R Z7710 u94 94) u118 118),Z491⟩,⟨(R Z1522 u22 22),(R (R Z5297 u84 84) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2382,Z5996,Z2382,Z2382⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6893 u70 70),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z695,Z4823,Z695,Z695⟩,⟨Z1853,Z5549,Z1853,Z1853⟩,⟨Z2652,Z6246,Z2652,Z2652⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩,⟨⟨Z978,(R Z5061 u84 84),Z978,Z978⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5677,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6518 u94 94),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3708,(R Z7172 u118 118),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R Z7348 u94 94),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5112,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2095,(R Z5718 u106 106),Z2095,Z2095⟩,⟨Z2966,Z6654,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z320 15),Z4332,Z7619,(R u15 Z320 15)⟩,⟨Z1390,(R Z5234 u84 84),Z1390,Z1390⟩,⟨(R u76 Z2278 76),Z5814,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3114,Z6814,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z595 76),Z4732,Z7788,(R u76 Z595 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6054 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R (R Z6960 u70 70) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4849,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1907,Z5586,Z1907,Z1907⟩,⟨(R Z2695 u84 84),(R (R Z6308 u85 85) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3553,Z7099,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,Z7394,(R u1 Z91 1)⟩,⟨Z1265,Z5136,Z1265,Z1265⟩,⟨Z2142,Z5741,Z2142,Z2142⟩,⟨Z3006,(R Z6704 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4440,(R Z7640 u94 94),(R (R Z401 u70 70) u104 104)⟩,⟨Z1424,(R Z5257 u84 84),Z1424,Z1424⟩,⟨Z2338,(R Z5845 u106 106),Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z6835 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4770 u84 84),Z7814,(R u76 Z614 76)⟩,⟨Z1799,Z5510,Z1799,Z1799⟩,⟨(R u49 Z2542 49),(R Z6098 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3295 127),(R (R Z6987 u70 70) u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4868,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1932,Z5614,Z1932,Z1932⟩,⟨(R Z2775 u22 22),(R Z6408 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3602,(R Z7120 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z160,Z3883,(R Z7458 u85 85),Z160⟩,⟨Z1298,Z5156,Z1298,Z1298⟩,⟨Z2193,Z5765,Z2193,Z2193⟩,⟨(R u127 Z3051 127),(R Z6733 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,Z4568,Z7681,Z455⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5276 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2357,Z5960,Z2357,Z2357⟩,⟨Z3197,(R Z6876 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),(R Z4806 u106 106),(R Z7849 u118 118),(R u79 Z660 79)⟩,⟨(R u40 Z1825 40),(R Z5535 u106 106),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2610 49),Z6152,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3372,(R (R Z7025 u70 70) u118 118),Z3372,Z3372⟩⟩,⟨⟨Z924,(R Z4887 u106 106),Z924,Z924⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),Z5655,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6474,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3642,Z7160,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4040,(R Z7582 u94 94),(R u65 Z233 65)⟩,⟨(R u82 Z1334 82),(R Z5177 u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2240,Z5788,Z2240,Z2240⟩,⟨Z3093,Z6774,Z3093,Z3093⟩⟩,⟨⟨(R Z510 u106 106),Z4640,(R (R Z7721 u94 94) u118 118),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6012,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z6899 u70 70) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,Z4827,Z710,Z710⟩,⟨(R (R Z1866 u98 98) u104 104),Z5556,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2664,Z6260,Z2664,Z2664⟩,⟨Z3465,Z7064,Z3465,Z3465⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R (R Z5066 u84 84) u106 106),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5685,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u49 Z2926 49),(R (R Z6528 u94 94) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3719,Z7320,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3739,(R Z7330 u118 118),(R u1 Z8 1)⟩,⟨(R Z1046 u22 22),(R Z5072 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5705,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u113 Z2940 113),Z6584,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z258,(R Z4164 u106 106),(R Z7587 u94 94),Z258⟩,⟨Z1364,Z5191,Z1364,Z1364⟩,⟨Z2245,(R Z5796 u106 106),Z2245,Z2245⟩,⟨Z3099,(R Z6781 u85 85),Z3099,Z3099⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4664 u106 106),(R Z7726 u94 94),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5429,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6024 u118 118),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),(R Z6928 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4833,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1873,Z5564,Z1873,Z1873⟩,⟨Z2669,Z6282,Z2669,Z2669⟩,⟨Z3512,(R Z7073 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,Z7365,(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5117,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2122,Z5726,Z2122,Z2122⟩,⟨Z2981,Z6672,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z340 79),Z4360,Z7626,(R u79 Z340 79)⟩,⟨Z1396,(R Z5239 u84 84),Z1396,Z1396⟩,⟨Z2302,(R Z5820 u106 106),Z2302,Z2302⟩,⟨Z3120,Z6820,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z603 76),Z4756,(R Z7794 u118 118),(R u76 Z603 76)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5472,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2526 113),(R Z6068 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6970 u70 70),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4854,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1918,Z5596,Z1918,Z1918⟩,⟨Z2700,(R Z6330 u85 85),Z2700,Z2700⟩,⟨Z3566,(R Z7105 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R (R Z7421 u85 85) u118 118),(R u65 Z115 65)⟩,⟨(R Z1282 u81 81),(R Z5141 u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u34 Z2147 34),Z5752,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R Z3015 u106 106),(R Z6713 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4480,Z7657,(R u1 Z424 1)⟩,⟨(R u76 Z1436 76),(R Z5263 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2344,Z5860,Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6852,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4775 u84 84),Z7836,(R u15 Z621 15)⟩,⟨Z1813,Z5519,Z1813,Z1813⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6112 u85 85),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3318,(R Z7004 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4874,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 (R u34 Z1937 34) 40),Z5623,(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,⟨Z2806,Z6438,Z2806,Z2806⟩,⟨Z3616,(R (R Z7126 u94 94) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z3984 u84 84),(R (R Z7481 u85 85) u118 118),(R u76 Z172 76)⟩,⟨(R Z1310 u18 18),Z5162,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2212 u47 47),(R Z5771 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3063 127),Z6742,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4593 u106 106),Z7686,(R Z481 u12 12)⟩,⟨Z1507,(R Z5284 u84 84),Z1507,Z1507⟩,⟨(R u48 Z2362 48),Z5978,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3203,(R Z6881 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z683,Z4815,Z683,Z683⟩,⟨(R u40 (R u34 Z1831 34) 40),Z5541,(R u40 (R u34 Z1831 34) 40),(R u40 (R u34 Z1831 34) 40)⟩,⟨(R u113 Z2632 113),(R Z6162 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R Z7030 u70 70),Z3380,Z3380⟩⟩,⟨⟨Z960,Z4895,Z960,Z960⟩,⟨Z2015,Z5662,Z2015,Z2015⟩,⟨Z2859,(R Z6488 u118 118),Z2859,Z2859⟩,⟨Z3668,(R Z7165 u118 118),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7338,(R u65 Z19 65)⟩,⟨(R Z1154 u24 24),Z5100,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2049 40),Z5709,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u113 Z2952 113),Z6600,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u22 22),Z4188,(R Z7603 u118 118),(R Z270 u22 22)⟩,⟨Z1371,(R Z5223 u84 84),Z1371,Z1371⟩,⟨(R u48 Z2253 48),(R Z5801 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3106,(R Z6790 u85 85),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z550 79),Z4684,(R (R Z7730 u94 94) u118 118),(R u79 Z550 79)⟩,⟨(R Z1628 u24 24),Z5452,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6032 u70 70),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3253 127),(R (R Z6933 u70 70) u85 85),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4838,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u33 33),(R Z5571 u106 106),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2679,Z6290,Z2679,Z2679⟩,⟨Z3521,(R Z7078 u85 85),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3823,Z7372,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1236,Z5125,Z1236,Z1236⟩,⟨(R Z2133 u106 106),Z5731,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2989,(R Z6684 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),Z4400,(R Z7630 u118 118),(R u79 Z346 79)⟩,⟨Z1403,(R Z5246 u84 84),Z1403,Z1403⟩,⟨(R Z2318 u47 47),Z5835,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3124,Z6825,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z607 76),Z4760,Z7804,(R u76 Z607 76)⟩,⟨Z1765,Z5486,Z1765,Z1765⟩,⟨(R u113 Z2531 113),(R Z6084 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6977 u70 70),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4859,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,Z5600,Z1923,Z1923⟩,⟨(R u49 Z2712 49),(R Z6340 u85 85),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3579,Z7112,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R Z7431 u85 85),(R u65 Z126 65)⟩,⟨(R Z1287 u81 81),Z5147,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u34 Z2153 34),Z5756,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u63 Z3024 63),(R (R Z6720 u70 70) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4512,Z7674,(R u65 Z440 65)⟩,⟨Z1452,(R Z5268 u84 84),Z1452,Z1452⟩,⟨(R u48 Z2349 48),Z5882,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3177,(R Z6861 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4779 u84 84),(R Z7842 u118 118),(R u79 Z646 79)⟩,⟨Z1818,(R Z5525 u106 106),Z1818,Z1818⟩,⟨Z2594,Z6124,Z2594,Z2594⟩,⟨Z3322,(R Z7011 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4878,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u34 Z1943 34),(R Z5636 u106 106),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u63 Z2824 63),(R Z6444 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3620,Z7144,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4008,(R Z7487 u85 85),(R u76 Z182 76)⟩,⟨Z1317,Z5166,Z1317,Z1317⟩,⟨Z2223,Z5777,Z2223,Z2223⟩,⟨Z3082,(R Z6746 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R Z485 u12 12),Z4604,(R Z7704 u94 94),(R Z485 u12 12)⟩,⟨Z1516,(R (R Z5292 u84 84) u106 106),Z1516,Z1516⟩,⟨Z2367,(R Z5986 u94 94),Z2367,Z2367⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6888 u70 70),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z690,(R Z4819 u106 106),Z690,Z690⟩,⟨(R u40 Z1835 40),Z5545,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2636 113),(R Z6236 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R (R Z7034 u70 70) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4903,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2027 u104 104),Z5670,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6504 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3703,Z7169,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,Z7342,(R u65 Z24 65)⟩,⟨(R Z1181 u85 85),Z5105,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2084,Z5715,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6620,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4232 u84 84),Z7609,(R u15 Z308 15)⟩,⟨Z1382,(R (R Z5228 u84 84) u106 106),Z1382,Z1382⟩,⟨(R Z2266 u12 12),Z5808,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3111,(R Z6807 u94 94),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z557 79),Z4708,Z7782,(R u79 Z557 79)⟩,⟨(R u88 Z1649 88),(R Z5457 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2510 49),(R (R Z6044 u70 70) u85 85),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z6944 u70 70) u85 85) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4844,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1901,Z5579,Z1901,Z1901⟩,⟨Z2687,(R Z6302 u85 85),Z2687,Z2687⟩,⟨Z3536,Z7095,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3845,(R Z7390 u118 118),Z88⟩,⟨Z1260,Z5129,Z1260,Z1260⟩,⟨Z2139,(R Z5736 u106 106),Z2139,Z2139⟩,⟨Z2998,(R Z6696 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z364,Z4420,(R Z7637 u94 94),Z364⟩,⟨Z1412,(R (R Z5251 u84 84) u106 106),Z1412,Z1412⟩,⟨Z2328,(R Z5841 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3138 63),(R Z6830 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z611 76),Z4766,(R Z7810 u118 118),(R u76 Z611 76)⟩,⟨Z1796,(R Z5492 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2537 113),(R Z6092 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3291 127),(R Z6981 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4865,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u34 Z1929 34),Z5607,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6348 u85 85),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3594,(R Z7116 u118 118),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R (R Z7441 u85 85) u94 94),(R u65 Z130 65)⟩,⟨Z1292,Z5152,Z1292,Z1292⟩,⟨Z2159,(R Z5761 u106 106),Z2159,Z2159⟩,⟨(R u127 Z3045 127),(R Z6728 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4556,Z7678,(R u65 Z449 65)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5272 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2353,(R Z5954 u70 70),Z2353,Z2353⟩,⟨Z3194,Z6873,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),Z4799,(R Z7846 u118 118),(R u79 Z657 79)⟩,⟨(R u34 Z1822 34),Z5532,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u49 Z2598 49),Z6140,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3353,(R Z7015 u70 70),Z3353,Z3353⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4883 u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z5652,(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u127 Z2840 127),Z6460,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3637,Z7151,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4024 u106 106),Z7574,(R u1 Z200 1)⟩,⟨Z1324,(R Z5173 u106 106),Z1324,Z1324⟩,⟨Z2236,Z5782,Z2236,Z2236⟩,⟨Z3087,Z6767,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z496 76),(R Z4624 u106 106),(R Z7718 u94 94),(R u76 Z496 76)⟩,⟨(R Z1525 u22 22),(R Z5300 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2383,Z6000,Z2383,Z2383⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6895 u70 70),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z696,Z4824,Z696,Z696⟩,⟨Z1854,Z5550,Z1854,Z1854⟩,⟨Z2653,Z6248,Z2653,Z2653⟩,⟨Z3458,(R Z7057 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z979,(R Z5062 u84 84),Z979,Z979⟩,⟨(R u40 Z2033 40),Z5678,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2912,(R Z6522 u94 94),Z2912,Z2912⟩,⟨Z3710,(R Z7295 u85 85),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3774,(R Z7349 u94 94),(R u65 Z32 65)⟩,⟨(R u88 Z1217 88),Z5113,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2096,Z5722,Z2096,Z2096⟩,⟨Z2972,Z6656,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z328 79),Z4336,(R Z7621 u118 118),(R u79 Z328 79)⟩,⟨Z1392,(R Z5235 u84 84),Z1392,Z1392⟩,⟨(R u76 Z2288 76),Z5815,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3115,Z6815,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z599 76),(R Z4751 u84 84),(R Z7789 u118 118),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5465,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6056 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z6965 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4850,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,Z5587,Z1911,Z1911⟩,⟨(R Z2696 u84 84),(R Z6314 u85 85),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3557,Z7101,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R Z7395 u118 118),(R u1 Z92 1)⟩,⟨Z1267,Z5137,Z1267,Z1267⟩,⟨Z2143,Z5744,Z2143,Z2143⟩,⟨Z3009,Z6706,Z3009,Z3009⟩⟩,⟨⟨Z406,(R Z4444 u106 106),(R (R Z7641 u94 94) u118 118),Z406⟩,⟨(R u76 Z1426 76),(R Z5258 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2339,(R Z5846 u106 106),Z2339,Z2339⟩,⟨(R u127 Z3153 127),(R Z6836 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4771 u84 84),Z7816,(R u76 Z615 76)⟩,⟨Z1800,Z5511,Z1800,Z1800⟩,⟨(R u49 Z2543 49),(R Z6100 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3297 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4869 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1933,Z5615,Z1933,Z1933⟩,⟨(R Z2776 u22 22),Z6416,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3604,(R Z7122 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3885,(R (R Z7459 u85 85) u118 118),(R Z163 u12 12)⟩,⟨Z1300,Z5157,Z1300,Z1300⟩,⟨Z2197,Z5766,Z2197,Z2197⟩,⟨(R u127 Z3056 127),Z6735,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4572,Z7682,Z459⟩,⟨Z1501,(R Z5277 u84 84),Z1501,Z1501⟩,⟨Z2358,Z5966,Z2358,Z2358⟩,⟨Z3198,Z6877,Z3198,Z3198⟩⟩,⟨⟨Z669,Z4808,Z7850,Z669⟩,⟨Z1826,Z5536,Z1826,Z1826⟩,⟨(R u113 Z2621 113),Z6156,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3373,(R Z7026 u70 70),Z3373,Z3373⟩⟩,⟨⟨Z936,(R Z4888 u106 106),Z936,Z936⟩,⟨Z1977,(R Z5656 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6476,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3644,(R Z7161 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4144,(R Z7583 u94 94),(R u65 Z238 65)⟩,⟨(R Z1337 u94 94),Z5182,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2241,(R Z5789 u106 106),Z2241,Z2241⟩,⟨Z3094,Z6775,Z3094,Z3094⟩⟩,⟨⟨Z512,Z4648,(R Z7722 u94 94),Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5310 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6016,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z6900 u70 70),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4828,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5557,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2665,Z6264,Z2665,Z2665⟩,⟨Z3498,(R Z7066 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z5067 u84 84),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5690 u106 106),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u49 Z2927 49),(R Z6530 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3722,(R Z7321 u94 94),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38971 ok38971)
