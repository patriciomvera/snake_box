import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s15705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109956800512052) (lf 57349) (lf 57349)) (node (lf 1614019) (lf 909820588183601188) (lf 1614019) (lf 1614019)) (lf 8121147495) (lf 102265520603180)) (node (node (lf 1140973575) (lf 81368088805396) (lf 1140973575) (lf 1140973575)) (node (lf 1089990970954113218) (lf 1062942977796407338) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1056889) (lf 119857707090010)) (node (node (lf 14698127515) (lf 1099000919389798492) (lf 14698127515) (lf 14698127515)) (lf 1827031) (lf 3350935) (lf 85765531074584)) (node (node (lf 59927477723179) (lf 801717703512834060) (lf 59927477723179) (lf 59927477723179)) (lf 16040943787) (lf 3391869) (lf 837755300114546716))) (node (node (node (lf 1335435) (lf 102262635135034) (lf 1335435) (lf 1335435)) (node (lf 1646665) (lf 115454224334884) (lf 1646665) (lf 1646665)) (lf 2056315) (lf 119859854393390)) (node (node (lf 5570207763) (lf 14967046180) (lf 5570207763) (lf 5570207763)) (node (lf 12544308438262509879316) (lf 107759119401020) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3178765) (lf 117653515730960)) (node (node (lf 86321998758028) (lf 14495809544) (lf 86321998758028) (lf 86321998758028)) (lf 1876131) (lf 3293515) (lf 3490037784)) (node (node (lf 102266595197074) (lf 9003074034455920082956) (lf 102266595197074) (lf 102266595197074)) (lf 7584211047) (lf 10939187216) (lf 1134992876326748188))) (node (node (node (lf 13221666949) (lf 119854284357716) (lf 13221666949) (lf 13221666949)) (node (lf 14698504331) (lf 1098993765584617508) (lf 14698504331) (lf 14698504331)) (lf 2072701) (lf 107214866432054)) (node (node (lf 46731190542357) (lf 1004423675128807474) (lf 46731190542357) (lf 46731190542357)) (node (lf 1777864) (lf 134148204068924) (lf 1777864) (lf 1777864)) (lf 3408159) (lf 3490021392)) (node (node (lf 2214830105) (lf 134148203708424) (lf 2214830105) (lf 2214830105)) (lf 7315693605) (lf 3318163) (lf 138546787041304)) (node (node (lf 65424633258023) (lf 801722101559345172) (lf 65424633258023) (lf 65424633258023)) (lf 7852679251) (lf 10939170840) (lf 8053506092))) (node (node (node (lf 2885902347) (lf 14965768200) (lf 2885902347) (lf 2885902347)) (node (lf 43435743043599) (lf 134148203708454) (lf 43435743043599) (lf 43435743043599)) (lf 139104597410012) (lf 102265521111098)) (node (node (lf 5838921751) (lf 1004418178912763974) (lf 5838921751) (lf 5838921751)) (node (lf 6241869909) (lf 118760544206918) (lf 6241869909) (lf 6241869909)) (lf 3309867) (lf 5637570576)) (node (node (lf 10847144907794593103878) (lf 882782497342259212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66528037642343) (lf 3342701) (lf 85765531205660)) (node (node (lf 68723570860085) (lf 909808495569223700) (lf 68723570860085) (lf 68723570860085)) (lf 68727329415253) (lf 89620667088924) (lf 138546787024942)))) (node (node (node (node (lf 155655) (lf 113257214492724) (lf 155655) (lf 155655)) (node (lf 1613893) (lf 93465468026916) (lf 1613893) (lf 1613893)) (lf 7986896951) (lf 13087211564)) (node (node (lf 5301985295) (lf 1004413777510744084) (lf 5301985295) (lf 5301985295)) (node (lf 8929206034056095482002) (lf 97863514685490) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3195139) (lf 10939727984)) (node (node (lf 1286173) (lf 118756651139080) (lf 1286173) (lf 1286173)) (lf 193522637176864) (lf 3227973) (lf 85769423388696)) (node (node (lf 59926403915789) (lf 76972793757708) (lf 59926403915789) (lf 59926403915789)) (lf 68727060930667) (lf 3383707) (lf 900805695434719260))) (node (node (node (lf 7158066364012550996100) (lf 981894675970031688) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57729259970569) (lf 129749620326436) (lf 57729259970569) (lf 57729259970569)) (lf 8255332411) (lf 138549404860462)) (node (node (lf 10134659219) (lf 122608700391462) (lf 10134659219) (lf 10134659219)) (node (lf 1540295949585891398) (lf 111057654333500) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 3375377) (lf 138546786795536)) (node (node (lf 120956816359564) (lf 1062942977795899400) (lf 120956816359564) (lf 120956816359564)) (lf 1990891) (lf 3539279) (lf 102258474123288)) (node (node (lf 33538661834789) (lf 81367887282196) (lf 33538661834789) (lf 33538661834789)) (lf 7449960495) (lf 119857706909712) (lf 8053440556))) (node (node (node (lf 4764803079) (lf 138546787516500) (lf 4764803079) (lf 4764803079)) (node (lf 1941707) (lf 134154915053604) (lf 1941707) (lf 1941707)) (lf 68727329235005) (lf 117660831105078)) (node (node (lf 85771907383428) (lf 14967046204) (lf 85771907383428) (lf 85771907383428)) (node (lf 67626206978123) (lf 7748542345840383574084) (lf 67626206978123) (lf 67626206978123)) (lf 3522847) (lf 119852807585808)) (node (node (lf 270361) (lf 14496366600) (lf 270361) (lf 270361)) (lf 16443613413) (lf 3473761) (lf 109958679560216)) (node (node (lf 32439015923739) (lf 8707664924895688933396) (lf 32439015923739) (lf 32439015923739)) (lf 7718199347) (lf 102265520603160) (lf 119852807913516))) (node (node (node (lf 11476770955) (lf 122609640030216) (lf 11476770955) (lf 11476770955)) (node (lf 13893165199) (lf 882798990016872490) (lf 13893165199) (lf 13893165199)) (lf 1007727) (lf 109964249694280)) (node (node (lf 1261025489527685140) (lf 122610043666506) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 51133398294557) (lf 1098997070428012626) (lf 51133398294557) (lf 51133398294557)) (lf 3457327) (lf 5637586960)) (node (node (lf 58827831894059) (lf 118756651335692) (lf 58827831894059) (lf 58827831894059)) (lf 66528037642313) (lf 3457393) (lf 1134992876326191132)) (node (node (lf 33538661785629) (lf 1098997066267262996) (lf 33538661785629) (lf 33538661785629)) (lf 68727329300565) (lf 107212853379100) (lf 109959216431150)))) (node (node (node (node (lf 1106053) (lf 138546787287092) (lf 1106053) (lf 1106053)) (node (lf 11953940565910645915652) (lf 882803388063301668) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 135805928259798) (lf 10939187246)) (node (node (lf 1224988445433233416) (lf 1062972117538930708) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64327135158341) (lf 9002893911361545863218) (lf 64327135158341) (lf 64327135158341)) (lf 3293443) (lf 138549404860536)) (node (node (lf 51129237020685) (lf 81367887151112) (lf 51129237020685) (lf 51129237020685)) (lf 876647) (lf 3162439) (lf 3624239128)) (node (node (lf 11142328850567594852366) (lf 9002893890470824935436) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 13429788193594314408036) (lf 117660831105059) (lf 981870486714220572))) (node (node (node (lf 4630585349) (lf 981894677983346760) (lf 4630585349) (lf 4630585349)) (node (lf 14564270277) (lf 118760409694244) (lf 14564270277) (lf 14564270277)) (lf 16980599027) (lf 107214866432052)) (node (node (lf 12013723795) (lf 122610311200806) (lf 12013723795) (lf 12013723795)) (node (lf 118211661586583) (lf 120960775323708) (lf 118211661586583) (lf 118211661586583)) (lf 3424537) (lf 837755296490422288)) (node (node (lf 221199) (lf 107756703416328) (lf 221199) (lf 221199)) (lf 1990819) (lf 3277139) (lf 7516618776)) (node (node (lf 64324987412517) (lf 81370840072212) (lf 64324987412517) (lf 64324987412517)) (lf 131407344877774) (lf 13087211536) (lf 5637570604))) (node (node (node (lf 13745036271621) (lf 14965792776) (lf 13745036271621) (lf 13745036271621)) (node (lf 1810629) (lf 134148204068900) (lf 1810629) (lf 1810629)) (lf 114852675792889672121417788) (lf 13087146038)) (node (node (lf 10470203524) (lf 134155384815676) (lf 10470203524) (lf 10470203524)) (node (lf 12765696388745191374874) (lf 9002956971651933814852) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3309861) (lf 102258474074128)) (node (node (lf 352291) (lf 666609714691473420) (lf 352291) (lf 352291)) (lf 1892455) (lf 3162467) (lf 138546787287064)) (node (node (lf 138001260109995) (lf 118757188403220) (lf 138001260109995) (lf 138001260109995)) (lf 16443662515) (lf 10939727896) (lf 8053981228))) (node (node (node (lf 1155085) (lf 134155384815624) (lf 1155085) (lf 1155085)) (node (lf 1687752) (lf 1062942977796046890) (lf 1687752) (lf 1687752)) (lf 2056431) (lf 113262784872526)) (node (node (lf 3959660571) (lf 122610043732050) (lf 3959660571) (lf 3959660571)) (node (lf 8389369885) (lf 1099008065946943596) (lf 8389369885) (lf 8389369885)) (lf 3359031) (lf 1135017065582231568)) (node (node (lf 128655344099490) (lf 1098955282677268492) (lf 128655344099490) (lf 128655344099490)) (lf 7315742795) (lf 3277173) (lf 85769960407068)) (node (node (lf 516155) (lf 93461307244580) (lf 516155) (lf 516155)) (lf 138554908754148) (lf 107212853674012) (lf 119854821228590)))) (node (node (node (node (lf 1597573) (lf 102260219002934) (lf 1597573) (lf 1597573)) (node (lf 118211393167559) (lf 1098976173398310948) (lf 118211393167559) (lf 118211393167559)) (lf 1693423836756623476) (lf 113262784528430)) (node (node (lf 1204243) (lf 14965768228) (lf 1204243) (lf 1204243)) (node (lf 51132995510293) (lf 9003001997752602951730) (lf 51132995510293) (lf 51132995510293)) (lf 3211529) (lf 3489857552)) (node (node (lf 85837127663781805736280084) (lf 93461307228168) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1892581) (lf 3162443) (lf 119852807585816)) (node (node (lf 30240126951443) (lf 1062968268711362572) (lf 30240126951443) (lf 30240126951443)) (lf 16980484325) (lf 107212852920336) (lf 981870488190664732))) (node (node (node (lf 4630683653) (lf 981897974504915022) (lf 4630683653) (lf 4630683653)) (node (lf 12175256455500754599946) (lf 1098986069003108388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16846315739) (lf 10939662388)) (node (node (lf 14161436819) (lf 1004423674591936554) (lf 14161436819) (lf 14161436819)) (node (lf 9076798001593970114710) (lf 120953259130940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391773) (lf 85769423388688)) (node (node (lf 1269903) (lf 14496006152) (lf 1269903) (lf 1269903)) (lf 7047258181) (lf 3490135) (lf 117653515976728)) (node (node (lf 64325524299797) (lf 81367887298580) (lf 64325524299797) (lf 64325524299797)) (lf 1657395039200723052) (lf 13086588952) (lf 138546787024940))) (node (node (node (lf 9740205143286557491204) (lf 122609640030271) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1810573) (lf 97860561813542) (lf 1810573) (lf 1810573)) (lf 1139548161054703836) (lf 102265520816186)) (node (node (lf 3691192343) (lf 1004423676336767044) (lf 3691192343) (lf 3691192343)) (node (lf 8191345281055680184474) (lf 1098997069488488516) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227943) (lf 3624304656)) (node (node (lf 10773348923200854310916) (lf 9002677717688710758412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 6912794663) (lf 3178857) (lf 8053981208)) (node (node (lf 137451504222362) (lf 1098959680723976212) (lf 137451504222362) (lf 137451504222362)) (lf 16846315699) (lf 85766403620892) (lf 5637570606))) (node (node (node (lf 9887652997285959254020) (lf 122605478903828) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 63228026200147) (lf 990910676686569514) (lf 63228026200147) (lf 63228026200147)) (lf 8658067577) (lf 13087146068)) (node (node (lf 6107389979) (lf 14967046248) (lf 6107389979) (lf 6107389979)) (lf 139103053766813) (lf 3391803) (lf 138546787287056)) (node (node (lf 33538124898341) (lf 7748398199865981878284) (lf 33538124898341) (lf 33538124898341)) (lf 7181262891) (lf 3449251) (lf 85769423585308)) (node (node (lf 565315) (lf 111055640772644) (lf 565315) (lf 565315)) (lf 138554908754148) (lf 10939170860) (lf 900822184887795764))))) (node (node (node (node (node (lf 90117) (lf 981894675969933364) (lf 90117) (lf 90117)) (node (lf 1630403) (lf 945849385739436068) (lf 1630403) (lf 1630403)) (lf 8121147479) (lf 119857706909740)) (node (node (lf 3154255887) (lf 122605479100436) (lf 3154255887) (lf 3154255887)) (node (lf 981902380672499858) (lf 882803388063383602) (lf 981902380672499858) (lf 981902380672499858)) (lf 1056881) (lf 119859854573658)) (node (node (lf 12550627467) (lf 76968229961736) (lf 12550627467) (lf 12550627467)) (lf 1827023) (lf 3547567) (lf 900805692213133336)) (node (node (lf 59926403964941) (lf 7231925394598193938444) (lf 59926403964941) (lf 59926403964941)) (lf 16846250155) (lf 3416479) (lf 900805693018800156))) (node (node (node (lf 1597579) (lf 1135009369000935482) (lf 1597579) (lf 1597579)) (node (lf 57729259987013) (lf 14496006180) (lf 57729259987013) (lf 57729259987013)) (lf 8389615707) (lf 13087146030)) (node (node (lf 5570224147) (lf 122610311200804) (lf 5570224147) (lf 5570224147)) (node (lf 12544308438262509764628) (lf 1062957271447273532) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3244301) (lf 119852807421968)) (node (node (lf 990878240020267148) (lf 129749620129800) (lf 990878240020267148) (lf 990878240020267148)) (lf 1925351) (lf 3342667) (lf 5637521432)) (node (node (lf 133053390676130) (lf 81366410887188) (lf 133053390676130) (lf 133053390676130)) (lf 7584211023) (lf 13086670864) (lf 1134992876326813724))) (node (node (node (lf 1105927) (lf 119854821228628) (lf 1105927) (lf 1105927)) (node (lf 8634058124478159274122) (lf 120960775323684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727732084845) (lf 109964249595958)) (node (node (lf 46732801155093) (lf 122608700391484) (lf 46732801155093) (lf 46732801155093)) (node (lf 1794139) (lf 1099008059235991612) (lf 1794139) (lf 1794139)) (lf 3440927) (lf 3624239120)) (node (node (lf 2214830097) (lf 118760409694216) (lf 2214830097) (lf 2214830097)) (lf 7852564549) (lf 3375457) (lf 102260219002904)) (node (node (lf 11437512784544503578646) (lf 7231925398996240449556) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7852679219) (lf 13086654488) (lf 138546787041324))) (node (node (node (lf 5033517067) (lf 122608700391432) (lf 5033517067) (lf 5033517067)) (node (lf 1504262753983479822) (lf 1098986069003108390) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 1056887) (lf 107214866939962)) (node (node (lf 14429642899) (lf 122610043633734) (lf 14429642899) (lf 14429642899)) (node (lf 8389369947) (lf 8707854105766852788298) (lf 8389369947) (lf 8389369947)) (lf 3359023) (lf 7516618768)) (node (node (lf 10847144912192639614982) (lf 891789696731217932) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 66527500755017) (lf 3285391) (lf 85767544471580)) (node (node (lf 33539064438813) (lf 9002920916466635718676) (lf 33539064438813) (lf 33539064438813)) (lf 68727597867093) (lf 107212853133340) (lf 109955995058222)))) (node (node (node (node (lf 155659) (lf 1135020364117164084) (lf 155659) (lf 155659)) (node (lf 11953868501719538221060) (lf 1062942977795899428) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7986667575) (lf 138549404860460)) (node (node (lf 113259295359110) (lf 1004418175557320724) (lf 113259295359110) (lf 113259295359110)) (node (lf 51132995625029) (lf 1062947375842558002) (lf 51132995625029) (lf 51132995625029)) (lf 3219847) (lf 13087211632)) (node (node (lf 33537051025421) (lf 1062926485121237000) (lf 33537051025421) (lf 33537051025421)) (lf 193522637176864) (lf 3260741) (lf 1134992876326060056)) (node (node (lf 59927477723149) (lf 1062926485121630220) (lf 59927477723149) (lf 59927477723149)) (lf 62129722712109) (lf 3473791) (lf 9298059818845317169180))) (node (node (node (lf 872488965) (lf 109958679658568) (lf 872488965) (lf 872488965)) (node (lf 13490512069) (lf 134148203708452) (lf 13490512069) (lf 13490512069)) (lf 8255266907) (lf 138551552344110)) (node (node (lf 10403094675) (lf 122609103093798) (lf 10403094675) (lf 10403094675)) (node (lf 1540295949585891350) (lf 1098989367538040892) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 3457297) (lf 85764859985936)) (node (node (lf 270359) (lf 97860561813512) (lf 270359) (lf 270359)) (lf 1925315) (lf 3162451) (lf 109955995041816)) (node (node (lf 33538661834773) (lf 882786895388770324) (lf 33538661834773) (lf 33538661834773)) (lf 7449731119) (lf 119859854393360) (lf 3624304684))) (node (node (node (lf 4764917767) (lf 138546787582036) (lf 4764917767) (lf 4764917767)) (node (lf 1663117) (lf 1062970465587003428) (lf 1663117) (lf 1663117)) (lf 114852675792889672658419804) (lf 119857706909750)) (node (node (lf 10470203538) (lf 122610311200828) (lf 10470203538) (lf 10470203538)) (node (lf 51133398212635) (lf 972888583340376132) (lf 51133398212635) (lf 51133398212635)) (lf 3178789) (lf 8053424144)) (node (node (lf 270353) (lf 129756868476936) (lf 270353) (lf 270353)) (lf 15906676933) (lf 3490145) (lf 119852807913496)) (node (node (lf 67623924949035) (lf 9002812830075578630164) (lf 67623924949035) (lf 67623924949035)) (lf 16577896691) (lf 107214866432024) (lf 8053751852))) (node (node (node (lf 11476787339) (lf 14967046152) (lf 11476787339) (lf 11476787339)) (node (lf 16040714383) (lf 118758664798250) (lf 16040714383) (lf 16040714383)) (lf 974959) (lf 109959216431139)) (node (node (lf 1261025489527685128) (lf 1004423676739420234) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 68725718605853) (lf 1098999269853921372) (lf 68725718605853) (lf 68725718605853)) (lf 3506479) (lf 102260219002896)) (node (node (lf 90068884478223274941366282) (lf 990868890009763852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13282160193960349040712) (lf 3482023) (lf 85765397004316)) (node (node (lf 68723570810925) (lf 9003001981259928535060) (lf 68723570810925) (lf 68723570810925)) (lf 68727329169461) (lf 981891931620196380) (lf 1135017065582231598)))) (node (node (node (node (lf 1138821) (lf 1135026961187029044) (lf 1138821) (lf 1138821)) (node (lf 1026930679425286276) (lf 118759201587236) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66528440393833) (lf 13086670894)) (node (node (lf 1224996691971784716) (lf 1099000914557960212) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 46734814781461) (lf 972892980178993202) (lf 46734814781461) (lf 46734814781461)) (lf 3318163) (lf 138551552344184)) (node (node (lf 51131384569877) (lf 882786895388639240) (lf 51131384569877) (lf 51131384569877)) (lf 942187) (lf 3211591) (lf 102258474057752)) (node (node (lf 11142328850567594819598) (lf 972892977628856332) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 13429734148749317144620) (lf 119859854393379) (lf 85769423847452))) (node (node (node (lf 2483134469) (lf 109959216758856) (lf 2483134469) (lf 2483134469)) (node (lf 118760746303684) (lf 990899676335603748) (lf 118760746303684) (lf 118760746303684)) (lf 16980599019) (lf 109964249595956)) (node (node (lf 14161207443) (lf 129757338239014) (lf 14161207443) (lf 14161207443)) (node (lf 8191327264458147414166) (lf 14496366652) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473689) (lf 927827290380009488)) (node (node (lf 188431) (lf 108856349261832) (lf 188431) (lf 188431)) (lf 8929278100447367282850) (lf 3391829) (lf 138546787024920)) (node (node (lf 64324987412501) (lf 1062930883167944724) (lf 64324987412501) (lf 64324987412501)) (lf 62129856946281) (lf 138549404860432) (lf 119852807651372))) (node (node (node (lf 40133315338245) (lf 122605479125012) (lf 40133315338245) (lf 40133315338245)) (node (lf 1941701) (lf 1099008059235991588) (lf 1941701) (lf 1941701)) (lf 114852675792886373586534460) (lf 138549404860470)) (node (node (lf 1237015) (lf 1004413780731969604) (lf 1237015) (lf 1237015)) (node (lf 12765696388745191309338) (lf 990910678431400004) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3326245) (lf 7516569616)) (node (node (lf 417827) (lf 7231790286609372577804) (lf 417827) (lf 417827)) (lf 7986815079) (lf 3195235) (lf 117655797940248)) (node (node (lf 102816283967642) (lf 990873288056471572) (lf 102816283967642) (lf 102816283967642)) (lf 16577880275) (lf 138549404860440) (lf 138546787581996))) (node (node (node (lf 24740957921293) (lf 1004384090159480844) (lf 24740957921293) (lf 24740957921293)) (node (lf 1728595) (lf 1098971775351881770) (lf 1728595) (lf 1728595)) (lf 2056415) (lf 1135020368882270286)) (node (node (lf 6107144219) (lf 1004423677276291154) (lf 6107144219) (lf 6107144219)) (lf 12839492372788973043740) (lf 3424567) (lf 119852807913488)) (node (node (lf 128654337392778) (lf 76969840787468) (lf 128654337392778) (lf 128654337392778)) (lf 7315742763) (lf 3252619) (lf 1134992876326207516)) (node (node (lf 516151) (lf 4026843172) (lf 516151) (lf 516151)) (lf 138554908754148) (lf 1135014318951071772) (lf 8053981230)))) (node (node (node (node (lf 1138823) (lf 109958679560246) (lf 1138823) (lf 1138823)) (node (lf 127008023060679) (lf 107756703416356) (lf 127008023060679) (lf 127008023060679)) (lf 1693419988264583272) (lf 13086916654)) (node (node (lf 1543675923) (lf 122608700391460) (lf 1543675923) (lf 1543675923)) (node (lf 64327672045589) (lf 891820483057057852) (lf 64327672045589) (lf 64327672045589)) (lf 3227913) (lf 3624075280)) (node (node (lf 85837127663781805736280076) (lf 97859890610184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1925349) (lf 3195211) (lf 7516553240)) (node (node (lf 63225610018867) (lf 1098997065730392076) (lf 63225610018867) (lf 63225610018867)) (lf 138554371817700) (lf 10939105296) (lf 981870488727535644))) (node (node (node (lf 4630814725) (lf 113257214541902) (lf 4630814725) (lf 4630814725)) (node (lf 12175328513094792527882) (lf 118760812396580) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846315707) (lf 138549404860468)) (node (node (lf 1220629) (lf 1062972119015325738) (lf 1220629) (lf 1220629)) (node (lf 14564376776) (lf 1062970465587003452) (lf 14564376776) (lf 14564376776)) (lf 3473693) (lf 85769960259600)) (node (node (lf 1826971) (lf 120952453562376) (lf 1826971) (lf 1826971)) (lf 7047258149) (lf 3359067) (lf 119852807667736)) (node (node (lf 64324987297813) (lf 1098959680723795988) (lf 64324987297813) (lf 64324987297813)) (lf 1657395039200723048) (lf 3087294488) (lf 109955995058220))) (node (node (node (lf 1812045835) (lf 14967046207) (lf 1812045835) (lf 1812045835)) (node (lf 1941645) (lf 118759201587238) (lf 1941645) (lf 1941645)) (lf 139105000128748) (lf 107214866645050)) (node (node (lf 5838675991) (lf 1062972120760156228) (lf 5838675991) (lf 5838675991)) (node (lf 9224371956933029609626) (lf 8707854102468317904964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863) (lf 102258474123280)) (node (node (lf 10773348927598900822020) (lf 76968364376076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 16040911047) (lf 3211625) (lf 138546787516440)) (node (node (lf 1126002723126591642) (lf 7453367392674450538516) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16309182643) (lf 89620667023388) (lf 119852807651374))) (node (node (node (lf 10537246853) (lf 122605478920212) (lf 10537246853) (lf 10537246853)) (node (lf 50033618214931) (lf 1062968270724628522) (lf 50033618214931) (lf 50033618214931)) (lf 8658067569) (lf 13087211604)) (node (node (lf 10537361555) (lf 129757339123820) (lf 10537361555) (lf 10537361555)) (lf 16980353181) (lf 3440955) (lf 1135026961187029008)) (node (node (lf 24741897609229) (lf 972870987395973132) (lf 24741897609229) (lf 24741897609229)) (lf 16040960235) (lf 3506553) (lf 1134992876326256668)) (node (node (lf 581699) (lf 129749620146212) (lf 581699) (lf 581699)) (lf 16913440996) (lf 4496719916) (lf 102260219002932))))) (node (node (node (node (node (lf 286725) (lf 109958679560244) (lf 286725) (lf 286725)) (node (lf 1663171) (lf 118758664650788) (lf 1663171) (lf 1663171)) (lf 8121147447) (lf 10939662380)) (node (node (lf 5301739535) (lf 1004410478975811604) (lf 5301739535) (lf 5301739535)) (node (lf 1089988771729391762) (lf 118759201669170) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3162371) (lf 119859854639194)) (node (node (lf 14698111115) (lf 76969840574472) (lf 14698111115) (lf 14698111115)) (lf 23623368796) (lf 3178821) (lf 85767544340504)) (node (node (lf 33538124849165) (lf 882782497342455820) (lf 33538124849165) (lf 33538124849165)) (lf 15772246187) (lf 3441021) (lf 8043681221830785957916))) (node (node (node (lf 1335443) (lf 9298140900131284402234) (lf 1335443) (lf 1335443)) (node (lf 40136939708425) (lf 120952453562404) (lf 40136939708425) (lf 40136939708425)) (lf 8389615675) (lf 10939727918)) (node (node (lf 5570256915) (lf 129757338239012) (lf 5570256915) (lf 5570256915)) (node (lf 1761367) (lf 1098986069003108412) (lf 1761367) (lf 1761367)) (lf 3293453) (lf 7516389392)) (node (node (lf 120956816408724) (lf 134148203511816) (lf 120956816408724) (lf 120956816408724)) (lf 1990887) (lf 3359055) (lf 8053440536)) (node (node (lf 133052920774802) (lf 765693303332306964) (lf 133052920774802) (lf 133052920774802)) (lf 7584210991) (lf 102265520603152) (lf 3490037804))) (node (node (node (lf 1006706695) (lf 1135026961187029076) (lf 1006706695) (lf 1006706695)) (node (lf 1663173) (lf 14496366628) (lf 1663173) (lf 1663173)) (lf 70926889492573) (lf 113262784528438)) (node (node (lf 46732801187861) (lf 122609103093820) (lf 46732801187861) (lf 46732801187861)) (node (lf 51133398278219) (lf 7748524331441874059332) (lf 51133398278219) (lf 51133398278219)) (lf 3473695) (lf 109955994976272)) (node (node (lf 270365) (lf 1098986069003108360) (lf 270365) (lf 270365)) (lf 7852564517) (lf 3408225) (lf 102262098051096)) (node (node (lf 1531963) (lf 972875385979420692) (lf 1531963) (lf 1531963)) (lf 7986896947) (lf 13086670872) (lf 109959216431148))) (node (node (node (lf 9597722763) (lf 122608834625544) (lf 9597722763) (lf 9597722763)) (node (lf 1504262753983447054) (lf 1098993765584617510) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 1056879) (lf 1135009371618508858)) (node (node (lf 13745439023113) (lf 1062972120894373958) (lf 13745439023113) (lf 13745439023113)) (node (lf 6241869853) (lf 990910679370924114) (lf 6241869853) (lf 6241869853)) (lf 3408175) (lf 8053489680)) (node (node (lf 1400875) (lf 909804095509135372) (lf 1400875) (lf 1400875)) (lf 66528037642341) (lf 3375473) (lf 981870486713892892)) (node (node (lf 68723570860077) (lf 972892978165727252) (lf 68723570860077) (lf 68723570860077)) (lf 68727597867061) (lf 837759151358033948) (lf 5637586990)))) (node (node (node (node (lf 286739) (lf 119852807913524) (lf 286739) (lf 286739)) (node (lf 11953940559313576148996) (lf 1098971775351734308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16577880279) (lf 10939170862)) (node (node (lf 9346855575561) (lf 122610043224084) (lf 9346855575561) (lf 9346855575561)) (node (lf 64327672045651) (lf 1098976173398392882) (lf 64327672045651) (lf 64327672045651)) (lf 3227907) (lf 138549404860528)) (node (node (lf 51129505521677) (lf 81366276538376) (lf 51129505521677) (lf 51129505521677)) (lf 23623368736) (lf 3293509) (lf 3087368216)) (node (node (lf 25841409253391) (lf 1098955282677465100) (lf 25841409253391) (lf 25841409253391)) (lf 62129722662957) (lf 3506559) (lf 7896134290838605381660))) (node (node (node (lf 1409359877) (lf 109959216529480) (lf 1409359877) (lf 1409359877)) (node (lf 119310502125765) (lf 909834881834975268) (lf 119310502125765) (lf 119310502125765)) (lf 8255266875) (lf 10939187252)) (node (node (lf 12013707411) (lf 122609640030246) (lf 12013707411) (lf 12013707411)) (node (lf 119311441748167) (lf 118761349333052) (lf 119311441748167) (lf 119311441748167)) (lf 3522833) (lf 85764994203664)) (node (node (lf 270351) (lf 118759201587208) (lf 270351) (lf 270351)) (lf 1925283) (lf 3195219) (lf 113254932578328)) (node (node (lf 64325524299827) (lf 909808493555646484) (lf 64325524299827) (lf 64325524299827)) (lf 16040943823) (lf 10939662352) (lf 109955995041836))) (node (node (node (lf 4765048839) (lf 1135026961187209306) (lf 4765048839) (lf 4765048839)) (node (lf 14832722117) (lf 1098999263142838308) (lf 14832722117) (lf 14832722117)) (lf 114852675792889672658419772) (lf 119859854393398)) (node (node (lf 10000416900) (lf 6979838012) (lf 10000416900) (lf 10000416900)) (node (lf 50033349713947) (lf 972892981386952772) (lf 50033349713947) (lf 50033349713947)) (lf 3195173) (lf 138546786959376)) (node (node (lf 303139) (lf 134154915053576) (lf 303139) (lf 303139)) (lf 16443547845) (lf 3514795) (lf 7516880920)) (node (node (lf 94905178124558541550665754) (lf 882786895388966932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16846332147) (lf 13086916632) (lf 138546787287084))) (node (node (node (lf 11476885643) (lf 122610311200776) (lf 11476885643) (lf 11476885643)) (node (lf 8781650092016033906830) (lf 990885382684377130) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14093889000144529899582) (lf 109959216431171)) (node (node (lf 1269787) (lf 1062972121162809418) (lf 1269787) (lf 1269787)) (node (lf 8389369941) (lf 129756868477032) (lf 8389369941) (lf 8389369941)) (lf 3227955) (lf 109958679560208)) (node (node (lf 90068884532266470469812234) (lf 76972793561100) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 13282196222757368004680) (lf 3506545) (lf 927827290380156956)) (node (node (lf 68723570810909) (lf 1098959680724336660) (lf 68723570810909) (lf 68723570810909)) (lf 112434676557187077582389332) (lf 89620667564060) (lf 113257751363630)))) (node (node (node (node (lf 1204357) (lf 8053981236) (lf 1204357) (lf 1204357)) (node (lf 98531217785703672605851654) (lf 990889780730806308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 70926621122665) (lf 102265520603182)) (node (node (lf 1224996691971784712) (lf 122606955348004) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64327135158293) (lf 118759202029618) (lf 64327135158293) (lf 64327135158293)) (lf 3326211) (lf 85763786211344)) (node (node (lf 51131384569869) (lf 909808493555515400) (lf 51131384569869) (lf 51131384569869)) (lf 876579) (lf 3227975) (lf 109955994976280)) (node (node (lf 1466419) (lf 990910674673303564) (lf 1466419) (lf 1466419)) (lf 13429788191944845590572) (lf 13087211555) (lf 85769960718364))) (node (node (node (lf 4630618117) (lf 1135017065582559304) (lf 4630618117) (lf 4630618117)) (node (lf 58829979639883) (lf 107759119400996) (lf 58829979639883) (lf 58829979639883)) (lf 16980599003) (lf 13086916660)) (node (node (lf 12013756563) (lf 1004410480452206634) (lf 12013756563) (lf 12013756563)) (node (lf 9076798002144061571222) (lf 129756868476988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490073) (lf 85767544340496)) (node (node (lf 10551816850932691550222) (lf 111055640952840) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 7315726437) (lf 3424597) (lf 109955995058200)) (node (node (lf 33538661720085) (lf 1098959680723779604) (lf 33538661720085) (lf 33538661720085)) (lf 70926084186217) (lf 2953076760) (lf 7516618796))) (node (node (node (lf 40133852274697) (lf 122608700391487) (lf 40133852274697) (lf 40133852274697)) (node (lf 1613965) (lf 93462515236902) (lf 1613965) (lf 1613965)) (lf 139105067245805) (lf 138551552344118)) (node (node (lf 1677910035) (lf 1004418178778546244) (lf 1677910035) (lf 1677910035)) (node (lf 138003407855771) (lf 118760409989188) (lf 138003407855771) (lf 138003407855771)) (lf 3162407) (lf 8053440528)) (node (node (lf 1400995) (lf 972858892767887372) (lf 1400995) (lf 1400995)) (lf 7047274567) (lf 3228003) (lf 119854284357656)) (node (node (lf 137451504287914) (lf 81370840268820) (lf 137451504287914) (lf 137451504287914)) (lf 16577880243) (lf 85764860043292) (lf 109955995041838))) (node (node (node (lf 9887580933094851559428) (lf 122610043158540) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 50033618231379) (lf 972885283060613162) (lf 50033618231379) (lf 50033618231379)) (lf 2023663) (lf 119852807913507)) (node (node (lf 3959644179) (lf 1099000918718709842) (lf 3959644179) (lf 3959644179)) (lf 16980353243) (lf 3522871) (lf 7516880912)) (node (node (lf 1053944578863022218) (lf 765688906493804556) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 7449960523) (lf 3375481) (lf 900805692213329948)) (node (node (lf 516143) (lf 107756703236132) (lf 516143) (lf 516143)) (lf 16913441010) (lf 10939121708) (lf 138546787581998)))) (node (node (node (node (lf 1204359) (lf 900822187572265018) (lf 1204359) (lf 1204359)) (node (lf 8486466157489772093634) (lf 108856349261860) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1693423836756623464) (lf 117660831105070)) (node (node (lf 1812111379) (lf 122609103093796) (lf 1812111379) (lf 1812111379)) (node (lf 64327135043605) (lf 909834881834975292) (lf 64327135043605) (lf 64327135043605)) (lf 3293449) (lf 102258473893904)) (node (node (lf 86322065875085) (lf 4026826760) (lf 86322065875085) (lf 86322065875085)) (lf 1990885) (lf 3244363) (lf 8053424152)) (node (node (lf 63225878437907) (lf 8707854071681992327180) (lf 63225878437907) (lf 63225878437907)) (lf 1957999) (lf 13086605328) (lf 9298140883638609985564))) (node (node (node (lf 10000375941) (lf 113257751412814) (lf 10000375941) (lf 10000375941)) (node (lf 12175328519691862294538) (lf 118761349333028) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16846250203) (lf 138551552344116)) (node (node (lf 46731190509587) (lf 122607492366386) (lf 46731190509587) (lf 46731190509587)) (node (lf 1777878) (lf 1098999263142838332) (lf 1777878) (lf 1777878)) (lf 3522845) (lf 1134992876326060048)) (node (node (lf 1237135) (lf 6979813384) (lf 1237135) (lf 1237135)) (lf 7852630117) (lf 3391835) (lf 7516635160)) (node (node (lf 11363716799950764670996) (lf 765693304540315668) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 1657395039200706664) (lf 10939121688) (lf 5637586988))) (node (node (node (lf 2885787659) (lf 122605478772744) (lf 2885787659) (lf 2885787659)) (node (lf 1062970471896088716) (lf 14496006182) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 139105000128732) (lf 981891933633462330)) (node (node (lf 3691175955) (lf 1099000917779185732) (lf 3691175955) (lf 3691175955)) (node (lf 9224371956382669815962) (lf 1062957271447568452) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162411) (lf 109955995041808)) (node (node (lf 88255274414894044026257412) (lf 765688905285795852) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 16577781959) (lf 3178861) (lf 85764994334748)) (node (node (lf 33539064504365) (lf 972885281584218132) (lf 33539064504365) (lf 33539064504365)) (lf 2007157) (lf 89620667072540) (lf 7516618798))) (node (node (node (lf 85771370446980) (lf 1004396185324437524) (lf 85771370446980) (lf 85771370446980)) (node (lf 102158438020456222141603906) (lf 8707854088174666743850) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 1056893) (lf 138551552344148)) (node (node (lf 10537361547) (lf 134155385634932) (lf 10537361547) (lf 10537361547)) (lf 138553297944732) (lf 3506491) (lf 85764859985944)) (node (node (lf 59926403964965) (lf 8707628891700623392780) (lf 59926403964965) (lf 59926403964965)) (lf 16846266603) (lf 3187075) (lf 900805692213346332)) (node (node (lf 614467) (lf 93462515236900) (lf 614467) (lf 614467)) (lf 2023543) (lf 10939187244) (lf 981886979388424244))))) (node (node (node (node (node (lf 548869) (lf 1135017065582231604) (lf 548869) (lf 548869)) (node (lf 1728707) (lf 990885382684229668) (lf 1728707) (lf 1728707)) (lf 7986896983) (lf 10939727916)) (node (node (lf 5301723143) (lf 1004411578487455764) (lf 5301723143) (lf 5301723143)) (node (lf 1089990970752647314) (lf 990889780730888242) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3187075) (lf 1135026965952036954)) (node (node (lf 14698373275) (lf 882782497342062600) (lf 14698373275) (lf 14698373275)) (lf 23623073824) (lf 3195205) (lf 981870486713761816)) (node (node (lf 59927477723173) (lf 118756651532300) (lf 59927477723173) (lf 59927477723173)) (lf 1941613) (lf 3359103) (lf 900805694897848348))) (node (node (node (lf 1597587) (lf 8043708267617806041160) (lf 1597587) (lf 1597587)) (node (lf 57729259986953) (lf 6979813412) (lf 57729259986953) (lf 57729259986953)) (lf 8255332443) (lf 13087211566)) (node (node (lf 5570453523) (lf 134155384815652) (lf 5570453523) (lf 5570453523)) (node (lf 65426781003847) (lf 108858631045180) (lf 65426781003847) (lf 65426781003847)) (lf 3326221) (lf 8053260304)) (node (node (lf 120956816408716) (lf 93462515236872) (lf 120956816408716) (lf 120956816408716)) (lf 1892515) (lf 3490127) (lf 138546786975768)) (node (node (lf 1089973376418857106) (lf 801722100888141844) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 7449960527) (lf 13086916624) (lf 3624255532))) (node (node (node (lf 2617319431) (lf 8053981268) (lf 2617319431) (lf 2617319431)) (node (lf 1810635) (lf 129756868476964) (lf 1810635) (lf 1810635)) (lf 68727329366109) (lf 13086916662)) (node (node (lf 83418980732527781374738436) (lf 122609640030268) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 51133398278171) (lf 972886384317087812) (lf 51133398278171) (lf 51133398278171)) (lf 3490079) (lf 5637505040)) (node (node (lf 2214797329) (lf 118760543928328) (lf 2214797329) (lf 2214797329)) (lf 6778560549) (lf 3440993) (lf 109956800512024)) (node (node (lf 33539064487979) (lf 801722104512135188) (lf 33539064487979) (lf 33539064487979)) (lf 8255332435) (lf 102258473984024) (lf 1135017065582231596))) (node (node (node (lf 10403029131) (lf 122609103093768) (lf 10403029131) (lf 10403029131)) (node (lf 16040714439) (lf 801734196187250730) (lf 16040714439) (lf 16040714439)) (lf 1007735) (lf 1135014320964337722)) (node (node (lf 10330320810210796666888) (lf 1004418179181199434) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68725718605909) (lf 1062968273408983122) (lf 68725718605909) (lf 68725718605909)) (lf 3440943) (lf 138546787024912)) (node (node (lf 32438747504683) (lf 945832893064970252) (lf 32438747504683) (lf 32438747504683)) (lf 66527500738633) (lf 3441009) (lf 85769423519772)) (node (node (lf 68723570860061) (lf 990910675210174484) (lf 68723570860061) (lf 68723570860061)) (lf 66528305913909) (lf 900805692213190684) (lf 8053506094)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7516880948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97926681115941660810297348) (lf 97860561813540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781975) (lf 13086654510)) (node (node (lf 18143082815497) (lf 1004423673115541524) (lf 18143082815497) (lf 18143082815497)) (node (lf 51132995624981) (lf 972885283597484082) (lf 51132995624981) (lf 51132995624981)) (lf 3285391) (lf 138551552344176)) (node (node (lf 33537050976269) (lf 801722100888010760) (lf 33537050976269) (lf 33537050976269)) (lf 876645) (lf 3342661) (lf 3490021400)) (node (node (lf 61026049810471) (lf 972885281047347212) (lf 61026049810471) (lf 61026049810471)) (lf 68727060930605) (lf 3539327) (lf 927827292662120476))) (node (node (node (lf 2483101701) (lf 1135017065582329928) (lf 2483101701) (lf 2483101701)) (node (lf 14564270279) (lf 945863679390810148) (lf 14564270279) (lf 14564270279)) (lf 8255135803) (lf 102265520603188)) (node (node (lf 14161191059) (lf 14967046182) (lf 14161191059) (lf 14161191059)) (node (lf 135804116164807) (lf 115455700910140) (lf 135804116164807) (lf 135804116164807)) (lf 3178773) (lf 85765396856848)) (node (node (lf 221207) (lf 1098976173398310920) (lf 221207) (lf 221207)) (lf 1990851) (lf 3227987) (lf 119852807651352)) (node (node (lf 29140480991253) (lf 118757188206612) (lf 29140480991253) (lf 29140480991253)) (lf 16040911055) (lf 10939727888) (lf 113254932578348))) (node (node (node (lf 13745036271623) (lf 1135026961187274842) (lf 13745036271623) (lf 13745036271623)) (node (lf 15906463885) (lf 129749620686884) (lf 15906463885) (lf 15906463885)) (lf 114852675792889672658288700) (lf 10939662390)) (node (node (lf 85771907383428) (lf 129757338239036) (lf 85771907383428) (lf 85771907383428)) (node (lf 12765696388745191374922) (lf 945863680867319876) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3227941) (lf 3490037776)) (node (node (lf 319523) (lf 6567707499954620760076) (lf 319523) (lf 319523)) (lf 134156258156740) (lf 3539297) (lf 8053751832)) (node (node (lf 94905178124558541550600218) (lf 909808493555843092) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16443662547) (lf 10939662360) (lf 1135026961187029036))) (node (node (node (lf 13624500363) (lf 129757338238984) (lf 13624500363) (lf 13624500363)) (node (lf 1695945) (lf 93465468174378) (lf 1695945) (lf 1695945)) (lf 2056439) (lf 113262784806990)) (node (node (lf 1946378259) (lf 1099000918181838922) (lf 1946378259) (lf 1946378259)) (node (lf 6241820701) (lf 134154915053672) (lf 6241820701) (lf 6241820701)) (lf 3424565) (lf 109959216431120)) (node (node (lf 102266058326154) (lf 1062926485121433612) (lf 102266058326154) (lf 102266058326154)) (lf 1925227) (lf 3539313) (lf 85769423536156)) (node (node (lf 68723570745373) (lf 9003074038853966594068) (lf 68723570745373) (lf 68723570745373)) (lf 112434528969722038816768052) (lf 89620667629596) (lf 8053751854)))) (node (node (node (node (lf 1335429) (lf 138546787516468) (lf 1335429) (lf 1335429)) (node (lf 98531217821732469624815622) (lf 97863514603556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13872528070710259515496) (lf 109964249595950)) (node (node (lf 1224996691971768328) (lf 122607492284452) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64327672045637) (lf 1098997068280528946) (lf 64327672045637) (lf 64327672045637)) (lf 3178761) (lf 2952986640)) (node (node (lf 85837127537679366701088780) (lf 1098959680723648520) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 106994141370981130044981282) (lf 3293511) (lf 5637505048)) (node (node (lf 32439284441139) (lf 118756651892748) (lf 32439284441139) (lf 32439284441139)) (lf 16980484331) (lf 89620666875920) (lf 1134992876326518812))) (node (node (node (lf 2483200005) (lf 963883575726997582) (lf 2483200005) (lf 2483200005)) (node (lf 50033081278475) (lf 1062957271447273508) (lf 50033081278475) (lf 50033081278475)) (lf 16980598971) (lf 119857706909748)) (node (node (lf 14161240211) (lf 1004418177033715754) (lf 14161240211) (lf 14161240211)) (node (lf 9076798002144061472918) (lf 134154915053628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522841) (lf 981870486713761808)) (node (node (lf 1269911) (lf 115454224334856) (lf 1269911) (lf 1269911)) (lf 7852597349) (lf 3408215) (lf 5637586968)) (node (node (lf 64325524299813) (lf 801722100888158228) (lf 64325524299813) (lf 64325524299813)) (lf 1657386792662171752) (lf 10939105304) (lf 8053489708))) (node (node (node (lf 9740205138888510980100) (lf 122609103093823) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1941725) (lf 1062942977795899430) (lf 1941725) (lf 1941725)) (lf 139104664527069) (lf 900827140340645946)) (node (node (lf 1677910023) (lf 122610043617348) (lf 1677910023) (lf 1677910023)) (node (lf 9224371956933029675210) (lf 1062968272469459012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559) (lf 138546786975760)) (node (node (lf 1466531) (lf 8707529812508821061644) (lf 1466531) (lf 1466531)) (lf 7047274535) (lf 3309923) (lf 1135026961187029016)) (node (node (lf 137451504287898) (lf 1062930883168141332) (lf 137451504287898) (lf 137451504287898)) (lf 16846315731) (lf 89620667007004) (lf 113254932578350))) (node (node (node (lf 9887652990688889487364) (lf 1004423672578670604) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 47834460741651) (lf 8707746001783609655338) (lf 47834460741651) (lf 47834460741651)) (lf 137455464202462) (lf 119859854393428)) (node (node (lf 6107127827) (lf 122610312216668) (lf 6107127827) (lf 6107127827)) (lf 14832853149) (lf 3359035) (lf 8053751824)) (node (node (lf 1053944578863022218) (lf 7231889365801174908940) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 8255266891) (lf 3424633) (lf 85767544537116)) (node (node (lf 1597507) (lf 108856349081636) (lf 1597507) (lf 1597507)) (lf 16443654372) (lf 3490021411) (lf 7516635188)))) (node (node (node (node (lf 1204363) (lf 102262098264122) (lf 1204363) (lf 1204363)) (node (lf 7896134315035445444742) (lf 111055640952868) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1693423836756607080) (lf 119857706909742)) (node (node (lf 3422724115) (lf 122609640030244) (lf 3422724115) (lf 3422724115)) (node (lf 12544308438262509879364) (lf 118760409694268) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3326217) (lf 5637341200)) (node (node (lf 121506572181645) (lf 107756703219720) (lf 121506572181645) (lf 121506572181645)) (lf 1876163) (lf 3260747) (lf 138546786959384)) (node (node (lf 92487031319405306755432466) (lf 1062926485121990668) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 7584211051) (lf 10939170832) (lf 85769960947740))) (node (node (node (lf 13221601413) (lf 981902372551442516) (lf 13221601413) (lf 13221601413)) (node (lf 14698537163) (lf 990907372917112868) (lf 14698537163) (lf 14698537163)) (lf 16846119099) (lf 102265520603190)) (node (node (lf 29139004497941) (lf 122610043469874) (lf 29139004497941) (lf 29139004497941)) (node (lf 14564376776) (lf 129749620686908) (lf 14564376776) (lf 14564376776)) (lf 3359007) (lf 3087368208)) (node (node (lf 122056126677134) (lf 129749620326408) (lf 122056126677134) (lf 122056126677134)) (lf 7315693637) (lf 3277149) (lf 8053506072)) (node (node (lf 30239992635415) (lf 8707628896098669903892) (lf 30239992635415) (lf 30239992635415)) (lf 1990771) (lf 4496670744) (lf 7516635180))) (node (node (node (lf 5033271307) (lf 14965571592) (lf 5033271307) (lf 5033271307)) (node (lf 1695823) (lf 129749620326438) (lf 1695823) (lf 1695823)) (lf 139105000063196) (lf 102265521045562)) (node (node (lf 5838659603) (lf 1004413780866187334) (lf 5838659603) (lf 5838659603)) (node (lf 1810525) (lf 1098986069003403332) (lf 1810525) (lf 1810525)) (lf 3244331) (lf 113254932578320)) (node (node (lf 30239724199943) (lf 76969840771084) (lf 30239724199943) (lf 30239724199943)) (lf 135255904018630) (lf 3244397) (lf 85765396987932)) (node (node (lf 33539064504349) (lf 9002893894868871446548) (lf 33539064504349) (lf 33539064504349)) (lf 66528306159669) (lf 107212853116956) (lf 8053489710))) (node (node (node (lf 1140973579) (lf 1004400583371014164) (lf 1140973579) (lf 1140973579)) (node (lf 102158438020455122562727954) (lf 9003001993354556440618) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 8658034801) (lf 117660831318102)) (node (node (lf 12550643867) (lf 1062972122370768988) (lf 12550643867) (lf 12550643867)) (lf 1827035) (lf 3522875) (lf 85764994203672)) (node (node (lf 33538124898317) (lf 9002776796880513089548) (lf 33538124898317) (lf 33538124898317)) (lf 15906726059) (lf 3219847) (lf 7379535384781250838556)) (node (node (lf 680003) (lf 882798990016725028) (lf 680003) (lf 680003)) (lf 8121147507) (lf 13086670892) (lf 1135009369000722484))))))
set_option maxRecDepth 524288 in
private def p15705 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11ec5b38b60877b10942a683a502ce159459684f7166a06421dbc3bd08ca0eda5b3c5450a9215c42b4845108d20ee2594cb611652046a5b2caff01292d8e5948308968712142824b3b96560c3259ac131039d2cbe1848b2b8a9615b2256c4ad01292c961d58192962b0c242288b098ae21512581cb61140f2c0404a458f89be131a2c6c5510a85162e24884c68b132c0c5b04587826a154a2b7c093077212b6256856e8b0715a41dc458182862c922bec1f9140d04ae201812a8af305145954573805e2c522b5c4810611153623d8b34867b0cf4584454180622cea293c1f5168514360fc850c8a0707e4597416b86f205aa0c8c1f5032105b60a8816c842f07ec10b4163829e058a0b0c14f02c1064e0fa8192847707f411d415b829a056a0aec14d02b9067e0a9819e841b07e4106421183f2084210ac1fb042909f60ff827c8987140c26144ff8a0613fa27ac50309e912de28184b6895b140c25641358a9a04d2280c54d0a4d003e280800e89a7140426944a78a02129a24fc501093d12462a08490894b150425245698ad615a2274c56b09d114d62bc853489df15e427745718b06160229ec5830a7914ce2c1853289f3160c27c45518b12154224ac589092914ee2c4853a8a4b162429244f78b1213da278c58909e1158e2b185708a7f158c29f451d8ae61472251c573094513262be84c8890b15f4242452b8afa14aa236c58b08d9155e2c7846c8aa7163423645518b0e11b218bc553062d13262a88316898f155c18b4135898e04d2262c4c50269130e2648134897f130c09a4495897e04d2007c495001d1246248800e891b123400744898912003a242c485001d07360f881cc839f07c40e7423983fa08e211ec1fd047909fe0ff827e96b305545ac4b4d840e2d325b0c14b061515561bc855496670f6c5994b0586822c12590c1f116412c760fd8b1c84db0c0c136416f82aa05ba0b9c15502e505c60aa817085af0bfc16b4243840a090a1fdc15707f50a0610382808343055c0d041a582ae0692144c20705110a0e103828285730c0415c42b786020ada15ac3010569068e0ab81a2834f055c0d3417782aa05da10ec2030439087e101821e850f081c14342b386020aca16ec2ff05b90b6617f82d885b70bfc16d4b49840e2d220bac15502e92c7e0ab8b1e96bf03a45aec547096315e425844c1898204d229cc54d0a7113ce2bc84f296b703fc0904b5980d605ca107c1f9041d0a1610382848a6f03c408c412b89022d5c13a853b0a7a16242c185430a6e0c2409582aa897b12041778b4f028a153c08c850309792d5e07c842f04ea0b425aac43703a92c960398b25022d0aee18082ba96a71204184841716a3151c2bbc5790aed2d3e0a282ef06110a161ed80b90509122e01e848a969b02bc1434b4b86020af25a4c2ff06020a025a3c207015e0a125a2c43703ad14461038284893b150424e44e38a22138a5a1c08303252d0621b81d8967f03fc0934175870a01bc0ba4b3d88f20f942274ae186720db2105c1f904152b560a8805d02d92b1e5708ad5044e2b1a26ec18309b92b86114822515c12cee1148339041d2ce601a850c8aab0544031816c8a1b0cfc10844dd867e0dcc0fc815100ba00d40b684dd0421137e2a0850c8957031408c44098296120c1d281f5010607142a185490b1215ac25f84e30b0e12ac2b48b370326024c04a83b9077605941ab804700ba00ac1b9833502da138426f85410ae612442aa84d9001e0c5c0b180dd081204d423680ed0842076259bc3a503ea020c0c84b35874a0e3c1dc430b89060c2a0b5c06302d52cce05c8288838707cc0e14b318932141a597c03104192cb62c484e296570c2c08b8b298a8a12e62c184b8964f14442924431886610c41994b258262024a591c43505f2117a2a5c54d0a952c8621780f903992c7e1ed80b90349157618b855d07292c761ac804d042d2c560ac80570aff133424cc57f09312c4629884ce9613111c1ca455d8aba15f42a84b05829a00cc0c4815c95f70dc41c94a07841a0e542afc5090a6315cc2af44dd8a621372249c50d092613440ac45198a3214c62be850489af14642be84ca896b051409a8309097e16242a140d1896a15342bd40cb81a20054065448b80d201f2055c371072902a619983b1079a11da029c0ab015204fa000c00100a609540298031005e14c2029c031005e00ac5844001810602140298afb04aa0002003c181140d0006018802f000e000c1258b0506e208ec28d848b09ae00044fa4afb84aa00c40178a3492c7055c57d45178a82145a029c08300a60214017802b12b62c4400084db0926145c58a8962961b2c3426e4b1b88da0eec2c385118b121592243c57d0a310016243851080030014000835702c12c661b9837114012c5e2be84dc8a63096c51b448f891e14c258ac00700020d5410a455b8916156a289c48b0a25258e018802f005625844b1822b058225a2589c51d0ae614ba109c20104252c46017802b12d92c3e28c8b0d8afa1572585c47b07752c264b0825312dd1486249852089ab15f426a44ed89da2c1e2b984de960b09545164b03812e2c062a48aff8ad612aa57ec08301290fee05681a487eb0fec18e83f495f702b41e881a495f304dc0934af78272049a4a3c2230452251a0acc14d02b12bd64c0895f03622632579c03d019d) (q (ReplayFast.packedGroup 6 0xd410885050a16121c29f823d06de14541798441073519d6038813b05fe19d409388c3022a1e4233ac2ff00e209dc09d8339006a084428284871826145409387908a2b09dc1ba82ff00e209741c3810d10820f1e2418b3a854f2cac1dc4277986e239c47588d3051609dc08a88c484ef01c409d8127118a22740c28762845723e41a68041042608841298231045623a461b81fd00be23dc47882a711f621ac471833506e200ac024835518260f1c2918515042e09dc62c800e878f14742518c0e854f017c18082ff06060b1441c8675107e1bcc420814b010a0e8c24188e303fa0a9c42d88fb061a0cd41b885430a4a15441e38b8898b305344504c55986e01c409d82ff111e2224091888b058a31543c8828b110a315e15d888c98ab223c08a888298a7062443c4c5180660562627c2c51839303e298805f06e2304c11e8c0f0312227a607c05f181d05761a3815c987330e402b452f96a21072001c3710a5e123c28e850b047a000c2864c4d888e211215dc2310575312e1a68c498082302a623c07102760bfc05d811102460b141478790982b060c60a479785fe1e5c1728844988b0bfc181806f070a090a621c0ad18830f440d34c3f88820bf261ec30105fe30ca61dc30105fe0c0c10e821f0646006c1214757815a0332383c70705ca0bc43ab48f986020af447c4b8f81122e3a61cc4a309352ffe2418b6106cf2cac1dd4289844209c2021c22106020bfc18188f910d60d8c1b38229044e235c471821f043a22bc021801b003a0c8c192814f04860a2447488f104a2094c12a81fd11ee23ec43a82c506e200ac02f823d0a46148400784c70142029c1e0888d117e258c47e4b9b8a1e127c5cd8bfe986b0c0417f8c34986f0f3c5a44c35815e0a0a619c20716652e6e283855b0a1e127c282800506aa309c024836b1736015a229c47d08a530c61718790985f10fc08381d887270dc419f8392979f0bb41f1856b16a21062383cbcf0e0d2ece5d3836a875305840b183a9080a2eca609c05f18250b5e21a82d6985b0cec0ac4b8b9716056203bc05f00ed30ae0ff80a500b6121216ec10105b930a61ab804702c1309602f8c24984f0d541138049042930961b8823a95ab0dcc0c18ad4984710dc22d4c2186ae2ef20aec03b02b9241e019802f120d056e1a3803b02b530760538c1c983f0d1c01d8493042130761e4827e98330dcc1ca43938422157c1c9415b9832056a60dc04700b1306626884df0421305e0c48158982b0dcc19e4c13858a08f2608c2290419303e03c82eb015530361a0802f02b1302e118821289c313842528bec9813056c5bd820c980f00c41078b3100ad301627984be980708a45704c0181b62df4068c0d101d12ffe024805897fb0ca41f94011802200740664b9d973a056a5fdc5390aa50c5e18b836c86f30de411d457f8afe05625fcc51309112fde02f84d1094a01e25fac06306f208f25f9c05f00f12fc6298839497df0f440d14bed80ba01e208fc11f15e52fae034816e97d30da43724be7844e0d54024821697cb0ab45a34be3815e0332397c72f05c61cca5f0c3cf16992f7e1d283b887ab0f641ea4451884a11425c8c08917212f76023803100b22cc41054bdb81b612040a480e90962151c1864bb588fa2ed25ecc42503992f5e23e82e306112e7e0a58b9e82370bc408d4bd581b6100c15544fb89e613ea5e9c347041d25561d183b8897715a425d4113822604544aa4bd18eca1f3c17287688ecb0b8c1788764979f0b8c3854b1588462c525bec403083103ee06c8b7c816f03ec09040b3816e02cc09f4b7d890205245be4bcd81fe04fa5e5c0ff03b12f260b38bc8848303841204bc9832e299a5e3c06917892ea65d4820c978b0dfc0b94bc381fe2d125b5c3d107ed0416082810716d607625e0c42f039d2efe5808092898b13140494b7782962ddc04a4bbd808e058a5ddc0bf02820462590c19716412ee6176814917692ede05681a0976b0c24584cb09089d2ece0e184f50aad2e6e0a38b9a962b11f458a44e5840e081416c41cf82ce2cdc27281ce8483102c0e141058482041416d452980e615ba27cc4c30a51139627c84e488cb0e3c2324bb1808e0d5c2c54baf807a01f218bc55b062d2e26132826306aa2e2411e4bad81ea07325d5c16d008e12442704ba986da2e9e2ad8506974b2adc4e8829d153d2e8e584830897430c6c19483f696d705cc0b7838516d514f629e8544973f02140494b9d96f6083a5cdc3a3010a15ba5c2c0f117092e6627183b8972f03ec07e8028970b079c5c24b958202049a262caff0989205607f8b408fbf052c18647b7869a0fda372c7b7102a120c372814b0fbe2e4e1868b8d874a020c2a18549165a2bfc2b48b37171a024a206c40d08ed2e461d5826287ab0f5423b4b8f875606425c6c18307712e2e2ad84cc971314842634b8781060e942b74b85884a073a0b8c37f02e12e0e28085529703015404a4b3582022cd259dcb3b07712dfe0a5805516fb0c345ae80ea96eb01cc5ba4b7b89a6143a5bcc055012e2dde580830c96eb020c0b38093166e2cb42544b73811209925b8c38f0add2dbe178854c96db10fc16e454d828a01cc5b0854d0a9204c457f809296d7041c16d44c1897213025b4c23f05b12d9e08082da966b08fc16d4b2983122c14588cb11072915360a28b2888cb) (ReplayFast.packedGroup 6 0x8ae04788f9021a0cd444e8c1711f2219c26884df066a094446982178452140a10ac50f0a12129c091c53100f20e540848c3e822b23e406f800900160234086837100be023c19a82ff0452140c2be850f0882129c03c810905f90436086802b10dd043647c810d0a1e134c08a410d90de23b447c8215114a043402f81fd029a0cec24281590132134425281230082304446d421589960452091c0cf021201e208acc2d1149043602388b281bf023406f88cf030a229206fc18903162262047c2510066023a052c35706d5023e01a889a811b095c004404b86fe05da005c0091112002c1288885006a23e419c8223041a095c448805f0a1214c417f804b02120bf42208c530155012e12b8891110a00d447c83390446083428784a718a601e2005c00900160944442400b80122224005887b029e07f447c80a3067200d4043820d09be095c4488371098e0efc5a4888b04f20024444800b10f6053c47c80a3006a0ce410884df03fa131c213804b010f08a442e404b90f6053c05180350672084426f81fd098e1414243805f0476141c2ad836b10f6028c42983b3076a141c2ad850509aa0db41ff85530a020994043808902c1002e128888511f2217401a833910f6053c02f81fd0146214c02382290016083444985050a0e30dc26a8487090a156c4458163047a0374053836d06d60ddc23f83a880170cdc023802b00be08a410685050a0e1354243855b02c6058411e823906da0dac2028089074a0ddc20a8b8304c9002603888f902760454004888f1112214c091889303fa017c19b800b110a00d414b82110a0a143c28384d5090e127c253855b0146012c11e831506ea0ddc43d885d008e08a4047848515c201640b180dd0826105413e80e88097028c14b8337006a084428585630a0a00140fe885306020bfc16282c91116081c599887f02a60f0c0468413082a13241ba82350aa614e405282a90556088c0258214814b0c0418182e50f19028e1ab887a811b0f0c1f781b110f1002e44988f900162232022c2f305ca1e52005c3370016222c1e0828d046202344438355008902361808303043a0d44022c00d04a60dc4448400b86020bfc5a48283063a0054605400984560454004800b186a0aec47e847305fe23c414682c504a6116462688fa80170aec47440098456045447c8277186a0c3c0fc8339006a002400588e711de0a2c1e082110a0a0114264814d113901161ab88aa801723e419c81f9186a017c046885911ea011414b82290a82002c282850f0a0e135424384a70ab608f404788ad06ae011c610816117ba0db41b58405074a036420a827a811b00d41458c130a320842022cc3510d10026115811504ee0c3c47c8c350622002447388f506ea0ddc434803506720a5c10885070ab6143c24f8505000a30d442c8303045209c411788e10092085c1b68059082610545fd8bd4801708a419c804501190026189822b022a09dc187803511f20ce414582110a0a143c002852b094e037c42b88ef10ce08a4163827f0016002405180a508560e9c047810d011b0234603410d89f2098a047c035021a023c03a442b85fe0c0c6138449104d0b1e1148857006a0ce414582110a0e156c28284d5062210ac16388ab008e30840b08bdd06da301c1b58405074a036420a808d011e161a224c22f11bd09f625b855681bf08ac08a8277061e00d447c833905160844282852b06260c4402f82c504fa09fc00480df10e2141c2ad850f093e00d419c822918060dac259805908fe300206fc313022a08ac13b830f051600d447c83390422141429582c504fe029413e80df0012121c02f82390a0e156c2858563062214541f684491806218228ac3390422143c24f841506020afc11082ff17b61a8c042814b061a01642a188510929123e0428b76861f30d447c830111a6237446a833707820a3418782bf0a5a003428a889a801b0b140fe8c130a3e148424784c7001a09fa296c3571151145642a837511f2104c20a837708da15a41b883110066088414683c1066e218c28a852d0ab60ee41b5451586ea0ddc2a9854b04420b1402f827f00120c34259c10d011e30e403a430f91ba30d446a828d058a0bca13bc27711ad0bce17f884284f70b2c164858684ef045411588f906060ce401a82f304221414287850709aa127c2ad88fd04f61054457835710d6011c610816104e221ac01a88f9067201c4110836b00b2301c06c814701d209741d2827685e70a5c47e427b91fa11cc17f829710860b8c22e884a84570454115427789660e1c2c1422b845600ac436422b920223e4038822b04ba0aec47b422b8456094c46c422b84ee30d447983c104560cdc475805f03fa0bfc14882110a0a132413d88a305e61f2213dcc3511e607f4180830304f608d441b422b86ae22c208ac8f918aa08ac08a88d9067200d44368229041a143c26988a302b20bce0c288ca84f709ec24288b1008e21b213bc14d1145045613b805f022a0bcc14582ef10c600ac145851500be0c3c03c45158a2a226a187c28b0942129424384d118260c3c44d81590a2b061446142f3986e235428a8339006a0bbc03c84a70a1e08341148868822b09dc02f8c3705e60b1446a8339006a084428784a70a2a01e408a88c68a2b227c0c288c686df0dfc1cd42f380e209741a4827700be30dc33a88d50672))) (q (ReplayFast.packedGroup 6 0x22ce0c2817912f20a444bf4087868e021a3c8c8b302f206144bb42a789060a9c3c848b789062cbc1dc48b58306062c4fe43b186b6099c1d8430782920c1a1bcc06306f122ce4ff817f12c122be4c38a2302f629aa2c5ca0d13fe0a44501404d809a162a0aec047009227da06fc15d16f6037a456c33f0672293a28cc33b06820d1c56e423b8a3208ea455ca3714ee05e455148a982f22ad2453cad715e20a4457343db83122c4205cc3db0171229601b8912913f26240c48a26913b262c538817b1451226e0b38b8e91331e541b48366912f0da41dd4895868e160a448c3470f1922363c8888b96560eda444c149078d040e5aa81031689221e0bd8a42910b080c100823291070b7c59f44ff83e210140cb855709ea13fc0e1c1c3025e073243fc3e305da2ed243ec04d02c5086610c82b890f715c422540b981720a1a2bfc57f00b1114617884508ecb02fc3b2487987a20692403c09f0909200e40382e3100520a65598a9f045224e2033c2e505de20a2032c06700ca04fa439c38102e521c6036813e90df08a44844377884a07941bb4869817e050423c83e50ce90ebe1f28481075d12d617280f30969046e1788b630235109e213841a90cf11e4432c1410182218e1f186748a8303642028540823f02b408f4861864a0ca41d8467581b2101406843ef83aa0fbc0eb4103820605ca25fc675097d217e11782b8895703c40ef84aa90a305241d4476582820c242a38545096212e43b280e8875f214418442a9875e0aa242ec47907c61062073cb5d01cd16e606183e701a116de2db85b9066518263038609066521660dc8a4890af05240608b5f169d215621780f905a1118e25b870f083f1c5c06286fc8837107c231841a90a70bd416d48518a8e15142bb85710832119c59e484d8292036418343eb87d61b92425c3e507c61f62228cba308a1210e17c8b6681a3034420c483f89020c3241cc01f003a022a183cb5f060d114e5d1845281c303841554837907220dc3bc4839817e0304407483781861e4a25bc837096e1d7a41bc0bf01821ec2413c47d05da0c2224cc0d90385122624c84888f2b120c186479189060c122b9cac70ae5110e22185508f1b00ec24980de89af135c11e44bd81e2031425e4765825e046233ac4f3038516265278923045228da26ec48109b9160e02384b28afb10141d445739292251c4a14561829215822b3c0d916fd158620280d909020c342a38541896213cc2bb81c301d206cc20c41bd81860f9c0de453f88f20f9420c452f880a03642c3452d890214ae0a4830c8a2f136c28b8b1c805b00b448f4521818603a228ac0530191142e3d887cd07ca1f2a27cc01f00f91376297830c896f030c3b1441d880a1072259c03100ae11265988502885703fc0eb44278aee159a20ac3eb07ce1f4a209cbb304190fbe03681728787051c5bc43bd867e15f213dc2e104f50eb616f8c46875311e45e743a785c62c5208dc14502350dde23e8bb8820b10fc082437583ca0ef2163c145058d0a260a5828886a300cc60b4211806a0842055c33f01550c560f78b6e81bf0d1c06f4313805e30b2187c03b120d0c0e17b8b3485fb07e42a0416b82a205aa10bc339042d070e20281c285e70bcc4e281a9135d0bce0da81ab14250b1e172830885530eb4199428981062efc5b0427f871e11ec1dc4265810a0e8c132427d80d205da13dcb570a7a0c1a13bc5050419098e1ab824d969622ba11cc5090a620e42091c03d0199043601d8b9c814701a40b940878076302201fc00910e600fc12d8890807f0024439823911f20024439803f010e093201fc879029a048c01f8893021a23e4051833b03fa131c26f8c57110a037e01d820c807f002443988f901be021c01f834d1109037e09188f910f20cec06f834d110a00ec106850f09a630b40c3888282470dc41b98889188a21f201fc221010e221401f821281bf037c43c800910e623e4091824d84aa221211cc24b1111048e0a6833b014607fc01d820d0a0a13241df83f6821b0c0417f83c10786222c619887e811f052c2c4400b82461e82004c0090492002c047887881bf30dc445400b81be023c0048c4511f2225400588a3021a091444d410d86e6060c02e833503f200d408688a7186a227c1458b3909ba14142878509038a14ac2538531188601e41ca889705d63072005cc45112a093444d8035066a002c1068221044608a461d886480170dcc0c1805d006a002a10acba715c104360fc8297182a157c59c40df914a023e00488f9011e043419d8c4501be0854019815909a2137c106824511b508ae00f80c8842b088461d88e5044e21ba08ac0470ae504360868009188a023c06f803311f20cec08a810917da12942688c16822b002404781150219048e172884c822b0dcc02e8c4501be00cc47c833b022a048c60b411586e6311406f803306760c0c08a8395042a091446c815909a2137c144820c822b00cc19d8114842b0bfc3b2410d80123114047887d188a23e41238245021904562b084d3182d043645c88bb00660cec45a810d09a2137c108828b186a22da086c0330471037e0c4817b1175023e1248008811b02b4064400b85fe0852004c0090016023406f810d11f20cd4047822b00be0dc4091826304a2226c08a885e82470bfc26884cf094a048a131c8f9021a023c11cc335182d) (q (ReplayFast.packedGroup 6 0x110417082d305a209e4130859106a610142a883a50c390d4e47185490ad2150c0fb83530aa20ee45ff840106e20d942ae886d0c250986471854f0a86052c101820704c20d4c2a883fd0572034c26180830c250d4e1d2861284c3238c2a184050aa20e8c1d284050296185c1b48b5307ce183a100c4050c99046e130859503ee1a2c480898b0402150c2a48b2d0a4a2bfc2b4811b0aa2189c2d8814b166e2f7c041836706e6006404a833506a60b04110826f06da19c42ac88bb000a13242038be68237189c08d8685085e198c100868b0b2a16c40fb886d081109860fa8626840319ec08d868505c22404182411b823613942f8411b8cf60b5c34982ed040e081421e8663084a0b0c345898b120216540fb8201040605145a781e701e2150c2a28bb508a2046c27b852509720fa41f08389170a14dc00c805d05820a5414e826f159e2b24562867104c22e2243dc481058d21b60a5886c8cd310142e2453783ce14da32bc4810832195620286548bc710142f1461990f615120cfc3c9033d185e30c826f0c2d190e09d84768aab062451144ed9146263a0cfc0a7038e067c27685548c6703fc0e94293836e06d44f440cf84be09c200cc201040615cc4428201003228c41008633065e009c32181a5151e06c40d7819715b22774067865680332214319832f004e006432181a51426065c32b8a23142606b417980cf14910066442832f004e00640d28993019a081c54989c5052619a24c9c633035206bc4e88633035206c455b86430c66065c32b832f004e0694067c32f004e0c7c00c83f91786033a4c5c3a50c4d1126224805892ff0b145fa487d86b221f217ac1f303ea184a16bc2f505ad25f604189798296024a4bbc5530a960c124b7c14b177e0c224a4c2fb04b9251e43b878c9287052c45b44c181b207cc2608bba9227120418249018902120c34542d7840a081c16b48ff87460f1a479c2f105da17a2475c18b173d23665578ab905162a82465c14b012a230657f854911c5139617b84e491732b94569829115d5001e0038abb14da05f451240079172001c52548b982f2061c53e44e582021392458c0d90c8d22b60db8a1286fb275c51481bb158506e60dc81b70f1906e60dc89b5035a269a0dcc1ab037228621bdc37b06fa11da107c347041d146641b8709018a1cc2249c519115a28dc19a8a34841f00ec249820e9147264c148899a911f26c40d58a16907f0ce41ab8412821b0d1c08644e1829620fa10ac229042a085a1c2c4e115a901be037838502e5220e1eb828690ef06c40db81bb13811e363c681af036a2a323c6c9d90352272a3a8cb0f01391d2e06c8c0509311d0e0c08395161a1552108c29704211036180840c825b0f540d3409785160d1c1084091812204b404b470583e60364261453386120a8c299854486eb096c22f42d3861214f416941058d3e1d3438b83750e0a01cc391878d05121d0c16f82e5020a1d2a3a7c43708bd0dd61ba874e8e6f07ac232456f91162d820e1c1e103850dd63a687170e6e1d4423c87230d3e0e941c7808302960dd42b78b8d06121d0c03888828e6f1a7c43b87369087040442182f91646093c09348778e9a1d3c0f9847f080a1c8c38b83a510ee2cdc59684e90aca0ee41c382fb08be1084236487782ca059c40a874290e305bc035887086cf0e94241836711c521b62418b928f1b050c5ba434592de05e44be4283972e048204cc099114501360a7804c81330264141825511b10a0e3c6886c813321b443b80331196053418082ff1162223c4808345118223ac62288b900ba056426584d109be091446c81f9128e083c242829101320a0c47948c1911e24041a2887700be07f44588033119605340ac84cb090a244c004488f911e22c602388b0911f21dc239813b11fe23ac62288b900ba30dc47981ff1286244c05388c1111d23fe43b81fd00be250c48988fe918323040ec8c42928700cc465814d0922134418988f891ff002443b478d91960d1c4a3878c919705344a188d903f200ec1a3894910da25dc47588cb10ee002402f89130a0625e45a148cb84b623fc0c388ca92f3011c1264977988a22e40be817b11fe093c43b4949928623644368947845223e24a1c25510ee062412988fe9227028404f88c1187a23ca229c47d08a514fe34d869d032e1a620e1c197080a10940e185750a7d070e27884f70385242617881451769241e04184c491fb041c21f81d6887b041c5b64439887210f419942138082084a115c01304550f7e1ef84c8897f007428840f5962e01840b680f5090902761b8823c8137027404d809f097d0ade20782b691ef0f540d146358c6a19f434983e70c7918d61f5867b07ca18d21f5c3e307d50f5e1eb83d308ed23be1468a2e91db0a4451f444b879a0f2c23b42e788460b9c2254529828614a2473cb09060923960448b2491c7120c3ef441788fe1f7c2a385490aee15a420b846b077523861ae847691bf0d2c1094243824e03f412148db874a0ee42718192912f11fc44b432386922ff41cd431986320c8c1cd48d38302289a44cc47f113104ae170812a915b0d1c45648bb87562dca1a8c34106a1210e21a8842916b089c5cd48b396f62c12073c14901cd227644e87918f22062c0c0818712b91e463c8895f02fa25d23c8c1891169162e3c888b30b1605fc4b3829112e1) (ReplayFast.packedGroup 6 0x2ca20e6c5fd004a120c0fb83a50106055c0aa8b550c0207d41988321065a0c9c0e081cd01b216da0e6c483092a04d42a1856509fa2d841dc81cd05be0e1c210845e837f07dc04181f502ae25cc4c081bf098907560e4815702aa00945aa81f70042005c0b385e503a607540bd817d00fa16944b98083031e197c241852883ab074c0fb81670042005c03e815702aa00945aa822512bd074e0ab8155004a2d540ef41c9839200940fb859b0bae181459b83a5090613ac596854b0aca2d8416383b905be180c1c3843508bd07260e4815702aa00945aa81f70042005c03e85a50f22073c32f41c982aa07dc010801700fa1e440e485970bda073e1d2848317322cda0e4c15702aa078c533897500e616840cb859e81c306c453940c9852a0b42012c1f702ae0c841968155046a009432780c90c6618fc1cd85fd071e07940b38a70819308d401285e1064200841968155002e0e6c03e85fd03de2272012c23503ee07d407083a508f600942cf86e50b82020c20281470192074c3178425039e11b42ab84e909ea2cdc0e48498839f07dc1d28083028e074c31781cf0bf1074e0ea81f6819308d406485dd03de17e2064c15702aa0782012c32106620fcc0ab802502aa005c0e981b90192078631981e083a708d4190833107e603840ab832d02aa074c319820303860f941cd8601071e2b0a101c1f702ae0554330819714ce059c30341d382ae009400b80c904060f9443b85ef0ba202fc4d440e18c7216b40fb808302ae05542e78689028e070c32f80e10c66074c34085ed01da0bac0f684c0846b16cc329868d0ba6051c34881f7010608dc33282350c1508de23f81f7074a07560fa815702aa07540e9842101da14ba11ac5d30d2207dc0b38b3709ce13cc24c81970c7508962f280730b49077e11281df0c0207a42f241df83ba077c2eb42258bf218bc0f185dc83c307842fc862f03ca18ea0f0c22503c207ac30042258c16077433241cb846225220e0c1cb037e07042c34223885e03e4102c14708fe14ba100cabd144a06c454341f78bea1844312820503ee18540ab81550c1a065c0e18a0f14ce18a4100817b0c3e26040108017108601f2103c47b071e1132102c1f70c2a18340ee85f4840307dc30a86250b7a18440cb8b2109f612620fbc15702aa18cc2ed8331064218345aa81d30c5204e409d81ed03ee08041fc820382ae1e345154201802e14520fbc60d07ca1892070c10701c107c60eb81d30706028a0edc3110471046e1ab833b06d903860ab8155087e076a069c0d31262089c55040d3844a088c49e404d82962e1a013c40b01c1008e238845c8033081c1028023087a00640fb81490236120401385e90bc608042b585470aee10641f385de804f008c013804c804707dc0a4811b009a008c32d80d305ae1974170856b0a8e12c407480c30c61006608d848103ee008c00c865b10ae034e0fb802301b2190200cc04d086e081c102843d023612040fb801903e219dc458861b096a020c2d34019823612040fb804d0406081c5a785470aee215c0698019057a0ae41fe841907ba117412b845a83ef008c2e5804d004e013416b81f7040219dc17285e884030b8417785ea83ef013416b811b03ee0804240856b169e052c2cc4201823619dc43d85e883ef151c2bb811b090219a420c85cd02360f9c2e140f780621122026c11b04020acc17689130a8e15dc011804d04ea1902026c11b04020acc17689130a8e15dc13a8207040a10f4326832f063e0fc431a811b09020acc10082ed122615142b882e70846150c29285470a6a152c2a7827903ee080c10382f50c260eac0448b911176154c11b823507fa100c1ff84010c920ae42e280d30292130c16680f7053e0a84532833f00720132159c6350402008c08d8205040e199c21e868705c2244c2a385770cad09e613c801904de0b0213cc201023619cc17689130a8e15dc3228275880a2172100c0230236081410382010cb619f421e84790cee108c13c81f183ea186a0e2c40510a1009e1978027034a2f0a095c1470ce9008e0f8827502360b4c08d827508f21094197831f02560fc40e2802700460cac1f182ed034e05dc54c8a7f038e239a0f8c11b04ea11e421281f10566046c13a83e305ba101433483770bfd0b7616f8479060a151c2bb885c85a711e421281f10567080413cc61b0b4e19e447183a50b1909d609582750be60acc08d86550cfa07c424082d30d0e0b8448985430aa209e431542d3825609d427285f2856708141038421085e0b7434342758256046c13a867d05de12040a283090a8a12e4255863c84f30e943474275821223cc0f3811b08f210940958275040218d422785850aee106213ac11b03ce0f8c212890882570b5c095426189120162100c2d3023504ae08d8203040a081c48082010cf21a0c095867f04c20e7431183ab0cde09b4137813d05820aca130c651080a10bc17081f112ed0806480844103e2046c0fb82610b26080431085ab074a052c471886d06ce150c1e3836106ca1544214842d0ab9038613a80e084c32404130827885a71014323427b8a860c1213cc42f03e2046c2d382e10b46101413c85510a86244a13cc3a50b39098607c842f03e2046c0a588e30a860984201827b04f10986471854302360984323840504f315441d2861a84c3238c2a1853b0296)))) (q (q (ReplayFast.packedGroup 6 0x1e44198440f874a0e8c3b6440d837206dc0d48a90837328e40d68a10836706e40d94407951e2b34565819f14e910061d58a2687f304dc090439b80a6033213cc349044a11541cd422384f2088a058c879013302d4058809887e71d1c40080bf0f050fc608d833b17150fa64ca810f13cd0f8e1458ae887af2a7c06f8a2287ab0e9444443ad863a0e6a1d5c3ab036a06a44e343ab951206bc4ea41ab942226ac0d58a1a873b0524290439188f2218a0c7c017031d0e162408b4e82a307cc3a540f582a203d20c1c18307090e265698ad9053627721bdc1b7035a28520e1c77503861e221bbc2f313a2288c0d78a8483871dfc3c581c30ef9088e059822286eb11f430c830885cf0b9c08f436b8e2a1f143dd85610f590d6e238845e86b322bc1ac897b02f225a21acc17f030a28121a9c2f108a5086e207821a866729e44438994865f0ccc0c3833302fa29ba11cc32f1245019e11c80670f150c9e19389fa86570cac0be818714a90cbe1978928868b00ec41f4343868624640c0891c868705f40c389268667234c5044331913a0d140bf81851415098e4b48263130d0cbe0bc893e865b22a453d432b93e206044f9432794ae05e452f424d956a093452343218ac21df218fc04111bd01b603681768623080c1fb400b80160bc41718798860308941cd4205840a144217fc149075d0bf641b85190e990bd64a58ad704522bb2173c40d081e059a10dc21b06bd07560a581d508ce0ea216ec6f90dc21bdc37481c30dd50ac6158809883df07bc17082e30df10b6e202873881cf039c29542d7924229141148a3085ab28c44d7829914850a76069829d153507c64cb886f131d01a603481f102dd0b4e14b8ac0859b04e4092429d954e08a4499410d853a06ec08642c793fa289450f8a0f144228ac14b897f1626313a162c33908250aee513822912390ace0dd898c805302b401442a985520acc34c80c50d290ace06080c30d5d0aa634f86e1017e1ad2150c37109ad0a0e0dd8ab683ef07dc0d2427985aa190a13ac3730e85006600c82da84c7061c126c185133108e617882e30f0906ce4a381b3135108de00f80cc837f10dc22e4003800606fa11ac00311ed0896001837a8447000c4414211800621c2096c003025901960018064840b000c1eb42038006112a0fbc00307a904fe0018bcc8167000c05940a9800602a2029c00300a5047e00184768133000c09f400986b21322001cb4b03ee21ac450802f0012000c04c811f068e096412b820d10ea22cc47d411f8006047c04c41f790d6000c04c88f90452047e12888d681371c6c2b087be80c300bc5e98b3103c100fe0c48890801301840018099013607dc004803f169622fc08f887483ef0c040da82bd119107860178c1a81a3007c0bb406180c206a404dcb4b114101865a588c8808b1ecc17187b880871af417186b680072d2c00181e1049a053c47c8263040607dc1ee804311ae216c43581f905fa0ce4023803117ba14142838c0709aa156c0a38c2118520dac06c8405010611fc0688419013615ec2ba8485026a2cb40308b36800707dc001804484070aec101803f048a09540f08c3711e223a41d688748407000c06541f7840607dc14780091696095443a420383ee0a2c5a588d683ef078461b8b4b11e1078623982df03c207dc22c41e18006080c0f0879684070b8417f82ef05da1e720fbc1f70422080c61a8205053600fa102c89305320812108c28d0516081612988dc840723d414b825311a907de00182df08e6078422e879683c3000c17f82f11861075e04283a316e1000e17f81e1000604ee09d87cd05c61f2209dc2ed05c21f3a001c13b05be049c092807b03c2000c0fb82ed05c211cc09d82ff102607740eb882483ef04ec16f8127024a01ec0f0800308e607dc171881103ba208c0ebc75703ad07de17f884503d62032001cc3505fe231c12a824b04b6230c46288cf05160b140018845183a111c45e896311a107be37982ed0df5078616f813b024e11cc1ba4107820e10fc61781d700de2c7c21e41d389422fb20e0c08303a5036e06c80db0381077e5338a0f02fa2a2a0d9ca2b0366283a0eac14b10fd074e0a58b02839b051c02a84ad112d07260208be28383145c43e41bf86b6238200cc0190871063e00c8282831b00641544169803210c2054c019015100a600c802882cf00641994155886a214a03ec3430421009619f8390802f063403e8017004a07dc0ab81551086059c0b4864f179218e20b3c18f002e0094421818d00fa07dc0ab815502d2059c53381bf0c96065c31b41bf81f22f020c7c1f70b5a0e940c7847f0b5d063e0c68017004a210c2d4842f00fa16bc2d084ff0b3d06360ab8155004a2d5432f85a50c7e19842e4862f01b2101423f81470b72196203ec15702aa00945aa81f700fa169432f886d0c0101f60128017108601f40ee816983ee07d41988321065a0c9c2cd86050c0618242db85fd01060e94111407d802e009442181f703ea167c31c863701060e9407c842f0dca1704102862c809b120c0264021835226da00bc1d303aa175c0a2815702aa00945aa860101e207240fb81f5002e27cc507818f031a181424181c10bf9005e0ea85d70392008400b807d03ee166c041814502ae05540128b550c0203c40b484410c0a120c2fe81bf039a236c52c8341032e) (q (ReplayFast.packedGroup 6 0x96c12b839901960864088835d03dd0736372870f0f6a1eb43d281cd0d8103761ac80dc83470e8c1d287ec808b096c1a4831d0636095c2078129172a02ec1cc835902ae011426240dd8252044404ac6fd02921d9c35587950a9215a457f8543165a153c0d180dd0ed211f42ec85d50eba0e9404a836683471d9c06e876908fa14b42a385430a9215dc2b4876103e6101420e841903462f7c3ae436d8a9204cc5b240dd8d5611040a487670906238c2a18549165a2bfc2b4836d0eba03741d28bdf0a4e0d9c59b833518420dcc5f884d886db1aac3b188e30a8e12c43af80d90739073604183a50399037657e875c812b2f7c19a814903ea020c2938b3712f20254023835706e600ac02e805506da156426a848501ea2ef406e84c285670acc08f416d86e605b2048cb0101210e0e14c815a870300bc2bf435d905207c40c282d682eb05d412e43198582217c15e430d85f6118213cc48104f105be0b9816f070610aa159c38302e5044e4a882b312bd0446088811307d104464e8898702222ac213cc4830fa10866186821904f207644f342198dca086423c87b8861b04143e587cd0f7a1d8c43487b084d711ac26e41d9896e107a04cc099089203fc21d826b03b10b76043891c840b081450d421187f208441fc813e82ab0b04141401982aa0c6400c41ef8eea07bc38142db8ae60daa16ac35702c50abe157835d07a61042054c0a9058f11c422d42c586820f6c1a842b9802e0d3c226429386d2106a140c3eb082a1ee213cc2ef05da1da2135c0a300d20ca42244213869a084a131c18b123908de48e8473035206dc49742338846286a105c10306dd075e1d5888f0801071609c80b0837311bc13c41b1831625b2011c44916b2008a0d1c3b3088505f60be8a68833f100c16d40a988b60b14226401d803a0d2400b83f7064a0ca41e5826f0151055e22983fb0505049e20681b081fb08940e840df877e0a02068c47b03ad02ce1c08b588053055c014404b90e6034200fc7b901fa1c7a00ec25b04a6092412b801d044208cc02580cb0506007c16a80870711007e137801d070e0a0c00f880f0dc21204274404b95ee04a459f80b304461264025845301bd03860d187a305c61e6a06fc35901bd007e37b8847046e20f200ec253003a032c07082fb0732005c00f40e1803a038406540fd8fa615843e140e184b6098c00e838704de095c1178af901c21b9424083fb172a2cfc15e8b4d038a0ae40a5830d05ba0ff42a385490aee15a420c8bdf0526212c27240e18492095c131801d04420fec5ca8b3f024e03f4025819f169a06e40d88af5058e05ec0708a6683731304256419f8212067c5a6826b03720b1c0d841b988e606e4018820a83470bc4172884e8047069421681a2803b005c12b801d0732007e011845d02d2086c15e401d84ae007400f86e484331b943dc870f0ebe1ec443287aa803f007c23b8481070e0f640a184e905b9007e12d8128803b0af413181b3163e06940d18449003e007405a80e3178a022c0ec846f043113a61c3826f04b60a4c09484e907b205040398b8709d723fc3eb44e98e621a64273c86d0e4113963f0881710da1b9a1ecc77909ca1daa0b8c0ad07f60f640d0410386fe040c0b840d181a2047a272c3a508960f1a271c579026225ba225c1490895135e0d281a3016a2d02262c70f109a1eaa260c1dd0b1620642b08104895b07742c5882085271c3c3da84ad0f5d026604c81a085070a0c1498859135d12d64e98a2503762af2141c9d10506288a14ac9e715d60a545724205939a06ec55240b381660812244cbdf09c62cda23bc6990db21abc37388670dc10c8623488b685bb205c3fb857d101d07be1908788838b07140f78200835b285c51381ad14a1071637282dd0dce1b640e2869888a3120420c440f824e2cfc0364407806200e448643d7827204821d8c26904650ac620783c6846f052c47f419f891222440d840df87ae067c06f8406821f043c4d84223802608da102c22308ea0abc1024223844a0ec4102822305610f8e0b4845c8363286c54181b115490f661ec8bca84d70f8c23b8450846b068411a81a3013209ac4304297852e22e2228c8ef14710b4e1698aa087c729344768a32852f0f8c14b845087c70f8c56c44ad829223fa1bdc229112108061bd82008933032c59f8bb6891306a40db8891152111de14b828b148111ce49281ad123511b60fa8906833f28f45028a3b033e284a105c20b0a0a143c24384a708da25944b3896b12fe2572236cbed00f2017c500437b86f629340d48a9888a7114c22cc459035a22b222cca9703522922229cab7150a06c45114451851a2b320e8c00302cd04b651289a90222257a068c38303a20344096444f807200c4488444d82d2116a00ac01509f1009614b844700490d7e092825902410d0e02a814b140e14aa11cc34304710096012850c858b11bc1af41db841a076c162444b8296051434a40258abe0092148cab7153e0a44556444981320692196c229007d09fe13f832d030e05f4535427f84fe291a115c22b175d10fe4aa8b2704c910e644588e284ff28140c08a22840f07ac13f8469040d10c61d283c6885b02d40ec41a78132069a212c95b021e268a211c1af150510864ee89e50516279a209c185133d0eb644f8abe84c70ca41d6424d849a098c0c585548663) (ReplayFast.packedGroup 6 0x914550812b007e0a7441482471572236418882d280670d44267853109a212942658487068200cc554811100be0dc403b8bf3184a2bec1ca809d028603cc1d1811909762c2a092c0b3002e289c04381d703762b0405883d116b20c6c1fb411d84aa2a8412c8ab90532307a06bc03d0915035606a80d70921033e0678c2482070c841ba40e786320ad200ec055003900661168018819b0ca41e683d107dd022e13f8beb049901ae17c808680cf0e8c033402d805a26aa033c47f0775011604d80450f26203c0f480cb05fa021a022c04510561bd4423848101d61d32022c74d04de20ec37a814702120a5404d8847090214b424785430a9201445968aff171e226c5cf816502fe060c40f8815185e21241d38840803b052c295836d01cd000e00e800280330ab40354017807a08aa001c27100060924129825b04ae005c04580cd05820114180801902060d641504019855e06c42b9813915ee0dac00c80670665033604580cd06dd022e138808b0007005c001832281c70d5c196408b84a60e64160808b039a0a6c12d835c8117055c141832501960bec04540cd85820112001c00304ce05ea04cc2810415022e00b83e280d7087410f8325097d01a60808b95007a0492032c52717560642029c17f0316073a01ec25b007a019408e806b00d209fc0668053107209bc134825505b501ae05681f702e201ac04c4065857a0194071812280cb00f403282c104de022a0e3c9b3134a021c4d389ad038e09d20d3c02307e90606159898682070a5c18f826a8167040c44f406b80d602ca004c14f0011047e01d811e8153005c054412f83f60d2a08bc18103cd03a62a38545096212e4074812f022d063e0d382630312061449f401f83da007a00dc1d1061e247c01589608027004c00d8223031d0afe0fe80dc81d703ac3ef420b88c6082a13cc6cb0f821c7413c856681371f4404d87b485431f2c3d887bd0ac21c5a140c2810a1509b60888a26836311d4157826c831b0eb40818413149d040e0c381b081bb00ac19a838880070e641cb801708aa096c137824904a6000c0c682e704da0a8415f857306b20daa001c25b0006115c08182c101960372060c0c107e500de01d8406805b00e401b802c856f032c04342038f4a1b041b387b48373091455540a5836a06dc052417b8372080c0bd419f833e1cfc20587528417032c05241d1806a00c401d89028183074438180c1018a1caa0e8c0c101861dd2048c09109c1069e4858903030e24120b3c6cb034e1b0a08fc02f1149010e02182f105ca1bea07ec32b064d008e5f78b6b06360f4421b80228007115c12d812900062cfc621400383a2115c12d812915f2007400180170692115422b83cf05822d1c07e82b702cd000e22a81d1023e0d24105845704b604a400e821315f20b0415a835906d615cc001826704390a6e0e687d50dba21b440241d187960d241fb41a789021a5c0a480d903a2151c2b581a70d9a0a6c04a88570d8d0a6e42186c905c21b1a0d3c405034d074624081490a821b020d3c3a90d8d05ee1a4839703a104fe01a833f041904ce09f81a681ff03fc09240eb80aa051c2a3854909622bfc075813302f50a5639187ef0fb215843f2427d871e22da135c29b052a029414689e4849f07a405f8086821f25b40878a2682eb09f40ba41e183d20314043417b828e2e0209ac4d716a9022e008808b0735046e44c836904d5021e4d48087139a04d44eb8255048a09444a889cf0222274a043c911135227541148087026a275c0bd89b9042e141c2ad85050452053419f81f9068a0d5c0b1811b07160f7a0bdc37b13a904d612989d5139a26a44dc8911042e143c2698313089e0534283855b093e141424384d504520ce41c38881008e0bac6108c29023622540f0847f080a03640418135087e05ec4a8824f178e273c1bc89bc82f705ec2444135828e11fc282800517ce309c45a8955026a15b2046c04101190e761ce83ab1456062456143ab830a062c529439d92e226840c3898c85672a7c55a803f144502ce05982b28713017c1b88bb086ff1014228432d86722ea2188c3cf17c90be617c818702f226fa17cc9b3030226920bec17d115509d619f827485d708a441f429b852a0a6c1478ae8801307ec004421187ae08420bec2eb030e05f2175c9ff0302286a131c90304c6248a112c0ed168105a61d2819282cf059c0b4822508bd0b1617c80b882230d0408841f788ea07da150c37f16b1076e19a81da842b0d34188410387a2040a0b1c04700620cfc10b822906ae141441f84b301ee085426a83b5028e19d4610412b8312307a052c91713da02944da411180be0d4415083710312044417582c4814b26ec1c480a512b2015c12a89de814b0e240178c2d0996121c19d839d13de029419689de814b09144f1837100be0444162823d04a20bac4f5405786ae011c0178c2d099613540b184cd0ab6134424e833b0452300c02b80a503de11fc095439d871200bc61684d109be085c12989de87130e244ac818513b10e261c4825b13dd0e260c389d8869701245fc8be6833b10a40ce8bac80db09f40368120868f10944f942ab80821d5a10cc34701ee030c04341358a7204d461582aa83cf017458384a30a622b5403c81e7183107ce4a68ad904522bba0f7c047070104460198bf718a101161a5801d008a))) (q (q (ReplayFast.packedGroup 6 0x1494596814903ea0e9444b80370dbe22ec5c788e50112226c0b280db092a089436d400590da1c84436802500aa001401b87d6800b0014471854915fe000c5cf82bd00a5001601286e5009a0e3415288e310da150c2a4852515fe15a42738055006e1f5c1328b9f11d6019c0c48be7000a00c404b403784de0a6a012c6e5004a00dc34c40258dca0134048818b0049014e038824c803b0074373814b090603bc5c687e0809b007402686e7029601ec47f8052809b013416f800308c20f7404286cf07aa1a62042c09d0dc901ee02682df000601ec23086e507ba021436e809d829613841e3854708d615dc22840858dca0da421383b680f70074373805d0dca0da421c404d80f601340a5848316c22e3437280a10fa901ee0268b610296120c5c68943074609bc3eb405384de202a026c6e501421b7415383a304de1b7a00ec04d0882007434c838f029210c4367404d84de013436f869907460524079827c809b110400e808504de0e3c029846500f60134372407b85be052c396872f01a201c45ca4053871e052c372804d0e5a1c8402980d0809b120c0a5852d171a13aa00ec38f010a052c03d804d05be0964232827d020607942348b610a8614ec0a58483171a00745ad81210ffa1fec04e80ed0191007605d87d509060074390409d8ff20074394404d80f60e3c04284830006013409480bb013e027423281851495027604e8802813f000c4ce880307861cba026c07b04e2097c1c7800300e20954125804d013e0b8c3ed409f871e120c0a5827d0ade2b8c4b7808f15b60e7c03f823b042d01ee13880850006040417b823f16d2027c03d8be306bd027e17b810101e204a2042c0850ef603d4176809e81eb120c0a58b61171a1daa042c073062a021440982e505121f82042c085062a08fc07a87ff087a2c7c47e40f5862a078c07a854c810b0c540398483101602144b780f585de2042079c2ed0dc103c616c81c904b903be295873281ab04f405840d39086091c0698433049609bc121403b807601763f586f1006621b43e340598106051c0a8402b82be00aa027c3a5010607d40a58795119621b42188367016a150c2a7804f00a22cb459b852706e6017406a80f500b2074a06ac705092a308406a84da80b3020c02c4065808e00aa02cc0f101de0192015c37300ba00ac02c8261092e126c58b84c9022e06740b640e988120c2206fc2bb012d03760018330815702ac61140d780060c32069c00308bd00660018018806300c413b40c7829e037205cc14101d102d6460897881671cdc3d140af828a0d4a055c257037d02861b4888c813f20440228777062a1b8204ec01d0e5d025e0068a1a80fb032c127403781f61b62016c037023e00b203bc1a9138501d614487a480bf224458c83bc807300e4498802504a624fa012c0391262091449a8025120a017c49d81111239017e01c8251126100e601c891c8093017c5f9810906e2141428484870a6208f405582c3187d00e601280390006063a01cc209004a2414004803909a2134c26f8891183e0a7441480491276095c123893f023224d2024c025120a01f404b8299128201dc043403b871e00ca012c02500ea2472012c00904aa00944988be905b9009612d893f123a09641258255127624d4498838306e200ec16e815b010e009402488290516250403bc311126d01d600b8087037606bc4a0892b10f202d41af801480c707e42c7813e809324cc12a80d280730cec1898c51120900ce1608039008a20143a480c300661e1c001830d106a1bb40a3804510660e4440d403980661e1c01c880507ea008c5e1881d03ba026a01cc749008a20140618003010e002410983f50dda110449c8ab5153e01440ed4033900a00cc0f4809a8067011440280c502120ada00ccbc300461182007c14f057d0036511800d04aa257a006c00900e224741298245046209445148a1f144a0cd41b8800f1892312c18e8a2b08c2111c006882f00320a3451080af172a0a1a006c227143a2f945108c13051a0f0428f800d0ac60d8c1f64019888e0dc402f878b0de220bc03982e90ea20cf2007c2531452091450f837100be07f41288a25046224740158071010e04a409680190066288425084af0142304c1478075018e148c02a804f0bce003a00cca29143e257c01c8019001100e6024895f143e017c015851b0a3a144c01c809f141e0a1415282ad143a2f9c0044049808e27ca01cca1f03fa12340a789f280330dc402f81fd066a00ac612809d04be0b0c00c80b9143a283c024835502a6027c248812f098e0a9406f403386e2017c0fe802b090e304c612809d1442097c161801901722874507804902a6201a004c93d001201c40018abf0166289c0198ab901e62a8460684d3048e046455440338072021c0048071006500e60018abf001203cc55082990256289a019c003006500264c4824b00ee002451380d7010e04740018abf0012049412c8ab90706289a004c2590012005c0434009957229bc0018abf1552233401c82990a1a141428484870a620de45fa82cb05920cbc58b8063067e0dc41c980ab02da05ac1d1844501122c2c58d856d0aca140459684f71176064c5ec83c5001104662878523027e088406740f381e6094c55f40f384aa094455c8989048a09b4554407784aa2a82019c9890176289c55f818d0066) (ReplayFast.packedGroup 6 0x255a01ac02b000a021c0ec8001058100760158005014a081401c8087021a298402382190056000c00280a506fa00fc0898039041e01840218001003a093c00581c2806308841604025804a021a013c027036a08ca013c077010d00960d78a58803b096423040198032009c38e4019804a00644368007803a001c01887f4803b001c0028725003a1dc442187f10fce036414a80c305c20c1a00ec7250fe6120c002804b0f51001e002801d006a001a025c00303d21d9416f874f049e00ac04540358902052c075829507ce030c33a87a700021f8a00ec6d500621b5c14a86bf000a000c01a8c2300a61ab40f4801c806b1b440ee84bd00861ab2018c0310daa1afc369838f000a0f940f58043015e1ab2018c0350fe6052c3d48031071e1fcc1e3826f034500d601a800507ca001c29685610a8a15242b88569040e1e9a003c007052900d6002809b03d6075414a402b8582000c00b80cb00aa0fd4065801700060b040008221000a02ec06b8231045e124c00d804b024e00ac09d8201048e083428284d50136001444881ad046e057425980f7028e00d407182d508fe0a0433a403593f627e401a895a8097032c1118049815a07dc0258170806b143c253803500910006021800100c609bc22580650f2a0ac42a385430a9213bc5968aff00ba1db443686b280bb019c436805d0ee1019e3568b8f1136059403386b080bb21b44758b9f052a062402e40658ede1e7c3c786b909c2150c5968b8f11360594033878080030194000810480cf000c005833080030064039802510da120c17780b509c6023c040807f000202f411085bb0b7e0982032c04300fa0012031c6ff0e1221b400c40438086000c1988211044605bc0b980ad06520692021c063002e010a031c00b17d60954001817d000a002c5f5801704aa01c40018239005a01ac07e8493046a011c281858306be075c07b8505028e03b4071883f06c2039426a846d02c101760de800480ab034c0e540458006011417a404d800627244d38189129d01160c382d68067245411489e0806300cc022800b0061011600182c10499010e02780310077084406e403180062fac12a8030806720b401d80430dde052c019848316c22e343f4403b8dde052c336866b006600ec02e82ed0ade09f408183a1073e0cdc1f0831680870b8417788310f1210d41818270806308e40be8229065e002454081790b11002e005803d009d002e083801515e60014026803100160064012870700861cdc3854043803207a42a6400b8896093c00586bd0d76010c0f583ae8017093c001804500c607ac1f28055010e002c1c78a29035e2b0c43c8a8a80c71dcc43687a080ab07ac17f404581c202cc3cf4031809a01c404a803102ce2f44022405380462f0a026c0ab019a04d45d080a2808b026c05f80b916c100de1fa8098806301c438680190106026c1d2814b12fa0a2400184a915fe0b7c3a78b2d0a921c7c0c88bd702ca30bc38c402b85ee01a2012c045004a1d62013c717004b001c002401d85520ada00cc0050d4e1a7c003c00709020f9c00c86a10d362df42bd85750a7213c401382410d46065447e853e80330f9c0188007033e00940294007803a0f9c01b80070176013400c802507fa039c09b835e804b12041f384510af6152c01582e1060900660268053004a00641628bc2804b01340298273108601540a580250eaa1d1417088550a7a15aa02ac4810d3a1a8c07c82e1085e0b4429d827a804b12041f3814b082e238c08d836506c2151c2a185490a6a15dc29d856906fe1144012846708d60ffc17082d1059e0ee414f885502620dc42e3806312dd014e00e83e7006f1a5438488e30a8e15dc1bf8700806300dc2a3857706fe00c2027c0ff04b22d6a026c48107ce00c41bf857b0a9600dc35482ed060900de0a588e3104e1d6a018c69b0e7a1d04176804c800f001c01b86a900620f9c24086a5060a15142a485710ad2081c34b403787ce00c40a5856b0a8e15dc1bf873d07ce00c40a5856b0a8e15dc1bf8037009b1cdc388403787ce00c40a5856b0a8e15dc1bf80070e8100c600382ed0d521d6c38f886d0e4d001e00e83e7000e0b8401587090d2a025443686fe8057210c01286a306fe2d44270402590861cea003c00309020f9c18285470a6a15dc151837f0412001c228873d033e0a4c39a82c704360ae2003c3e7003a120418285470a6a0a8c104857706fe000c5d0870100460bec5e1871102ea001a00ec2ef028a0e142a284b90956152457f80c5003a1a742c08712803b0e142a48aff0a8a12e406282ef003a1a942c0809a803b0f9c1778481028a031429981f90212032c0f086970b6a03a43864005803a00143d8401d804a001400e82e10056025442187b2805700741768030803b001437286c102960072012c02b0dc9007600285f70bf61b0400e830b0a8613dc596802504061e9403a822106c20d941d28b3708620704293804f00c900ae01580050f5500c600287b88057051417780050bee17ec360801d0616150c27b8b2d004a080c3d2807504420d841b28083166e10c40b481c1009e00aa012c01d000a1eb41b48202803b026c002c0050e621b9424080050dc61f74041814b068614b401985430a922cb457f809300e209bc4048b8f02ca0372002c0050d9e007437280050d3214b42a485690a86)) (q (ReplayFast.packedGroup 5 0x46004800d007a0014007c1b3009e08d2006c009000a004c006800f0022069c0038ba1003608841fa844110862f0c5f0817701a60cc400e805f148d00465ad80b718820dda007c009000a004c005804908a60012006c00700120014006800f069a01745b582f2801f004c0058011008200a4229400b96b602dc0d081b28013001c002800900560004007825500160f742318016801700ac0d980150016068200bc90d1346007c4d9400f800e0024000802b001e00841ee809508c60d1c087890d002e26ca010c00f001200041a7822f015200da00fc9b1002f058c4d5400f846200260038221000a00640078017001600245f5827f012a07640b3824b04aa07b448689b31356014402f400f800a00840128235003e003c611401f8012093400f4025811a00c414140218042001200fc01f012900860658376803b001c48f8a35146e27d44b08a2f142228b40ff83c9014e031a007c0b110f20ec441c40099446001e002801d005a00cc002801d008a001c0eb80090056012a003c0030926001401c80210056005c126849307ba001401f802f02b2134425284cb09aa2c5c003801d008e07bc1f88115184200940d48199032e066c4c28aa3001e2b5454e806f14d10096541898300b2016c085807880430f740018005003a009c0108047004a002c5f5804c804b0014001803b004a00d41264025803a06d40124047808e015c1c080c3041d017610a83f501960bec1ad404d80d606d40d781de808b000c12887b707ea0f3422f403984420b040224033807200cc0d4802b1259012e0d48a94808b0074414822903522a3a01fc01d14ba06a452d402583520132010c01d004a06d40104025803a0092019c01d007206d40d4890e805b001400e81b30056114a00ec02d04aa0072016c02d07a21edc00e4031869a2daa016c003000a007415580a5010e044c1be81bb04a212d408881b8803b0014001801d006200b401980ad02462c7c4b184ed0522229c0db803f15b100ce018801d000a069c0528ba4805b00740028829036e07cc4b1801d000a20a402281b500060bd41108031092600b40ac84cb090e2c7c210824704b207c4067803313b500c60018493000a001c0ca814d0062012c02e81b7163e258c00b830f073a056410784cb13222b4456f894514c613541f88c2103de04540238c2b00b101760258031003a000c00b8180809700c400e80050006001c0ca805d036a029443c81c517de02c4005812110720ec4025820f0f8a1eec04a86c50e2a254c085805880bb0014001828317de002c0c04031803a001441481b7036a01140f98963183e277200ec031034e0072025c185030e) (ReplayFast.packedGroup 3 0x60004002800d0012002c06b8023000e00ac02181d704f20da404d4007800e035c01180df05ae084c179400b8012003400283f5001e001c00582d680130034000800500120554160800700120b5c0188376801b0004006804306d5003600082c1000e000406580c1135d002e14182ab08a5002600380df00560b5c109808d08b10006003800d0002001401580090016095400783f51742110402980230356034c03680190542030c0e3400f8056003a005c005001a00ac004800b00aa0fd2006c009001a00f40088013002a0014004800d007a0dda00ac3d101aa04ca009c2590599)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15705 : (runProg 6 (evenMask 217) (s15705,get4 s15705 0) p15705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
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
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h44 h48 h84 h86 h88 h90 h92 h96 h102 h104 h106 h112
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u84 Z1425 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 Z1437 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 Z1438 84) 92) 96)
  have u94 := (R u96 (R u92 (R u88 Z1643 88) 92) 96)
  have u80 := (R u96 (R u92 (R u88 Z1649 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1650 88) 92) 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s15705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5544 u90 90) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7194 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3023 63),(R Z4266 u86 86)⟩,⟨⟨(R u15 Z305 15),(R Z6125 u94 94),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z2130 u106 106),(R Z7486 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 (R u48 Z3270 48) 63),(R Z4698 u120 120)⟩,⟨⟨(R u79 Z648 79),Z6700,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u127 (R u79 Z2446 79) 127),Z3613,(R (R Z4908 u76 76) u91 91)⟩,⟨⟨Z1085,(R Z6960 u94 94),Z1085,Z1085⟩,(R u113 Z2739 113),Z3874,(R Z5135 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5691 u106 106) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1818,(R (R Z7242 u82 82) u94 94),Z1818,Z1818⟩,Z3124,(R Z4352 u87 87)⟩,⟨⟨(R u1 Z415 1),(R (R Z6216 u44 44) u82 82),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z2159 u44 44),(R (R Z7694 u94 94) u116 116),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3372,(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R (R (R Z6759 u44 44) u68 68) u82 82),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,(R u113 Z2529 113),Z3668,(R (R (R Z4952 u76 76) u87 87) u90 90)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),Z7036,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R u63 Z2811 63),(R (R Z3998 u72 72) u91 91),(R Z5191 u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5844 u106 106) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u102 Z1906 102),(R Z7282 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3177,(R Z4424 u91 91)⟩,⟨⟨Z472,Z6436,Z472,Z472⟩,⟨(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R Z7731 u94 94) u116 116),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124)⟩,Z3462,(R (R (R Z4785 u72 72) u86 86) u90 90)⟩,⟨⟨(R u15 Z759 15),(R (R Z6838 u68 68) u94 94),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u49 Z2548 49),Z3756,(R (R Z4990 u76 76) u91 91)⟩,⟨⟨Z1356,(R Z7096 u94 94),Z1356,Z1356⟩,(R u49 Z2920 49),(R (R Z4066 u76 76) u90 90),(R (R (R Z5350 u86 86) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5988 u68 68) u94 94),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1990,(R (R Z7352 u83 83) u94 94),Z1990,Z1990⟩,(R (R Z3229 u94 94) u128 128),(R Z4506 u124 124)⟩,⟨⟨(R u15 Z531 15),Z6580,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u48 Z2349 48),(R (R Z7788 u44 44) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3524,(R (R (R Z4819 u72 72) u90 90) u106 106)⟩,⟨⟨(R Z940 u20 20),(R Z6907 u82 82),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2652,Z3817,(R (R Z5075 u86 86) u91 91)⟩,⟨⟨Z1507,(R Z7149 u116 116),Z1507,Z1507⟩,Z2971,(R Z4138 u91 91),(R (R Z5430 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5563 u90 90) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1712,(R (R Z7199 u82 82) u116 116),Z1712,Z1712⟩,(R u63 Z3031 63),(R (R Z4308 u86 86) u124 124)⟩,⟨⟨(R u15 Z320 15),Z6140,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z2135,(R (R Z7585 u94 94) u116 116),Z2135,Z2135⟩,Z3319,(R (R Z4722 u120 120) u124 124)⟩,⟨⟨Z671,(R (R Z6726 u44 44) u68 68),Z671,Z671⟩,(R u48 (R (R Z2477 u44 44) u47 47) 48),Z3635,(R (R Z4918 u76 76) u120 120)⟩,⟨⟨Z1095,(R (R Z6989 u94 94) u116 116),Z1095,Z1095⟩,Z2755,Z3881,(R Z5155 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5769 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1834,(R (R Z7246 u82 82) u94 94),Z1834,Z1834⟩,(R u63 Z3137 63),(R Z4366 u87 87)⟩,⟨⟨(R u65 Z434 65),(R Z6256 u83 83),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z2210 u44 44) u47 47),(R (R Z7709 u94 94) u116 116),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3392,(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z6791 u68 68),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,(R u113 Z2534 113),Z3688,(R (R Z4967 u76 76) u90 90)⟩,⟨⟨Z1293,(R (R Z7042 u82 82) u94 94),Z1293,Z1293⟩,(R u63 Z2821 63),(R Z4030 u72 72),(R (R (R Z5325 u86 86) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5851 u106 106) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z7286 u44 44) u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z3196,(R Z4448 u91 91)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z6516 u44 44) u94 94),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z2303,Z7742,Z2303,Z2303⟩,Z3467,(R (R Z4794 u72 72) u86 86)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R u113 Z2572 113),Z3761,(R (R Z5018 u76 76) u120 120)⟩,⟨⟨Z1464,Z7105,Z1464,Z1464⟩,(R u49 Z2932 49),(R Z4074 u76 76),(R (R Z5398 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6008 u68 68),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u104 Z2010 104),(R Z7434 u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u63 Z3238 63),(R Z4564 u106 106)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z6612 u44 44),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z2355,(R Z7836 u44 44),Z2355,Z2355⟩,Z3540,(R (R (R Z4831 u72 72) u91 91) u106 106)⟩,⟨⟨Z1038,(R (R Z6912 u44 44) u82 82),Z1038,Z1038⟩,Z2664,Z3829,(R Z5087 u86 86)⟩,⟨⟨Z1517,(R Z7166 u44 44),Z1517,Z1517⟩,Z2982,(R Z4164 u106 106),(R (R Z5471 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5571 u90 90) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1737 u38 38),(R Z7217 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z3068 u91 91) u124 124),(R (R Z4318 u87 87) u91 91)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6164,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z2144,Z7596,Z2144,Z2144⟩,Z3325,(R Z4730 u124 124)⟩,⟨⟨Z689,(R (R Z6737 u68 68) u94 94),Z689,Z689⟩,(R u49 Z2514 49),Z3642,(R (R (R Z4939 u76 76) u86 86) u91 91)⟩,⟨⟨(R Z1153 u24 24),Z7000,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R Z2774 u38 38),Z3950,(R Z5173 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5781 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u104 Z1855 104),(R (R Z7252 u44 44) u82 82),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u127 Z3151 127),(R Z4376 u90 90)⟩,⟨⟨(R u65 Z446 65),(R Z6280 u83 83),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z2230,(R (R Z7723 u44 44) u94 94),Z2230,Z2230⟩,Z3434,(R Z4756 u72 72)⟩,⟨⟨(R u15 Z732 15),(R (R Z6829 u68 68) u94 94),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u113 Z2538 113),Z3703,(R (R (R Z4976 u76 76) u90 90) u120 120)⟩,⟨⟨Z1297,(R (R Z7050 u82 82) u116 116),Z1297,Z1297⟩,(R (R Z2855 u87 87) u120 120),(R (R Z4044 u72 72) u124 124),(R (R (R Z5333 u86 86) u90 90) u106 106)⟩⟩,⟨⟨⟨Z152,(R Z5874 u68 68),Z152,Z152⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z7291 u82 82) u116 116),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3201,(R (R Z4460 u91 91) u120 120)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z6532 u94 94),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z2318 u47 47),Z7758,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3495,(R (R Z4801 u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6890 u94 94),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2594,Z3765,(R (R Z5041 u76 76) u106 106)⟩,⟨⟨Z1491,(R (R Z7123 u44 44) u94 94),Z1491,Z1491⟩,(R u113 Z2947 113),(R (R Z4114 u76 76) u124 124),(R (R (R Z5415 u86 86) u120 120) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z6028 u68 68),Z247,Z247⟩,⟨(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120),(R Z7442 u94 94),(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120),(R (R (R u104 (R Z2081 u72 72) 104) u112 112) u120 120)⟩,(R u127 Z3254 127),(R Z4644 u124 124)⟩,⟨⟨(R u15 Z621 15),(R Z6656 u44 44),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u48 Z2364 48),(R Z7848 u44 44),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3572,(R Z4867 u72 72)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),(R Z6916 u82 82),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,(R u49 Z2706 49),Z3847,(R (R Z5100 u87 87) u124 124)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7173 u82 82) u83 83),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R (R Z3012 u106 106) u124 124),(R Z4184 u124 124),(R (R Z5501 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5591 u91 91) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1796,(R Z7226 u82 82),Z1796,Z1796⟩,(R (R Z3094 u28 28) u44 44),(R Z4340 u87 87)⟩,⟨⟨Z406,(R (R Z6192 u82 82) u94 94),Z406,Z406⟩,⟨Z2154,Z7629,Z2154,Z2154⟩,Z3352,(R (R (R Z4737 u72 72) u76 76) u90 90)⟩,⟨⟨Z694,(R (R Z6749 u68 68) u82 82),Z694,Z694⟩,(R u113 Z2525 113),Z3661,(R (R Z4947 u76 76) u86 86)⟩,⟨⟨Z1238,(R Z7029 u44 44),Z1238,Z1238⟩,(R u102 Z2796 102),(R Z3980 u72 72),(R Z5184 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5818 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1893 u38 38),(R Z7256 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u127 Z3162 127),(R (R Z4410 u90 90) u120 120)⟩,⟨⟨(R u65 Z452 65),Z6336,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z2241,(R (R Z7727 u94 94) u116 116),Z2241,Z2241⟩,Z3452,(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z6834 u44 44) u68 68) u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u49 Z2544 49),Z3722,(R (R Z4985 u76 76) u91 91)⟩,⟨⟨Z1307,(R (R Z7057 u83 83) u94 94),Z1307,Z1307⟩,(R (R Z2883 u24 24) u40 40),(R (R Z4060 u76 76) u86 86),(R (R Z5339 u86 86) u90 90)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5930,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z7321 u83 83) u94 94),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R Z3224 u128 128),(R Z4486 u106 106)⟩,⟨⟨(R u15 Z518 15),Z6556,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2343,(R Z7762 u44 44),Z2343,Z2343⟩,Z3501,(R (R (R Z4813 u72 72) u90 90) u91 91)⟩,⟨⟨(R Z887 u20 20),Z6900,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u49 Z2610 49),Z3793,(R (R (R Z5054 u76 76) u120 120) u124 124)⟩,⟨⟨(R (R Z1497 u94 94) u95 95),(R Z7127 u94 94),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u113 Z2956 113),(R Z4127 u86 86),(R (R (R Z5424 u87 87) u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6104 u82 82),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z2089,(R Z7479 u44 44),Z2089,Z2089⟩,(R u63 Z3265 63),(R (R Z4664 u106 106) u120 120)⟩,⟨⟨(R u15 Z634 15),(R (R Z6680 u44 44) u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2384,Z3591,(R (R Z4888 u72 72) u106 106)⟩,⟨⟨Z1081,Z6940,Z1081,Z1081⟩,(R u49 Z2719 49),Z3861,(R (R Z5112 u90 90) u120 120)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7180 u82 82) u83 83),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R (R Z3016 u90 90) u106 106),(R (R Z4258 u86 86) u90 90),(R Z5522 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5546 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7196 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 Z3024 63),(R Z4294 u86 86)⟩,⟨⟨(R u15 Z308 15),(R Z6128 u94 94),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z2131 u106 106),(R Z7578 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 (R u48 Z3272 48) 63),(R Z4700 u120 120)⟩,⟨⟨(R u79 Z658 79),(R (R Z6714 u68 68) u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u127 (R u79 Z2447 79) 127),Z3620,(R Z4911 u76 76)⟩,⟨⟨Z1086,Z6961,Z1086,Z1086⟩,(R u113 Z2744 113),Z3875,(R Z5150 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5692 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1821,(R (R (R Z7243 u44 44) u82 82) u94 94),Z1821,Z1821⟩,(R u63 Z3127 63),(R (R Z4360 u87 87) u120 120)⟩,⟨⟨(R u1 Z421 1),(R Z6220 u82 82),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z2162 u44 44),(R Z7695 u94 94),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3375,(R (R Z4746 u72 72) u76 76)⟩,⟨⟨(R Z719 u80 80),(R (R Z6762 u68 68) u82 82),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u113 Z2530 113),Z3670,(R (R (R Z4959 u76 76) u87 87) u106 106)⟩,⟨⟨(R (R Z1283 u90 90) u91 91),(R (R Z7037 u82 82) u83 83),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,(R u63 Z2814 63),(R (R Z4000 u72 72) u91 91),(R Z5192 u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5845 u106 106) u124 124),Z88,Z88⟩,⟨Z1923,(R (R Z7283 u44 44) u82 82),Z1923,Z1923⟩,Z3182,(R Z4432 u91 91)⟩,⟨⟨Z475,(R Z6496 u94 94),Z475,Z475⟩,⟨Z2295,(R Z7732 u94 94),Z2295,Z2295⟩,Z3463,(R (R (R Z4786 u72 72) u86 86) u91 91)⟩,⟨⟨(R u15 Z760 15),(R (R Z6843 u44 44) u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u49 Z2549 49),Z3758,(R (R Z4995 u76 76) u106 106)⟩,⟨⟨(R Z1364 u28 28),Z7097,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u49 Z2921 49),(R (R Z4068 u76 76) u90 90),(R (R Z5351 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5992 u68 68),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z7361 u83 83),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u63 Z3233 63),(R Z4508 u124 124)⟩,⟨⟨(R u79 Z551 79),(R Z6584 u44 44),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u48 Z2351 48),Z7813,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3536,(R (R (R Z4823 u72 72) u90 90) u120 120)⟩,⟨⟨(R Z941 u20 20),(R Z6908 u82 82),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2655,Z3823,(R (R Z5081 u86 86) u106 106)⟩,⟨⟨Z1508,Z7151,Z1508,Z1508⟩,Z2977,(R Z4140 u91 91),(R (R Z5433 u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5565 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1734 u38 38),(R Z7200 u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u63 Z3037 63),(R Z4310 u86 86)⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z6148,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z2141,(R Z7586 u94 94),Z2141,Z2141⟩,Z3320,(R (R Z4724 u120 120) u124 124)⟩,⟨⟨Z679,(R Z6729 u68 68),Z679,Z679⟩,(R u48 (R (R Z2478 u40 40) u47 47) 48),Z3637,(R Z4920 u76 76)⟩,⟨⟨Z1096,(R Z6990 u94 94),Z1096,Z1096⟩,Z2757,Z3884,Z5156⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5771 u106 106) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u104 Z1845 104),(R (R Z7247 u82 82) u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u63 Z3138 63),(R Z4368 u87 87)⟩,⟨⟨(R u65 Z437 65),(R Z6264 u83 83),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7711 u94 94),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3395,(R (R Z4752 u72 72) u86 86)⟩,⟨⟨(R u15 Z727 15),(R (R Z6807 u68 68) u94 94),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u113 Z2535 113),Z3697,(R (R Z4969 u76 76) u90 90)⟩,⟨⟨Z1294,(R Z7043 u82 82),Z1294,Z1294⟩,(R u63 Z2826 63),(R Z4032 u72 72),(R (R (R Z5327 u86 86) u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5852 u106 106) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7288 u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3198,(R Z4450 u91 91)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z6520 u94 94),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z2304,(R Z7743 u44 44),Z2304,Z2304⟩,Z3488,(R (R (R Z4797 u72 72) u86 86) u124 124)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z6876 u44 44) u68 68),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,(R u113 Z2573 113),Z3762,(R (R Z5037 u76 76) u106 106)⟩,⟨⟨Z1465,Z7106,Z1465,Z1465⟩,(R u113 Z2940 113),(R Z4076 u76 76),(R (R (R Z5401 u86 86) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6012 u44 44) u68 68),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u104 Z2013 104),(R (R Z7439 u44 44) u94 94),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u63 Z3241 63),(R Z4581 u124 124)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z6616,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z2358,(R Z7845 u44 44),Z2358,Z2358⟩,Z3542,(R (R Z4842 u72 72) u106 106)⟩,⟨⟨Z1046,(R Z6913 u82 82),Z1046,Z1046⟩,(R Z2670 u20 20),Z3830,(R (R Z5088 u87 87) u90 90)⟩,⟨⟨Z1518,Z7169,Z1518,Z1518⟩,Z2984,Z4172,(R Z5472 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5580 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1762 u106 106),(R (R Z7222 u44 44) u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z3073,(R (R Z4320 u87 87) u91 91)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z6168,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z2145,(R Z7618 u44 44),Z2145,Z2145⟩,Z3326,(R Z4732 u124 124)⟩,⟨⟨Z690,(R Z6738 u68 68),Z690,Z690⟩,(R u49 Z2518 49),Z3644,(R (R Z4940 u76 76) u86 86)⟩,⟨⟨(R Z1154 u24 24),(R Z7022 u44 44),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R Z2776 u38 38),Z3954,(R (R Z5175 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5786 u120 120) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z7253 u82 82),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R u127 Z3152 127),(R Z4384 u90 90)⟩,⟨⟨(R u65 Z447 65),(R Z6288 u83 83),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2237,(R (R (R Z7724 u44 44) u94 94) u116 116),Z2237,Z2237⟩,Z3436,(R Z4760 u72 72)⟩,⟨⟨(R u15 Z735 15),(R (R Z6830 u68 68) u94 94),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u113 Z2540 113),Z3708,(R (R Z4978 u76 76) u90 90)⟩,⟨⟨Z1298,(R Z7051 u82 82),Z1298,Z1298⟩,Z2860,(R Z4046 u72 72),(R (R Z5335 u86 86) u90 90)⟩⟩,⟨⟨⟨Z154,Z5882,Z154,Z154⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z7292 u82 82),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,Z3203,(R Z4466 u91 91)⟩,⟨⟨Z512,Z6540,Z512,Z512⟩,⟨(R Z2319 u47 47),(R Z7759 u44 44),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3496,(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6891,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R u49 Z2596 49),Z3767,(R (R Z5045 u76 76) u124 124)⟩,⟨⟨(R (R Z1494 u94 94) u95 95),(R Z7124 u94 94),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u113 Z2952 113),(R Z4118 u76 76),(R (R Z5417 u86 86) u124 124)⟩⟩,⟨⟨⟨Z261,Z6032,Z261,Z261⟩,⟨Z2083,(R Z7443 u94 94),Z2083,Z2083⟩,(R u127 Z3255 127),Z4648⟩,⟨⟨(R u15 Z622 15),Z6660,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2373 u38 38),Z3575,(R (R Z4884 u72 72) u106 106)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),(R (R Z6921 u83 83) u94 94),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,(R u49 Z2707 49),Z3854,(R Z5101 u87 87)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7177 u82 82) u83 83) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R Z3013 u90 90) u124 124),Z4188,(R (R (R Z5506 u87 87) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5614 u91 91) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1799,(R (R Z7238 u82 82) u94 94),Z1799,Z1799⟩,(R (R Z3095 u28 28) u44 44),(R (R Z4344 u87 87) u106 106)⟩,⟨⟨(R u1 Z408 1),(R Z6196 u82 82),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z2155,(R Z7688 u94 94),Z2155,Z2155⟩,Z3353,(R (R (R Z4738 u72 72) u76 76) u91 91)⟩,⟨⟨Z695,(R (R Z6751 u68 68) u82 82),Z695,Z695⟩,(R u113 Z2526 113),Z3663,(R (R (R Z4949 u76 76) u86 86) u120 120)⟩,⟨⟨Z1239,(R Z7030 u44 44),Z1239,Z1239⟩,(R (R Z2801 u86 86) u120 120),(R (R Z3986 u72 72) u86 86),(R Z5185 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5820 u106 106) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1894 u38 38),(R (R Z7267 u44 44) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z3163 127),(R Z4418 u90 90)⟩,⟨⟨Z459,Z6344,Z459,Z459⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z7728 u94 94),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,Z3455,(R (R Z4766 u72 72) u124 124)⟩,⟨⟨(R u79 Z750 79),(R (R Z6835 u68 68) u94 94),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u49 Z2545 49),Z3733,(R (R Z4986 u76 76) u91 91)⟩,⟨⟨Z1308,(R Z7067 u83 83),Z1308,Z1308⟩,(R (R Z2884 u24 24) u40 40),(R (R Z4061 u76 76) u87 87),(R (R Z5342 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5934 u44 44),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z7327 u44 44) u83 83),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R (R Z3225 u94 94) u128 128),(R Z4488 u106 106)⟩,⟨⟨(R u15 Z519 15),Z6564,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2345,Z7764,Z2345,Z2345⟩,Z3505,(R (R Z4814 u72 72) u90 90)⟩,⟨⟨(R Z888 u20 20),(R (R Z6901 u82 82) u83 83),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u113 Z2632 113),Z3794,(R (R Z5055 u76 76) u120 120)⟩,⟨⟨(R Z1499 u95 95),Z7129,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2958 113),(R Z4130 u87 87),(R (R Z5426 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z6108 u83 83),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z2096,(R Z7481 u44 44),Z2096,Z2096⟩,(R u63 Z3266 63),(R (R Z4668 u106 106) u124 124)⟩,⟨⟨(R u79 Z645 79),(R Z6684 u44 44),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u102 Z2394 102),Z3593,(R Z4897 u72 72)⟩,⟨⟨Z1082,(R Z6941 u44 44),Z1082,Z1082⟩,(R u113 Z2727 113),Z3863,(R Z5114 u90 90)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7186 u82 82) u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R Z4259 u86 86) u90 90),(R (R Z5525 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5548 u90 90) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7197 u44 44) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u63 Z3025 63),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨(R u15 Z309 15),Z6132,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z2133 u106 106),(R (R Z7583 u44 44) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3317,(R Z4704 u124 124)⟩,⟨⟨(R u79 Z659 79),(R (R Z6720 u68 68) u94 94),(R u79 Z659 79),(R u79 Z659 79)⟩,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z3632,(R (R Z4914 u76 76) u106 106)⟩,⟨⟨Z1093,(R Z6982 u94 94),Z1093,Z1093⟩,(R u113 Z2745 113),Z3876,Z5152⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5701,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1822,(R (R Z7244 u82 82) u94 94),Z1822,Z1822⟩,(R u63 Z3128 63),(R (R Z4362 u87 87) u124 124)⟩,⟨⟨(R u1 Z424 1),(R Z6228 u82 82),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z2189,(R Z7696 u94 94),Z2189,Z2189⟩,Z3378,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z6763 u68 68) u82 82),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,(R u113 Z2531 113),Z3680,(R (R (R Z4964 u76 76) u87 87) u124 124)⟩,⟨⟨(R (R Z1285 u90 90) u91 91),(R Z7038 u82 82),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,(R u63 Z2815 63),(R Z4002 u72 72),(R (R (R Z5313 u86 86) u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5846 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3191,(R Z4440 u91 91)⟩,⟨⟨Z478,(R Z6504 u94 94),Z478,Z478⟩,⟨Z2300,Z7735,Z2300,Z2300⟩,Z3464,(R (R Z4789 u72 72) u86 86)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z6847 u68 68),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,(R u49 Z2550 49),Z3759,(R (R Z4999 u76 76) u120 120)⟩,⟨⟨Z1447,(R Z7102 u44 44),Z1447,Z1447⟩,(R u49 Z2927 49),(R (R Z4072 u76 76) u91 91),(R (R Z5380 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5996 u68 68),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z7387 u83 83),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u63 Z3234 63),Z4510⟩,⟨⟨Z567,Z6596,Z567,Z567⟩,⟨(R u48 Z2352 48),(R Z7833 u44 44),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3538,(R (R (R Z4824 u72 72) u90 90) u124 124)⟩,⟨⟨Z1023,(R Z6909 u82 82),Z1023,Z1023⟩,Z2658,Z3826,(R Z5083 u86 86)⟩,⟨⟨Z1509,(R Z7158 u44 44),Z1509,Z1509⟩,Z2978,Z4142,(R (R (R Z5436 u87 87) u91 91) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5567 u90 90) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1735 u38 38),(R Z7201 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u127 Z3056 127),(R (R Z4314 u87 87) u90 90)⟩,⟨⟨Z354,(R Z6152 u44 44),Z354,Z354⟩,⟨Z2142,(R Z7587 u94 94),Z2142,Z2142⟩,Z3321,(R Z4726 u120 120)⟩,⟨⟨Z686,(R (R Z6731 u68 68) u82 82),Z686,Z686⟩,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z3639,(R (R (R Z4937 u76 76) u86 86) u87 87)⟩,⟨⟨Z1141,(R Z6991 u94 94),Z1141,Z1141⟩,Z2766,Z3885,Z5166⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5772 u106 106) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1846,(R Z7249 u82 82),Z1846,Z1846⟩,(R u63 Z3139 63),(R (R Z4370 u90 90) u91 91)⟩,⟨⟨(R u65 Z440 65),(R Z6272 u83 83),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z2217,(R (R Z7718 u44 44) u94 94),Z2217,Z2217⟩,Z3399,(R (R Z4753 u72 72) u87 87)⟩,⟨⟨(R u15 Z728 15),(R (R Z6813 u44 44) u68 68),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u113 Z2536 113),Z3699,(R (R Z4971 u76 76) u90 90)⟩,⟨⟨Z1295,(R Z7045 u82 82),Z1295,Z1295⟩,(R u127 Z2846 127),(R (R Z4038 u72 72) u120 120),(R (R Z5330 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5867 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u102 Z1955 102),(R Z7289 u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z3199,(R Z4452 u91 91)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z6521 u94 94) u116 116),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z2313,(R Z7754 u44 44),Z2313,Z2313⟩,Z3489,(R (R Z4798 u72 72) u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6877 u44 44) u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u113 Z2575 113),Z3763,(R (R (R Z5039 u76 76) u106 106) u120 120)⟩,⟨⟨Z1470,(R Z7118 u94 94),Z1470,Z1470⟩,(R u113 Z2943 113),(R (R Z4096 u76 76) u106 106),(R (R Z5402 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6016 u68 68),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z2029,(R Z7440 u94 94),Z2029,Z2029⟩,(R u63 (R Z3247 u47 47) 63),(R Z4583 u124 124)⟩,⟨⟨Z618,Z6624,Z618,Z618⟩,⟨(R u48 Z2360 48),(R (R Z7846 u44 44) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3557,(R (R Z4865 u72 72) u120 120)⟩,⟨⟨Z1048,(R (R Z6914 u82 82) u116 116),Z1048,Z1048⟩,(R Z2671 u20 20),Z3831,(R Z5094 u87 87)⟩,⟨⟨Z1519,(R Z7171 u116 116),Z1519,Z1519⟩,Z2986,(R Z4178 u120 120),(R (R Z5486 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5584 u90 90) u120 120) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1788,(R Z7223 u82 82),Z1788,Z1788⟩,Z3082,(R Z4322 u87 87)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z6176 u82 82),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z2146,(R (R Z7624 u44 44) u116 116),Z2146,Z2146⟩,Z3327,(R (R Z4733 u72 72) u76 76)⟩,⟨⟨Z691,(R Z6740 u68 68),Z691,Z691⟩,(R u49 Z2520 49),Z3645,(R (R Z4942 u76 76) u86 86)⟩,⟨⟨Z1235,(R Z7027 u44 44),Z1235,Z1235⟩,(R Z2778 u38 38),(R Z3966 u124 124),(R (R Z5176 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5787 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1885,(R (R Z7254 u82 82) u116 116),Z1885,Z1885⟩,(R u127 Z3153 127),(R (R Z4396 u90 90) u106 106)⟩,⟨⟨(R u65 Z449 65),Z6312,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z2238,(R (R Z7725 u44 44) u94 94),Z2238,Z2238⟩,Z3437,(R (R Z4761 u72 72) u106 106)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z6831 u68 68) u94 94),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R u49 Z2542 49),Z3710,(R (R Z4981 u76 76) u91 91)⟩,⟨⟨Z1305,(R Z7052 u82 82),Z1305,Z1305⟩,Z2870,(R (R Z4057 u76 76) u86 86),(R (R (R Z5337 u86 86) u90 90) u120 120)⟩⟩,⟨⟨⟨Z159,Z5914,Z159,Z159⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z7296 u83 83) u94 94),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3208,(R Z4468 u91 91)⟩,⟨⟨(R u15 Z513 15),Z6548,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z2340,(R (R Z7760 u44 44) u116 116),Z2340,Z2340⟩,Z3498,(R (R (R Z4811 u72 72) u87 87) u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6896 u44 44),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u49 Z2597 49),Z3769,(R (R Z5048 u76 76) u120 120)⟩,⟨⟨(R (R Z1495 u94 94) u95 95),(R (R Z7125 u94 94) u116 116),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u113 Z2953 113),(R Z4125 u86 86),(R (R Z5421 u87 87) u90 90)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6084 u44 44),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z2084,(R Z7448 u44 44),Z2084,Z2084⟩,(R u127 Z3257 127),(R Z4653 u106 106)⟩,⟨⟨(R u15 Z630 15),Z6672,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u102 Z2382 102),Z3579,(R (R (R Z4886 u72 72) u106 106) u120 120)⟩,⟨⟨(R Z1074 u86 86),(R Z6935 u94 94),(R Z1074 u86 86),(R Z1074 u86 86)⟩,(R u49 Z2712 49),Z3858,(R Z5105 u90 90)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7178 u82 82) u83 83),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R Z4254 u86 86) u87 87),(R (R Z5508 u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5669 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1812,(R (R Z7239 u82 82) u94 94),Z1812,Z1812⟩,(R (R Z3096 u28 28) u44 44),(R Z4348 u87 87)⟩,⟨⟨(R u1 Z411 1),(R Z6204 u82 82),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z2156,(R Z7689 u94 94),Z2156,Z2156⟩,Z3357,(R (R Z4739 u72 72) u76 76)⟩,⟨⟨Z702,(R (R (R Z6753 u68 68) u82 82) u94 94),Z702,Z702⟩,(R u113 Z2527 113),Z3665,(R (R (R Z4950 u76 76) u86 86) u124 124)⟩,⟨⟨Z1254,Z7032,Z1254,Z1254⟩,Z2806,(R (R Z3992 u72 72) u87 87),Z5186⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5821 u106 106) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1896 u38 38),(R (R Z7278 u44 44) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3164 127),(R Z4420 u90 90)⟩,⟨⟨Z466,(R Z6408 u94 94),Z466,Z466⟩,⟨(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z7729 u94 94),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124)⟩,Z3458,(R Z4767 u72 72)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u49 Z2546 49),Z3735,(R (R (R Z4988 u76 76) u91 91) u120 120)⟩,⟨⟨(R Z1314 u28 28),(R Z7071 u94 94),(R Z1314 u28 28),(R Z1314 u28 28)⟩,(R (R Z2885 u24 24) u40 40),(R (R Z4062 u76 76) u87 87),(R (R (R Z5345 u86 86) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5960 u68 68),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u102 Z1975 102),(R (R (R Z7348 u44 44) u83 83) u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z3226 u94 94) u128 128),Z4496⟩,⟨⟨(R u15 Z524 15),Z6568,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z2347,(R Z7766 u116 116),Z2347,Z2347⟩,Z3517,(R (R Z4816 u72 72) u90 90)⟩,⟨⟨Z889,(R Z6902 u82 82),Z889,Z889⟩,(R u113 Z2634 113),Z3810,(R (R Z5073 u86 86) u87 87)⟩,⟨⟨Z1505,(R Z7132 u44 44),Z1505,Z1505⟩,Z2965,(R Z4134 u90 90),(R (R (R Z5428 u87 87) u90 90) u120 120)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u86 86),Z6112,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z2104,Z7484,Z2104,Z2104⟩,(R u63 (R u48 Z3267 48) 63),(R Z4672 u106 106)⟩,⟨⟨(R u79 Z646 79),(R Z6688 u44 44),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R Z2397 u106 106) u112 112),Z3595,(R (R Z4905 u76 76) u86 86)⟩,⟨⟨Z1083,Z6944,Z1083,Z1083⟩,(R u113 Z2731 113),Z3866,(R Z5117 u91 91)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7191 u82 82) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3018,(R (R Z4262 u86 86) u91 91),(R Z5527 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5550 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7198 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u63 Z3030 63),(R (R Z4306 u86 86) u124 124)⟩,⟨⟨(R u15 Z318 15),Z6136,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z2134 u106 106),(R Z7584 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3318,Z4708⟩,⟨⟨(R u79 Z660 79),(R Z6721 u68 68),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z3633,(R Z4916 u76 76)⟩,⟨⟨Z1094,(R (R Z6987 u44 44) u94 94),Z1094,Z1094⟩,Z2753,Z3880,(R Z5154 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1828,(R (R (R Z7245 u82 82) u94 94) u116 116),Z1828,Z1828⟩,(R u63 Z3136 63),(R (R Z4364 u87 87) u124 124)⟩,⟨⟨(R u1 Z426 1),(R Z6232 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2203,(R (R Z7702 u94 94) u116 116),Z2203,Z2203⟩,Z3380,(R (R (R Z4749 u72 72) u76 76) u124 124)⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R Z6782 u68 68) u94 94),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,(R u113 Z2533 113),Z3686,(R (R Z4965 u76 76) u87 87)⟩,⟨⟨(R Z1286 u90 90),(R Z7040 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u63 Z2820 63),(R (R Z4024 u72 72) u106 106),(R (R (R Z5314 u86 86) u87 87) u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5850 u106 106) u120 120) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z7285 u44 44) u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,Z3194,(R (R Z4444 u91 91) u106 106)⟩,⟨⟨Z481,(R Z6512 u94 94),Z481,Z481⟩,⟨Z2302,(R Z7736 u44 44),Z2302,Z2302⟩,Z3465,(R (R (R Z4792 u72 72) u86 86) u106 106)⟩,⟨⟨(R u15 Z763 15),(R (R Z6851 u44 44) u68 68),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u49 Z2551 49),Z3760,(R (R Z5014 u76 76) u106 106)⟩,⟨⟨Z1452,(R Z7104 u116 116),Z1452,Z1452⟩,(R u49 Z2929 49),(R Z4073 u76 76),(R Z5381 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6000 u68 68),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u104 Z2009 104),(R Z7412 u94 94),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u63 Z3237 63),Z4512⟩,⟨⟨(R Z587 u44 44),Z6608,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z2354,(R Z7835 u44 44),Z2354,Z2354⟩,Z3539,(R (R Z4825 u72 72) u90 90)⟩,⟨⟨Z1025,(R Z6911 u82 82),Z1025,Z1025⟩,Z2661,Z3828,(R (R Z5085 u86 86) u120 120)⟩,⟨⟨Z1510,(R Z7163 u44 44),Z1510,Z1510⟩,Z2981,Z4149,(R (R (R Z5441 u87 87) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5569 u90 90) u106 106) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1736,(R (R Z7216 u82 82) u94 94),Z1736,Z1736⟩,(R u127 Z3061 127),(R (R Z4316 u87 87) u90 90)⟩,⟨⟨Z364,Z6156,Z364,Z364⟩,⟨Z2143,(R Z7592 u44 44),Z2143,Z2143⟩,Z3324,(R Z4728 u120 120)⟩,⟨⟨Z688,(R Z6735 u68 68),Z688,Z688⟩,(R u49 Z2510 49),Z3641,(R (R (R Z4938 u76 76) u86 86) u90 90)⟩,⟨⟨Z1142,(R Z6996 u44 44),Z1142,Z1142⟩,Z2768,Z3886,(R Z5169 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5773 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u104 Z1849 104),(R Z7251 u82 82),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u63 Z3140 63),(R Z4374 u90 90)⟩,⟨⟨(R u65 Z441 65),(R (R Z6276 u44 44) u83 83),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z2229,(R (R Z7720 u94 94) u116 116),Z2229,Z2229⟩,Z3412,(R (R Z4754 u72 72) u90 90)⟩,⟨⟨(R u15 Z731 15),(R Z6817 u68 68),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u113 Z2537 113),Z3701,(R (R Z4974 u76 76) u90 90)⟩,⟨⟨Z1296,(R (R Z7048 u44 44) u82 82),Z1296,Z1296⟩,(R u127 Z2849 127),(R (R Z4042 u72 72) u124 124),(R (R Z5332 u86 86) u90 90)⟩⟩,⟨⟨⟨Z146,(R Z5868 u124 124),Z146,Z146⟩,⟨(R u102 Z1960 102),(R (R Z7290 u82 82) u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z3200,(R (R Z4458 u91 91) u120 120)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z6528 u94 94),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z2316 u47 47),(R Z7756 u116 116),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3491,(R (R (R Z4799 u72 72) u87 87) u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6888,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2593 u82 82) u116 116),Z3764,(R (R (R Z5040 u76 76) u106 106) u124 124)⟩,⟨⟨Z1471,(R Z7120 u94 94),Z1471,Z1471⟩,(R u113 Z2946 113),(R (R Z4110 u76 76) u120 120),(R Z5411 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6024 u68 68),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z7441 u94 94) u116 116),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u127 Z3253 127),(R Z4640 u120 120)⟩,⟨⟨(R u15 Z619 15),Z6628,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u48 Z2361 48),(R (R Z7847 u44 44) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3566,(R (R Z4866 u72 72) u124 124)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),(R Z6915 u82 82),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,Z2700,Z3832,(R (R Z5099 u87 87) u120 120)⟩,⟨⟨Z1520,Z7172,Z1520,Z1520⟩,Z2989,(R Z4182 u124 124),(R (R (R Z5492 u87 87) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5585 u90 90) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1789,(R (R Z7224 u82 82) u116 116),Z1789,Z1789⟩,(R Z3092 u44 44),(R Z4332 u87 87)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z6184 u82 82),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z2153,(R Z7626 u44 44),Z2153,Z2153⟩,Z3351,(R (R (R Z4735 u72 72) u76 76) u86 86)⟩,⟨⟨Z693,(R Z6747 u68 68),Z693,Z693⟩,(R u49 Z2524 49),Z3649,(R (R (R Z4945 u76 76) u86 86) u106 106)⟩,⟨⟨Z1236,(R (R Z7028 u44 44) u116 116),Z1236,Z1236⟩,(R u102 Z2787 102),(R Z3978 u72 72),(R Z5177 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5817 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1886,(R Z7255 u82 82),Z1886,Z1886⟩,(R u127 Z3154 127),(R Z4402 u90 90)⟩,⟨⟨(R u65 Z450 65),Z6328,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2240,(R (R Z7726 u44 44) u94 94),Z2240,Z2240⟩,Z3439,(R Z4763 u72 72)⟩,⟨⟨(R u79 Z747 79),(R (R Z6833 u68 68) u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u49 Z2543 49),Z3718,(R (R (R Z4984 u76 76) u91 91) u106 106)⟩,⟨⟨Z1306,(R Z7055 u83 83),Z1306,Z1306⟩,(R (R Z2882 u24 24) u40 40),(R (R Z4058 u76 76) u86 86),(R (R (R Z5338 u86 86) u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5922,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z7305 u83 83),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z3220,Z4476⟩,⟨⟨(R u15 Z517 15),(R Z6552 u44 44),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z2342,(R Z7761 u44 44),Z2342,Z2342⟩,Z3500,(R (R Z4812 u72 72) u87 87)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6899,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u49 Z2598 49),Z3773,(R Z5050 u76 76)⟩,⟨⟨(R (R Z1496 u94 94) u95 95),(R Z7126 u94 94),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u113 Z2955 113),(R Z4126 u86 86),(R (R Z5423 u87 87) u90 90)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z6088,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z2087,Z7451,Z2087,Z2087⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z4656 u106 106)⟩,⟨⟨(R u15 Z631 15),(R Z6676 u44 44),(R u15 Z631 15),(R u15 Z631 15)⟩,(R u102 Z2383 102),Z3589,(R (R (R Z4887 u72 72) u106 106) u124 124)⟩,⟨⟨(R Z1075 u87 87),Z6936,(R Z1075 u87 87),(R Z1075 u87 87)⟩,(R u49 Z2717 49),Z3860,(R (R Z5108 u90 90) u106 106)⟩,⟨⟨Z1659,(R (R Z7179 u82 82) u83 83),Z1659,Z1659⟩,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z4257 u86 86) u90 90),(R (R (R Z5518 u90 90) u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5690 u106 106) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1813,(R (R Z7240 u82 82) u94 94),Z1813,Z1813⟩,(R (R Z3097 u28 28) u44 44),(R Z4350 u87 87)⟩,⟨⟨(R u1 Z414 1),(R Z6212 u82 82),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z2157 u44 44),(R (R Z7692 u44 44) u94 94),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3359,(R (R (R Z4744 u72 72) u76 76) u106 106)⟩,⟨⟨Z715,(R (R Z6754 u68 68) u82 82),Z715,Z715⟩,(R u113 Z2528 113),Z3666,(R (R Z4951 u76 76) u86 86)⟩,⟨⟨Z1260,(R Z7034 u116 116),Z1260,Z1260⟩,(R u63 Z2808 63),(R (R Z3994 u72 72) u90 90),(R (R Z5190 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5838 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u102 Z1899 102),(R Z7279 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3166 127),(R Z4422 u91 91)⟩,⟨⟨Z471,(R Z6432 u44 44),Z471,Z471⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R Z7730 u94 94) u116 116),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,Z3460,(R (R (R Z4784 u72 72) u86 86) u87 87)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z6837 u68 68) u94 94),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,(R u49 Z2547 49),Z3746,(R (R (R Z4989 u76 76) u91 91) u124 124)⟩,⟨⟨Z1355,Z7080,Z1355,Z1355⟩,Z2912,(R (R Z4063 u76 76) u87 87),(R (R (R Z5349 u86 86) u91 91) u120 120)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5964 u68 68) u82 82),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1977,(R (R Z7351 u83 83) u94 94),Z1977,Z1977⟩,(R (R Z3227 u94 94) u128 128),(R Z4502 u120 120)⟩,⟨⟨(R u15 Z525 15),Z6572,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z2348,(R Z7767 u116 116),Z2348,Z2348⟩,Z3521,(R (R Z4818 u72 72) u90 90)⟩,⟨⟨Z934,(R (R Z6906 u82 82) u94 94),Z934,Z934⟩,(R (R Z2645 u83 83) u116 116),Z3813,(R (R Z5074 u86 86) u90 90)⟩,⟨⟨Z1506,Z7136,Z1506,Z1506⟩,Z2969,(R Z4136 u90 90),(R (R (R Z5429 u87 87) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z6120,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z2108,Z7485,Z2108,Z2108⟩,(R u63 Z3269 63),(R Z4684 u120 120)⟩,⟨⟨(R u79 Z647 79),Z6696,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u127 (R u79 Z2443 79) 127),Z3596,(R (R Z4906 u76 76) u87 87)⟩,⟨⟨Z1084,Z6945,Z1084,Z1084⟩,(R u113 Z2733 113),Z3868,Z5128⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R Z7192 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3019 63),(R (R Z4264 u86 86) u91 91),(R Z5531 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15705 ok15705)
