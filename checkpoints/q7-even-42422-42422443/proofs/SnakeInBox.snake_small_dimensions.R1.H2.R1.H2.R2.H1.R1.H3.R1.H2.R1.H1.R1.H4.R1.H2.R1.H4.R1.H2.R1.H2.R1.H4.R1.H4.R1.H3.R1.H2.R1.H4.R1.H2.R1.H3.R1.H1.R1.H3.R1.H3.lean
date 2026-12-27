import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s37515 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 6376095818) (lf 57349)) (node (lf 86441664369572614215221262) (lf 900822190994817082) (lf 6789203553321033809962) (lf 86441664369572614215221262)) (node (lf 103916332548252) (lf 810733702350274588) (lf 103916332548252) (lf 103916332548252)) (node (lf 16846250155) (lf 1008916275210747976) (lf 16846250155) (lf 16846250155))) (node (node (lf 10268778631) (lf 3178857) (lf 6936804508817045258248) (lf 10268778631)) (node (lf 15637733513) (lf 123156241973344) (lf 846777891189915704) (lf 15637733513)) (node (lf 58829979639883) (lf 1116991671687872556) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443547829) (lf 1098983321566609416) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570256915) (lf 1134996725959720976) (lf 103359999082508) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 7896134284241535614992) (lf 1099005860212703324) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 9150485876150976970798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619388) (lf 105015708942372) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 84626873552489231146975240) (lf 113262784528428) (lf 828760191729549348) (lf 84626873552489231146975240)) (node (lf 35737953542169) (lf 9297978751853001097240) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 9150548930943806783542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 122607492431922) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204363) (lf 3293509) (lf 134153237332056) (lf 1204363)) (node (lf 2214830105) (lf 113262784528448) (lf 8560136020396645777450) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 981870486714056732) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1076488969238724782) (lf 9150566962934502342742) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5033287691) (lf 3424633) (lf 1098953083654275080) (lf 5033287691)) (node (lf 837765199679471754) (lf 7600743184681767469072) (lf 1044936275599753272) (lf 837765199679471754)) (node (lf 1695945) (lf 1135009369000722476) (lf 1695945) (lf 1695945)) (node (lf 2039929) (lf 105015977410572) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331474) (lf 963877532842246168) (lf 134148203970572) (lf 10182836931263069331474)) (node (lf 64325255864357) (lf 7600761203478323494936) (lf 64325255864357) (lf 64325255864357)) (node (lf 67626206978131) (lf 9150422829054728552500) (lf 67626206978131) (lf 67626206978131)) (node (lf 115457138689183988937637950) (lf 14966030372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828750302635278472) (lf 878304193596047406) (lf 101161244229668) (lf 828750302635278472)) (node (lf 1116994424628740248) (lf 7896107267041817853976) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876069) (lf 8265069188806141919290) (lf 1876069) (lf 1876069)) (node (lf 3490073) (lf 122607895134264) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 1044909887320064008) (lf 4630814725)) (node (lf 1008894837687255184) (lf 963880284506996808) (lf 828760192534904882) (lf 1008894837687255184)) (node (lf 47834058006599) (lf 8043744272225569259548) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443662515) (lf 14965833791) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 3539327) (lf 97859890610188) (lf 5301739535)) (node (lf 11142328850567594819598) (lf 819734300642869264) (lf 1044938474623008828) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 1008919572671741996) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775554745) (lf 127556167467020) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516339626117) (lf 878300893853155356) (lf 828743699860488212) (lf 99516339626117)) (node (lf 134702859460757) (lf 1008889885857513496) (lf 134702859460757) (lf 134702859460757)) (node (lf 68725987057693) (lf 9298059832039456702516) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 1004411579695415334) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 98966985769012) (lf 108857557303332) (lf 12550627467)) (node (lf 138001260109995) (lf 8265123213309972791320) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257863) (lf 981897974504865856) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 105015977639996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3178845) (lf 6789167505832317108232) (lf 11208417415)) (node (lf 1368103) (lf 113262784806990) (lf 8560181060790966075442) (lf 1368103)) (node (lf 8486466157489704943750) (lf 837765192095219756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936103172250566708) (lf 860280996443275272) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9346855575561) (lf 878304191582781456) (lf 93464394285068) (lf 9346855575561)) (node (lf 92484965266054652776169490) (lf 819734301314039824) (lf 134148203970628) (lf 92484965266054652776169490)) (node (lf 48934106587207) (lf 1135043453861691436) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615675) (lf 81370236354580) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1135014318951071772) (lf 801731996492808228) (lf 12282159251)) (node (lf 101717107957911) (lf 7600869289869380583448) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555800609) (lf 900819985864589366) (lf 53332555800609) (lf 53332555800609)) (node (lf 3187075) (lf 122606955561002) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186389) (lf 100066497396790) (lf 6936777503711955402790) (lf 103914386186389)) (node (lf 68723570860061) (lf 927827290380140572) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835915977) (lf 138546787516480) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522863) (lf 14965997636) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 134155384815690) (lf 155655)) (node (lf 1564833) (lf 963872585778118714) (lf 828755794488393770) (lf 1564833)) (node (lf 1135011022429913244) (lf 7379517370382741323804) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1957999) (lf 1135017065582559304) (lf 1957999) (lf 1957999))) (node (node (lf 10268778629) (lf 3285391) (lf 8560117987306438590472) (lf 10268778629)) (node (lf 15637880969) (lf 136350381572208) (lf 101160036368440) (lf 15637880969)) (node (lf 12175328513094792527882) (lf 900819985864507436) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147447) (lf 122605478772748) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 878297595049787416) (lf 108856349327372) (lf 12013707411)) (node (lf 31339638579221) (lf 8265123208911926280208) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882121) (lf 9150593962542034059310) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599029) (lf 12818350116) (lf 16980599029) (lf 16980599029))) (node (node (lf 84628054252200188107210760) (lf 119859854393388) (lf 97861501337636) (lf 84628054252200188107210760)) (node (lf 11511308765289750364184) (lf 8264979098121896673304) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1876163) (lf 9150593966940080570422) (lf 1876163) (lf 1876163)) (node (lf 3375377) (lf 1004418177570586674) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1099005865245966440) (lf 1597587)) (node (lf 2214797329) (lf 123156241842240) (lf 93464394498090) (lf 2214797329)) (node (lf 565315) (lf 1134992876326354972) (lf 565315) (lf 565315)) (node (lf 202318730371182) (lf 1117010363386036310) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 11476885643) (lf 3187075) (lf 74772696875016) (lf 11476885643)) (node (lf 33538124898341) (lf 684626315713904656) (lf 891816085010546748) (lf 33538124898341)) (node (lf 13893181585) (lf 123151745286188) (lf 13893181585) (lf 13893181585)) (node (lf 66528440164409) (lf 14965833740) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 86321931657363) (lf 1008913529116033048) (lf 846758097832935444) (lf 86321931657363)) (node (lf 64325524299797) (lf 702645112269930520) (lf 64325524299797) (lf 64325524299797)) (node (lf 67626072694811) (lf 963869282075672628) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105567) (lf 134148203995172) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 927837191689322542) (lf 891816085010481188) (lf 3959660571)) (node (lf 32439015923739) (lf 9150485864056349065240) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 9298167921729048674362) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 122607895281720) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 765686706262540296) (lf 1006706695)) (node (lf 352291) (lf 109958679560227) (lf 846774591044419634) (lf 352291)) (node (lf 98531217785703672605851654) (lf 9298122869240100470812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846315699) (lf 127558314950719) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 123156241842243) (lf 108856349065228) (lf 5301723143)) (node (lf 16040452267) (lf 1008885487811002384) (lf 9003056046445689634876) (lf 16040452267)) (node (lf 14430134419) (lf 1008923970718318636) (lf 14430134419) (lf 14430134419)) (node (lf 136905641238713) (lf 134148203995148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6641530511650192507012) (lf 89620667170844) (lf 9002839851673342902292) (lf 6641530511650192507012)) (node (lf 1098979476296319124) (lf 6641611576436974796824) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1567320846489067548) (lf 8043744285419708792884) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8658067521) (lf 122606687289382) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 927840490224205876) (lf 115454627168292) (lf 1286173)) (node (lf 9224227824150619963546) (lf 1008889886931681304) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16577781959) (lf 1135020364117164096) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 1044957721713770556) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3318163) (lf 765686708410073096) (lf 1122313)) (node (lf 10847144907794593103878) (lf 981902379597906006) (lf 945853784188928050) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 1008901980485435436) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980549875) (lf 860288693024784392) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971768328) (lf 900827137522073616) (lf 846774590507466764) (lf 1224996691971768328)) (node (lf 92487031319406406267060242) (lf 9150422809263519252496) (lf 108857825886278) (lf 92487031319406406267060242)) (node (lf 48934106488855) (lf 9150395804158429397038) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599027) (lf 122605479215124) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 98966985670700) (lf 91265370996772) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 810731503327019032) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 100063074844726) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260675) (lf 122606955610154) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228692) (lf 927848737836482614) (lf 8560118003799113007142) (lf 846764701413228692)) (node (lf 35738221912093) (lf 85769423519772) (lf 35738221912093) (lf 35738221912093)) (node (lf 16712016101) (lf 927851481917931592) (lf 16712016101) (lf 16712016101)) (node (lf 3277107) (lf 127558314950724) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 122609640112210) (lf 1138821)) (node (lf 1826971) (lf 1008913531397734458) (lf 828755795830571050) (lf 1826971)) (node (lf 516155) (lf 7600896313666168111132) (lf 516155) (lf 516155)) (node (lf 7584210991) (lf 9150548944137946316878) (lf 7584210991) (lf 7584210991))) (node (node (lf 110511187435657) (lf 3482023) (lf 846751502642413576) (lf 110511187435657)) (node (lf 58827831894059) (lf 1135043458626453624) (lf 1098979471933341752) (lf 58827831894059)) (node (lf 61028197556295) (lf 1116992771199516716) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130775) (lf 122606686879756) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 134148203773964) (lf 12013756563)) (node (lf 64325524299827) (lf 9150593946049359642640) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332287234073) (lf 7379517383576880857140) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249050813) (lf 122608834625572) (lf 17249050813) (lf 17249050813))) (node (node (lf 101715094462601) (lf 13087146028) (lf 1044932977064558628) (lf 101715094462601)) (node (lf 136901614297269) (lf 927825091357048856) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892547) (lf 1008908577555349562) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 1044940128856637490) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 765686706262343688) (lf 1409359877)) (node (lf 6509830161) (lf 7516741696) (lf 891806190613872682) (lf 6509830161)) (node (lf 1630403) (lf 8265042150715703230492) (lf 1630403) (lf 1630403)) (node (lf 7852679251) (lf 9298276025712291807322) (lf 7852679251) (lf 7852679251))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 1098953083654438920) (lf 80999653353768227677749252)) (node (lf 1351112876580225060) (lf 6641530507245635469328) (lf 1044938474622844988) (lf 1351112876580225060)) (node (lf 1843345) (lf 927851479636181036) (lf 1843345) (lf 1843345)) (node (lf 70926621024345) (lf 115461539381260) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10537312403) (lf 1116999920173121560) (lf 6936723450620822208532) (lf 10537312403)) (node (lf 101716973740181) (lf 810731499300421656) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 1116991671687970868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 1004400584578973734) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 1008913530592428078) (lf 103360267517988) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 8265069170114444247064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443580645) (lf 927851479636181056) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1099000916973879352) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3539287) (lf 74771354386440) (lf 2617434119)) (node (lf 1466531) (lf 1117002671837872200) (lf 8560136024794692288562) (lf 1466531)) (node (lf 118210990497927) (lf 1008892085954936860) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727597867123) (lf 122604673400840) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745239183) (lf 878287698908119056) (lf 134148203511820) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 7379481334988652527632) (lf 1098987168514752580) (lf 8781505959233624260750)) (node (lf 16443400341) (lf 119854284357676) (lf 16443400341) (lf 16443400341)) (node (lf 1153058410315284664) (lf 122605478903828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838675991) (lf 927848736091652124) (lf 8560136008302017871892) (lf 5838675991)) (node (lf 31339772796967) (lf 7600842268271616311320) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 9150566944242804670516) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 1098983323579875366) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129505521685) (lf 1008905283517022260) (lf 127550328897572) (lf 51129505521685)) (node (lf 35738222026797) (lf 1134990677303492632) (lf 35738222026797) (lf 35738222026797)) (node (lf 1908841) (lf 1117010363385823296) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 6375948356) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9739988966106397196292) (lf 3473761) (lf 6789203534629336137736) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 1117010368419266646) (lf 1044932977064902706) (lf 15503581351)) (node (lf 57730333745221) (lf 837768490630152236) (lf 57730333745221) (lf 57730333745221)) (node (lf 16980582645) (lf 105012487815176) (lf 16980582645) (lf 16980582645))) (node (node (lf 1319057) (lf 981874338628845584) (lf 101159633616908) (lf 1319057)) (node (lf 102816485367955) (lf 1008885487811166224) (lf 9003056051943247773766) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 900815587818078254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 122605479362580) (lf 16846315739) (lf 16846315739))) (node (node (lf 48929945346057) (lf 100060054863916) (lf 828755793682972708) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 819738699360550936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 8265042165009354391606) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 122606955757610) (lf 3326211) (lf 3326211))) (node (node (lf 270363) (lf 1008906383028650038) (lf 846767995585265702) (lf 270363)) (node (lf 68723570810925) (lf 6715425576528734748700) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449960523) (lf 8265105225299742343240) (lf 7449960523) (lf 7449960523)) (node (lf 3359031) (lf 1004418178912763974) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 6174736447) (lf 1138823)) (node (lf 1564815) (lf 1135014320964337722) (lf 846770192997908522) (lf 1564815)) (node (lf 1564855) (lf 9297996768450533867548) (lf 1564855) (lf 1564855)) (node (lf 16040943791) (lf 1008919573745631310) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3277173) (lf 891787497708224520) (lf 1138699)) (node (lf 102816082649227) (lf 6715299469142098378768) (lf 1044936275599638584) (lf 102816082649227)) (node (lf 16040714439) (lf 927843783054671916) (lf 16040714439) (lf 16040714439)) (node (lf 16577781975) (lf 122607492284428) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 900827138058944536) (lf 115454627168268) (lf 1220629)) (node (lf 33538930286629) (lf 6715317487938654404632) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691792317210438467608) (lf 9150404814656219037748) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1056879) (lf 122609640030244) (lf 1056879) (lf 1056879))) (node (node (lf 6789122479188201341064) (lf 810743601377476654) (lf 891813885987192868) (lf 6789122479188201341064)) (node (lf 12416622745) (lf 83570400428056) (lf 12416622745) (lf 12416622745)) (node (lf 1925283) (lf 900822187572265018) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 860290895269298232) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3440975) (lf 74771354189832) (lf 2483134469)) (node (lf 15100813469) (lf 138549404860480) (lf 1044928579018244138) (lf 15100813469)) (node (lf 11953940559313576148996) (lf 7896134290838605381660) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7718199347) (lf 1135043453861691504) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 3383707) (lf 846758097832804364) (lf 1171471)) (node (lf 61026049810471) (lf 702640714223419408) (lf 103359999197244) (lf 61026049810471)) (node (lf 63228026216531) (lf 109958679560236) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445950943288) (lf 14965997580) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537345173) (lf 85766403620892) (lf 6936777493816350752788) (lf 10537345173)) (node (lf 134702322573461) (lf 900803493190008856) (lf 134702322573461) (lf 134702322573461)) (node (lf 137453853434010) (lf 8043681235024925491252) (lf 137453853434010) (lf 137453853434010)) (node (lf 2023615) (lf 1004406082137194534) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 1135002774548742190) (lf 5906137124) (lf 12550643867)) (node (lf 138001394393267) (lf 8265105198911463276568) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047274535) (lf 109958679560256) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 891817742196850748) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 1044909887320260616) (lf 11208302727)) (node (lf 10773348927599370608674) (lf 981897981551394894) (lf 97862709444658) (lf 10773348927599370608674)) (node (lf 8486466157489772093634) (lf 1134992876326748188) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 112434676557187077582389300) (lf 74773166325768) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222791) (lf 878300893047848976) (lf 828755793682972684) (lf 11745222791)) (node (lf 32439284441139) (lf 7896017190651223769104) (lf 6174736452) (lf 32439284441139)) (node (lf 16376283284) (lf 1117015860944044076) (lf 16376283284) (lf 16376283284)) (node (lf 2056315) (lf 1004400583371014164) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 1008913529384468508) (lf 945837291514511380) (lf 10268893331)) (node (lf 65424633258023) (lf 6715425574329711493144) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 1116991671688364084) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 860288695306485802) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569869) (lf 1116991674574110772) (lf 6936741474914936373286) (lf 51131384569869)) (node (lf 33539064504349) (lf 819740897712635932) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642313) (lf 123152819290176) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359023) (lf 122609640030276) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205143287027277830) (lf 3162467) (lf 801715506368626696) (lf 9740205143287027277830)) (node (lf 1515687) (lf 119857707090010) (lf 7305757431078695960632) (lf 1515687)) (node (lf 15638012103) (lf 963869282075574316) (lf 15638012103) (lf 15638012103)) (node (lf 16712114357) (lf 122604674023432) (lf 16712114357) (lf 16712114357))) (node (node (lf 3422724115) (lf 89619862257680) (lf 101161244229644) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 8043681215233716191248) (lf 1098993765584666706) (lf 6863008549520194945170)) (node (lf 1108007568553951430) (lf 7896107279136445759534) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846119099) (lf 105014769303588) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846101) (lf 13086752812) (lf 93463454760996) (lf 48932092846101)) (node (lf 66524279136309) (lf 8043600154838469885976) (lf 66524279136309) (lf 66524279136309)) (node (lf 843843) (lf 8043708257722201391158) (lf 843843) (lf 843843)) (node (lf 3227913) (lf 1004403883919212594) (lf 3227913) (lf 3227913))) (node (node (lf 221199) (lf 1116999922186387510) (lf 1098969576328691750) (lf 221199)) (node (lf 103916399665309) (lf 7600869292068403839004) (lf 103916399665309) (lf 103916399665309)) (node (lf 1958123) (lf 8265123239698251857992) (lf 1958123) (lf 1958123)) (node (lf 3522871) (lf 1044957722384859206) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 14966030410) (lf 90117)) (node (lf 1319067) (lf 900827140340645946) (lf 6936777505910978658346) (lf 1319067)) (node (lf 138551150198964) (lf 9150395794262824747036) (lf 138551150198964) (lf 138551150198964)) (node (lf 2072811) (lf 9150593976835685220424) (lf 2072811) (lf 2072811))) (node (node (lf 110511187370119) (lf 3211625) (lf 828737102790721544) (lf 110511187370119)) (node (lf 1515657) (lf 123158389456992) (lf 8560136028093227171896) (lf 1515657)) (node (lf 50033081278475) (lf 1135006070465789996) (lf 50033081278475) (lf 50033081278475)) (node (lf 9298276040563618513076) (lf 1099000913752653832) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570453523) (lf 1135014318145765392) (lf 103360267517964) (lf 5570453523)) (node (lf 1482805) (lf 8265069165716397735952) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 8265069182209072152622) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658288700) (lf 122607894986788) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054144109948558278664) (lf 117658683621420) (lf 846774590507466788) (lf 84628054144109948558278664)) (node (lf 66524816023605) (lf 837753097870065688) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 8265123229802647207990) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 891817741525762098) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3342661) (lf 134155384815704) (lf 1335435)) (node (lf 2214830097) (lf 117658683621440) (lf 9002857878166480322602) (lf 2214830097)) (node (lf 11806492703664705601568) (lf 1008892084880932892) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1657395039200723048) (lf 9298140915524447191126) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 2885902347) (lf 3449251) (lf 891787498916200456) (lf 2885902347)) (node (lf 1053944579064422562) (lf 7895891089861657165840) (lf 1098979471933505592) (lf 1053944579064422562)) (node (lf 1843407) (lf 109955995140140) (lf 1843407) (lf 1843407)) (node (lf 66528440393785) (lf 103360468844556) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10182836929063844724740) (lf 981874339165716504) (lf 1099005860212703244) (lf 10182836929063844724740)) (node (lf 64325255864341) (lf 7895909108658213191704) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278171) (lf 9297996781644673400884) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 127556167467044) (lf 2105595) (lf 2105595))) (node (node (lf 828750302635262088) (lf 95668450885678) (lf 1044936275599491108) (lf 828750302635262088)) (node (lf 1531963) (lf 8043681219631762702360) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 9150512904345811009594) (lf 7852597349) (lf 7852597349)) (node (lf 3244315) (lf 1004418177973239864) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 1098953083653816328) (lf 10000343173)) (node (lf 1335331) (lf 981894683016511560) (lf 828760193877082162) (lf 1335331)) (node (lf 47833655336967) (lf 8265105201110486532124) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577880275) (lf 12818571332) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239499) (lf 89620667195420) (lf 101158828146700) (lf 3154239499)) (node (lf 91277957943849737030778894) (lf 837748699420786704) (lf 1098981670956761148) (lf 91277957943849737030778894)) (node (lf 12470512453668770955282) (lf 113257214492716) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 136905775456441) (lf 127550328922124) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537312389) (lf 878301993364799516) (lf 828743701202665492) (lf 10537312389)) (node (lf 846777897163571348) (lf 83570400264216) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1567320846489067610) (lf 8265069185507607035956) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067577) (lf 945860936248999974) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 107214463828020) (lf 108857825738788) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 981868289167409176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257831) (lf 1008919572671742016) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 122608163684412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3244381) (lf 6936741458422261956616) (lf 13355901063)) (node (lf 30239724199943) (lf 1117005970372755534) (lf 9002902918560800620594) (lf 30239724199943)) (node (lf 1646665) (lf 95661806960684) (lf 1646665) (lf 1646665)) (node (lf 139104933028083) (lf 765686709819359240) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1224988445433233416) (lf 89619861864464) (lf 93464662720524) (lf 1224988445433233416)) (node (lf 92487031319406406334308386) (lf 7379517363785671557136) (lf 1099005860212703300) (lf 92487031319406406334308386)) (node (lf 65426915254355) (lf 810743594733699118) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255332411) (lf 122605479165972) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 95668450738220) (lf 828753594659684388) (lf 14429642899)) (node (lf 135802102669491) (lf 7896017195049270280216) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695256) (lf 927841584031465526) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3195139) (lf 1004411579963850794) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638229) (lf 107214598045750) (lf 9002812839971183280166) (lf 103914654638229)) (node (lf 35738221977645) (lf 963856087935975452) (lf 35738221977645) (lf 35738221977645)) (node (lf 16712016103) (lf 1135043453861691456) (lf 16712016103) (lf 16712016103)) (node (lf 3162419) (lf 6376095812) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 115454627168319) (lf 155659)) (node (lf 1826977) (lf 963877535123947578) (lf 7305739408983605051434) (lf 1826977)) (node (lf 138551150149788) (lf 9150404801462079504412) (lf 138551150149788) (lf 138551150149788)) (node (lf 7584211051) (lf 9298276015816687157320) (lf 7584211051) (lf 7584211051))) (node (node (lf 110511187370117) (lf 3375473) (lf 9002839845076273135624) (lf 110511187370117)) (node (lf 127555698213000) (lf 136352529055856) (lf 101160975892536) (lf 127555698213000)) (node (lf 12175328519691862294538) (lf 963870381587218476) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986667575) (lf 12818087948) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 878300893584719896) (lf 5906137100) (lf 14161191059)) (node (lf 64325255864371) (lf 981863891120898064) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106505241) (lf 1116988373153480750) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980598973) (lf 6375899172) (lf 16980598973) (lf 16980598973))) (node (node (lf 84628054252200188107194376) (lf 123156241842220) (lf 945853783786012708) (lf 84628054252200188107194376)) (node (lf 11511308769138242387992) (lf 9150422813661565763608) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1876131) (lf 1116992771199991862) (lf 1876131) (lf 1876131)) (node (lf 3440913) (lf 105015306551346) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 1099005867393450088) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 123158389325888) (lf 1044928579018194986) (lf 4362346521)) (node (lf 581699) (lf 7600959364060951412764) (lf 581699) (lf 581699)) (node (lf 1657395039200723048) (lf 1008926170815397978) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 93468824289419) (lf 3219847) (lf 945830694444744712) (lf 93468824289419)) (node (lf 24741897609229) (lf 9150269686876188377104) (lf 945859281344299068) (lf 24741897609229)) (node (lf 15101190289) (lf 7516717100) (lf 15101190289) (lf 15101190289)) (node (lf 66528306077785) (lf 122608834625548) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 99516071190675) (lf 89620399128600) (lf 81368424153108) (lf 99516071190675)) (node (lf 64324987297813) (lf 9150287705672744402968) (lf 64324987297813) (lf 64324987297813)) (node (lf 67626072629275) (lf 981883680853590068) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105535) (lf 134155384815652) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 927848737299611694) (lf 103359059558436) (lf 6107144219)) (node (lf 67623924949035) (lf 9298059816646293913624) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 1116994970223247418) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 1044940129259290680) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 801715503818375176) (lf 2617319431)) (node (lf 417827) (lf 109962102440008) (lf 846774591447072818) (lf 417827)) (node (lf 98531217821732469624815622) (lf 8265123215508996046876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16309182643) (lf 127556167467103) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 734170311808974864) (lf 5905874956) (lf 5301985295)) (node (lf 11745419407) (lf 79172353753104) (lf 108857557303364) (lf 11745419407)) (node (lf 16309248211) (lf 117655261069356) (lf 16309248211) (lf 16309248211)) (node (lf 141303956185273) (lf 134155384815628) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 107212853215260) (lf 846758098370002964) (lf 1237015)) (node (lf 1098981675319574676) (lf 6715398552731947221016) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826911) (lf 8265105214304626065460) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 122606687322150) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237069845) (lf 927848737702264884) (lf 6174736420) (lf 51129237069845)) (node (lf 9224227823600260169882) (lf 9150593950447406153752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 981902372551442496) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 108864469516356) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3375457) (lf 765686709349597192) (lf 13745036271623)) (node (lf 10847144912192639614982) (lf 1008923977362178134) (lf 97862709608498) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 95665028186156) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104664576181) (lf 1004403881100640264) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956873) (lf 927831143100301328) (lf 97862440861708) (lf 9731956873)) (node (lf 102816619602099) (lf 9297996761853464100880) (lf 1044943972181147718) (lf 102816619602099)) (node (lf 47834326425623) (lf 819750793988456494) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 1004418175557320724) (lf 16980599019) (lf 16980599019))) (node (node (lf 7896026202252887867526) (lf 98960543219756) (lf 91265639432228) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 9150395792063801491480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450662432) (lf 1116992771199598646) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3285391) (lf 1004418177033715754) (lf 3285391) (lf 3285391))) (node (node (lf 103364831715482) (lf 963870386754863158) (lf 846767993974652966) (lf 103364831715482)) (node (lf 68723839311917) (lf 1116978477548273692) (lf 68723839311917) (lf 68723839311917)) (node (lf 16712016073) (lf 9150512912042392404040) (lf 16712016073) (lf 16712016073)) (node (lf 3326259) (lf 134153237332036) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1044957723190165586) (lf 1204357)) (node (lf 1237135) (lf 102265521045562) (lf 828755796099006506) (lf 1237135)) (node (lf 516151) (lf 8264979100320919928860) (lf 516151) (lf 516151)) (node (lf 7449960527) (lf 9298122896727891165262) (lf 7449960527) (lf 7449960527))) (node (node (lf 13490069641) (lf 3506545) (lf 846751502910849032) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 5756068777307456864272) (lf 891813887195267128) (lf 90067113590792198824411146)) (node (lf 43435743043599) (lf 1135007169977434156) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130743) (lf 105014769303564) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 89620398735384) (lf 108857557303308) (lf 14161240211)) (node (lf 29140480991253) (lf 9298275985030361579536) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769369) (lf 7896026217641687826484) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549821) (lf 6375948324) (lf 16980549821) (lf 16980549821))) (node (node (lf 88520954912905) (lf 136350381572140) (lf 1098976173398310948) (lf 88520954912905)) (node (lf 12416639129) (lf 963853888912883736) (lf 12416639129) (lf 12416639129)) (node (lf 1892515) (lf 102262098100282) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 1044957721042681906) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 801715503818178568) (lf 2483101701)) (node (lf 6510092321) (lf 13087146048) (lf 8560181056392919564330) (lf 6510092321)) (node (lf 1728707) (lf 900805694897848348) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 1117015860944175200) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 1098953083654471688) (lf 9887580933094851559428)) (node (lf 1351112876580225036) (lf 702640711002193936) (lf 1098981670956597308) (lf 1351112876580225036)) (node (lf 15101141137) (lf 963880277192015916) (lf 15101141137) (lf 15101141137)) (node (lf 70926620893241) (lf 115455096930316) (lf 70926620893241) (lf 70926620893241))) (node (node (lf 12147925139) (lf 1135014318682636312) (lf 6789167512429386874900) (lf 12147925139)) (node (lf 134702591025331) (lf 819738698689380376) (lf 134702591025331) (lf 134702591025331)) (node (lf 137453853434066) (lf 1135006070465888308) (lf 137453853434066) (lf 137453853434066)) (node (lf 2056383) (lf 860288695038050342) (lf 2056383) (lf 2056383))) (node (node (lf 85232590957988797898440714) (lf 95668451278894) (lf 1044938474622779428) (lf 85232590957988797898440714)) (node (lf 94905178124558541550600218) (lf 9150512885654113337368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2007269) (lf 963880277192015936) (lf 2007269) (lf 2007269)) (node (lf 3473695) (lf 105015977476156) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 891787497707962376) (lf 4765048839)) (node (lf 29140078338053) (lf 1135017070347386952) (lf 9002857882564526833714) (lf 29140078338053)) (node (lf 127008023109831) (lf 9150593952646429409308) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528306159669) (lf 860268901815189512) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13892722831) (lf 89619861700624) (lf 765703198936973324) (lf 13892722831)) (node (lf 1433745) (lf 6715425569931664982032) (lf 5906186308) (lf 1433745)) (node (lf 1999058) (lf 1117012562409111596) (lf 1999058) (lf 1999058)) (node (lf 1121531563521933496) (lf 860278798225293332) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3691175955) (lf 963877533110681628) (lf 9002857866071852417044) (lf 3691175955)) (node (lf 31339772796951) (lf 8264925054926368129048) (lf 31339772796951) (lf 31339772796951)) (node (lf 778319) (lf 1008905280094470196) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 1099000915765919782) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537050976269) (lf 1008913530995081268) (lf 134148203970596) (lf 33537050976269)) (node (lf 35738222026781) (lf 9298275989428408090648) (lf 35738222026781) (lf 35738222026781)) (node (lf 66528037642343) (lf 1008926169741606976) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309867) (lf 14965882948) (lf 3309867) (lf 3309867)))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 6936777487219280986120) (lf 79791760533807327459983364)) (node (lf 12282290311) (lf 1135024766928781398) (lf 1098976173398655026) (lf 12282290311)) (node (lf 48933166948361) (lf 98960341893164) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104933028021) (lf 122604673859592) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1204243) (lf 981891930814890000) (lf 101160036270092) (lf 1204243)) (node (lf 133603213615283) (lf 79172353916944) (lf 127550328864842) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 1008901980485582894) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 1044957719029415956) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338296188949) (lf 102265520603180) (lf 846770192460890148) (lf 31338296188949)) (node (lf 1515577) (lf 7379517368183718068248) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 900819988549009462) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 1044940128319766570) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 1008913531129298998) (lf 9002857875967457067046) (lf 270359)) (node (lf 68723570810909) (lf 6862999529118679597084) (lf 68723570810909) (lf 68723570810909)) (node (lf 8255266891) (lf 963880278936961096) (lf 8255266891) (lf 8255266891)) (node (lf 3408183) (lf 122608834773062) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 14966030424) (lf 1204359)) (node (lf 1826959) (lf 109962102112320) (lf 7305757423382114566186) (lf 1826959)) (node (lf 1564847) (lf 900805692213428252) (lf 1564847) (lf 1564847)) (node (lf 16040911055) (lf 9150593980134220103758) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3309941) (lf 74772696825864) (lf 2885787659)) (node (lf 129205167055019) (lf 6862873421732043227152) (lf 1098979471933390904) (lf 129205167055019)) (node (lf 13893165199) (lf 1008908577555300396) (lf 13893165199) (lf 13893165199)) (node (lf 16577781943) (lf 105015708942348) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 927831143637172248) (lf 6174736396) (lf 29139004497941)) (node (lf 33538930286613) (lf 6862891440528599253016) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691900403601495359512) (lf 837768491032854580) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1007727) (lf 12818513956) (lf 1007727) (lf 1007727))) (node (node (lf 720660063086346376) (lf 878300895061114926) (lf 101160036270116) (lf 720660063086346376)) (node (lf 16711622837) (lf 1116976278525181976) (lf 16711622837) (lf 16711622837)) (node (lf 1990851) (lf 9150485882748046737466) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 105015709040696) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 891787497707765768) (lf 4630618117)) (node (lf 10805780625) (lf 138551552344128) (lf 1044928579018358826) (lf 10805780625)) (node (lf 11953940559313576148996) (lf 8265069172313467502620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577896691) (lf 105012488036360) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973579) (lf 3408255) (lf 81368424022028) (lf 1140973579)) (node (lf 11142112669538808283150) (lf 9150287701274697891856) (lf 1098981670956646460) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 1117002666804314156) (lf 50033618214931) (lf 50033618214931)) (node (lf 113643749955258445950812216) (lf 12818546700) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516071190661) (lf 107212853051420) (lf 801722103438393364) (lf 99516071190661)) (node (lf 103916265447573) (lf 927825091356885016) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057755) (lf 8265042163909842763828) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 105014501081126) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 1135014320159031342) (lf 6174572580) (lf 14698127515)) (node (lf 103916399583387) (lf 963853890657894424) (lf 103916399583387) (lf 103916399583387)) (node (lf 6912794663) (lf 1117002666804314176) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1004411581171810364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 1098953083654012936) (lf 13355786375)) (node (lf 10773348923200854310916) (lf 1008919577168183374) (lf 1098976173398458418) (lf 10773348923200854310916)) (node (lf 7896134315035445444742) (lf 9298275991627431346204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13724936103172250681396) (lf 122604673597448) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892706439) (lf 819744752043212816) (lf 93463052107788) (lf 13892706439)) (node (lf 30240126951443) (lf 8043591143241168617488) (lf 127550328864836) (lf 30240126951443)) (node (lf 16376283284) (lf 1135030259721961516) (lf 16376283284) (lf 16376283284)) (node (lf 8389615731) (lf 1004403881905946644) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893319) (lf 89620667564060) (lf 81370035191828) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 6862999526919656341528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 9298276004821570879540) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 860290894329774122) (lf 17249018081) (lf 17249018081))) (node (node (lf 85835946946058649289785356) (lf 1116999922052169780) (lf 765703200681836582) (lf 85835946946058649289785356)) (node (lf 68723570860085) (lf 837755296490553372) (lf 68723570860085) (lf 68723570860085)) (node (lf 13282196226605860044900) (lf 1117015860944044096) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 5906137151) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205143287027277828) (lf 3195235) (lf 801715506637062152) (lf 9740205143287027277828)) (node (lf 1368201) (lf 119859854573658) (lf 846777889981956152) (lf 1368201)) (node (lf 13490512009) (lf 981883680853491756) (lf 13490512009) (lf 13490512009)) (node (lf 16980549861) (lf 122604674056200) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570207763) (lf 107212048302096) (lf 1044936275599491084) (lf 5570207763)) (node (lf 8929061901273753084066) (lf 900799097828081680) (lf 127550328897624) (lf 8929061901273753084066)) (node (lf 999917328870719638) (lf 8043681231726390607918) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298289549712696230074) (lf 97860763140132) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31338296188937) (lf 109962102112300) (lf 93464394285092) (lf 31338296188937)) (node (lf 35737953558553) (lf 8264961083723387158552) (lf 35737953558553) (lf 35737953558553)) (node (lf 843811) (lf 9150512902146787754038) (lf 843811) (lf 843811)) (node (lf 3260681) (lf 860290894866645042) (lf 3260681) (lf 3260681))) (node (node (lf 188431) (lf 1135014320695902262) (lf 891803991590617126) (lf 188431)) (node (lf 139100906021045) (lf 7896017197248293535772) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056427) (lf 981894677446475848) (lf 2056427) (lf 2056427)) (node (lf 3211577) (lf 1098987173548294214) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 127558314950730) (lf 155653)) (node (lf 1319063) (lf 927843788759089210) (lf 9002812842170206535722) (lf 1319063)) (node (lf 1135011022429913244) (lf 9297969746852769595420) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 2072805) (lf 9298167929425630068808) (lf 2072805) (lf 2072805))) (node (node (lf 13490004103) (lf 3260777) (lf 7305739390291907379208) (lf 13490004103)) (node (lf 1908921) (lf 1117015865977405536) (lf 9002857885863061717048) (lf 1908921)) (node (lf 58829979607051) (lf 837769590141796396) (lf 58829979607051) (lf 58829979607051)) (node (lf 2023543) (lf 105013292728332) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 89620398571544) (lf 1044938474622779404) (lf 10134659219)) (node (lf 33538930286643) (lf 8265105194513416765456) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 8265105211006091182126) (lf 66526963769431) (lf 66526963769431)) (node (lf 14020102025499227422780) (lf 105015977410596) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 84628054252200188107210772) (lf 117660831105068) (lf 97861098684452) (lf 84628054252200188107210772)) (node (lf 66524279119897) (lf 7379535382582227583000) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 9150566945342316298294) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 1004411580500721714) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3162439) (lf 127558314950748) (lf 1597579)) (node (lf 4362346525) (lf 117660831105088) (lf 891806189405896746) (lf 4362346525)) (node (lf 11806492703664705568800) (lf 85769423683612) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1657395039200723048) (lf 1008923971792142422) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033517067) (lf 3506553) (lf 8560181037701221892104) (lf 5033517067)) (node (lf 1053937981793255562) (lf 8043465042451602014224) (lf 1044936275599786040) (lf 1053937981793255562)) (node (lf 1695889) (lf 113254932676652) (lf 1695889) (lf 1695889)) (node (lf 66528440295513) (lf 12818350092) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10182836931262867980292) (lf 981891931351760920) (lf 801722100888141844) (lf 10182836931262867980292)) (node (lf 33538661720085) (lf 8043483061248158040088) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626206978123) (lf 900818886352961588) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105591) (lf 127558314950692) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 107214061174830) (lf 1098979471933243428) (lf 1269787)) (node (lf 33539064487979) (lf 8265042148516679974936) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 981886980865081402) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 105015709204536) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9933226117) (lf 3277139) (lf 6936642379230459625480) (lf 9933226117)) (node (lf 303139) (lf 1008916278633300040) (lf 828760194145517618) (lf 303139)) (node (lf 56630687948871) (lf 963856089681149980) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577880243) (lf 122609640030271) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 107214463729699) (lf 103358119837708) (lf 5301723147)) (node (lf 11745452199) (lf 79169132527632) (lf 1044938474623041596) (lf 11745452199)) (node (lf 14698602707) (lf 1117005965339246636) (lf 14698602707) (lf 14698602707)) (node (lf 141303956283625) (lf 127558314950668) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147990677) (lf 837759151358033948) (lf 828743701471100948) (lf 12147990677)) (node (lf 1098981675520925874) (lf 1116976278525018136) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1567305453124927516) (lf 9150512901047276126260) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067569) (lf 1004418176765280294) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 900818892459933748) (lf 1044943972181000228) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 9150566928849641881624) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040911047) (lf 113257214492736) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 122608163717180) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3277149) (lf 765686708007419912) (lf 13356032135)) (node (lf 56628540203047) (lf 1135020366734786638) (lf 97862441058354) (lf 56628540203047)) (node (lf 48933166964805) (lf 900815587817930796) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712114419) (lf 860285394489851912) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224996691971784716) (lf 107212047908880) (lf 1044928579017981964) (lf 1224996691971784716)) (node (lf 92487031301390908245950482) (lf 9150404794865009737744) (lf 108857557336134) (lf 92487031301390908245950482)) (node (lf 48934106587159) (lf 7379508373079091216430) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255266875) (lf 1004411578487455764) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159239) (lf 107214061027372) (lf 846767993437601828) (lf 12282159239)) (node (lf 100617327796375) (lf 8043591147639215128600) (lf 100617327796375) (lf 100617327796375)) (node (lf 12986944728738600517664) (lf 963870381587300406) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3219847) (lf 105014769565738) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413228692) (lf 900827140072210486) (lf 6936804525309719674918) (lf 846764701413228692)) (node (lf 35738221977629) (lf 981870486713892892) (lf 35738221977629) (lf 35738221977629)) (node (lf 15638257865) (lf 7896134315027861192776) (lf 15638257865) (lf 15638257865)) (node (lf 3195187) (lf 14966030404) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 115461539430482) (lf 77978150488493595035746308)) (node (lf 1269911) (lf 981886984287633466) (lf 828755794891046954) (lf 1269911)) (node (lf 1564735) (lf 837755296893321244) (lf 1564735) (lf 1564735)) (node (lf 7584211047) (lf 8043744299713359953998) (lf 7584211047) (lf 7584211047))) (node (node (lf 13490004101) (lf 3441009) (lf 846751501300236296) (lf 13490004101)) (node (lf 1400875) (lf 138549404860528) (lf 101161244327992) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1008906378532012076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130803) (lf 6375637004) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 819744752580083736) (lf 6174572556) (lf 12013723795)) (node (lf 33538661834789) (lf 9150566924451595370512) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426882073) (lf 6863008549512073887796) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249050869) (lf 14965833764) (lf 17249050869) (lf 17249050869))) (node (node (lf 84122774184073) (lf 123158389325868) (lf 97862440861732) (lf 84122774184073)) (node (lf 12416639157) (lf 9297996766251510611992) (lf 12416639157) (lf 12416639157)) (node (lf 1925351) (lf 900822184887844922) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 122607492595762) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3162443) (lf 666607512983797768) (lf 1089541)) (node (lf 6509830169) (lf 7516717091) (lf 1098971775351947306) (lf 6509830169)) (node (lf 614467) (lf 7896107269240841109532) (lf 614467) (lf 614467)) (node (lf 202318730371176) (lf 9150593986731289870426) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 15944059559947) (lf 3375485) (lf 74772965425160) (lf 15944059559947)) (node (lf 33538124898317) (lf 9297843639466133225488) (lf 103359999148092) (lf 33538124898317)) (node (lf 1843401) (lf 136347495432236) (lf 1843401) (lf 1843401)) (node (lf 66528306077753) (lf 12818399244) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876947) (lf 107212585173016) (lf 81369766330388) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 9297861658262689251352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104575551798932480008470554) (lf 1008905279020466228) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056439) (lf 1004396186532397094) (lf 2056439) (lf 2056439))) (node (node (lf 6107127827) (lf 981891932828155950) (lf 945859281344233508) (lf 6107127827)) (node (lf 67623924883483) (lf 7896134288639582126104) (lf 67623924883483) (lf 67623924883483)) (node (lf 6778560549) (lf 1135009369001164858) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1044957721445335096) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3473751) (lf 828737101985251336) (lf 4764803079)) (node (lf 1368227) (lf 109958679560259) (lf 846774592386596914) (lf 1368227)) (node (lf 118211393167559) (lf 981870488190664732) (lf 118211393167559) (lf 118211393167559)) (node (lf 9224480056519836713138) (lf 134155384815679) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 878285499884830736) (lf 6174310412) (lf 9731956875)) (node (lf 16040452263) (lf 1116971880478507024) (lf 108857825738820) (lf 16040452263)) (node (lf 14698569875) (lf 1117010363385823276) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284712) (lf 105013292859412) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677910035) (lf 900827138327379996) (lf 7305757411287486660628) (lf 1677910035)) (node (lf 1098981675520925844) (lf 783709902341521432) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 794719) (lf 9150548929844295155764) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 1044940128051331110) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025421) (lf 963877534721294388) (lf 127550328864804) (lf 33537051025421)) (node (lf 1548349) (lf 9298167903037351002136) (lf 1548349) (lf 1548349)) (node (lf 15503777959) (lf 1008923970718318656) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 122608834625604) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 8560054936911655288840) (lf 13745036271621)) (node (lf 12282355879) (lf 117658683834454) (lf 1044932977064869938) (lf 12282355879)) (node (lf 48933166964745) (lf 1116988373152940076) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443662517) (lf 860290892048072712) (lf 16443662517) (lf 16443662517))) (node (node (lf 1187983) (lf 927848735286345744) (lf 1098976173398310924) (lf 1187983)) (node (lf 100617462112403) (lf 900799095143661584) (lf 1098987168514900038) (lf 100617462112403)) (node (lf 103367511432038939215151174) (lf 9150404811357684154414) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599003) (lf 105013293285396) (lf 16980599003) (lf 16980599003))) (node (node (lf 1253401) (lf 107214463729708) (lf 1098969576328445988) (lf 1253401)) (node (lf 9076653869361651925142) (lf 9297969744653746339864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140752589668512) (lf 7600959378354602573878) (lf 140752589668512) (lf 140752589668512)) (node (lf 3293443) (lf 105014769680426) (lf 3293443) (lf 3293443))) (node (node (lf 103364630364308) (lf 963877534855512118) (lf 7305757421183091310630) (lf 103364630364308)) (node (lf 68723839311901) (lf 1134992876326191132) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117020816129425608) (lf 9298086864632337252424) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391797) (lf 134148203995204) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1098993770618060882) (lf 1335429)) (node (lf 1564823) (lf 107214866874426) (lf 8560118005998136262698) (lf 1564823)) (node (lf 516143) (lf 837755300114546716) (lf 516143) (lf 516143)) (node (lf 7449731119) (lf 8265123242996786741326) (lf 7449731119) (lf 7449731119))) (node (node (lf 13490135177) (lf 3539313) (lf 8560136001704948105224) (lf 13490135177)) (node (lf 90068884478223274941366282) (lf 684626311150501904) (lf 8560181064089500958776) (lf 90068884478223274941366282)) (node (lf 12322920488879339945998) (lf 102258876825644) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880279) (lf 93464864047116) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 107212584779800) (lf 1044943972181000204) (lf 14161436819)) (node (lf 64324987412517) (lf 702645107706527768) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526426767385) (lf 8264961099116549947444) (lf 66526426767385) (lf 66526426767385)) (node (lf 1153060609606975676) (lf 14965882916) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101715631349909) (lf 136352529055788) (lf 846777889042399268) (lf 101715631349909)) (node (lf 16711622839) (lf 981868287690801176) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 1116994970222854202) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 1098983324385181746) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 828737101985054728) (lf 4630585349)) (node (lf 10805813401) (lf 136350381572160) (lf 93464394547242) (lf 10805813401)) (node (lf 1459221259681833026) (lf 9150485866255372320796) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7986896947) (lf 1135030259722092640) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9003056017858387312648) (lf 9887652990688889487364)) (node (lf 1433647) (lf 7379400270195359711248) (lf 891816086218522684) (lf 1433647)) (node (lf 123159128375440) (lf 981894675969933356) (lf 123159128375440) (lf 123159128375440)) (node (lf 66527500640313) (lf 12818513932) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86321931657349) (lf 85764860043292) (lf 6936741465019331723284) (lf 86321931657349)) (node (lf 103915996995733) (lf 837753097467297816) (lf 103915996995733) (lf 103915996995733)) (node (lf 122060489244826) (lf 7600959377255090946100) (lf 122060489244826) (lf 122060489244826)) (node (lf 2023663) (lf 1004403883113906214) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 107214061568046) (lf 1098981670956531748) (lf 10537361555)) (node (lf 103916399648939) (lf 9298086838244058185752) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892455) (lf 981894675969933376) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 103360468910140) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 74772696563720) (lf 9597689991)) (node (lf 55528894341157) (lf 963883583041880142) (lf 891810587452407858) (lf 55528894341157)) (node (lf 118211393151111) (lf 9298167905236374257692) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727597867061) (lf 1004384089891045384) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 107212047745040) (lf 846767993437601804) (lf 11745222795)) (node (lf 1425552) (lf 810727102059282448) (lf 134148203823172) (lf 1425552)) (node (lf 1720468) (lf 1135026961187029036) (lf 1720468) (lf 1720468)) (node (lf 1153058410315186360) (lf 860280997248581652) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838659603) (lf 981891931620196380) (lf 1044916484390289428) (lf 5838659603)) (node (lf 31339772698647) (lf 783709905562746904) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 9150593965840568942644) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 860285396771553322) (lf 8657838145) (lf 8657838145))) (node (node (lf 51129237020685) (lf 98966986162228) (lf 1099005860212703268) (lf 51129237020685)) (node (lf 68723839311931) (lf 783712100156801052) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642341) (lf 119854284357696) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326251) (lf 115461539381316) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 801715505026449416) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 1008926174237950042) (lf 9003056040948131495986) (lf 15503646887)) (node (lf 57729259970569) (lf 900818886352863276) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712114405) (lf 891817738707189768) (lf 16712114405) (lf 16712114405))) (node (node (lf 1543675923) (lf 1008895936393117712) (lf 945857082320945164) (lf 1543675923)) (node (lf 102816619585683) (lf 1116971880478670864) (lf 134148203937866) (lf 102816619585683)) (node (lf 135804116164807) (lf 95665028333614) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 105014500835364) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 102259078152236) (lf 93463052107812) (lf 31337759285257)) (node (lf 35737953558581) (lf 7600878297068635340824) (lf 35737953558581) (lf 35737953558581)) (node (lf 876647) (lf 9150485880549023481910) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 1044957720505810986) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 107214598438966) (lf 91265371242534) (lf 270351)) (node (lf 68723570745373) (lf 810733699129049116) (lf 68723570745373) (lf 68723570745373)) (node (lf 8255266859) (lf 9150548940839411433544) (lf 8255266859) (lf 8255266859)) (node (lf 3424567) (lf 122608834805830) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 127556167467096) (lf 1335431)) (node (lf 8191210140627507527822) (lf 109964249595968) (lf 846770194340085802) (lf 8191210140627507527822)) (node (lf 11806208975238779568160) (lf 927827290380304412) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911023) (lf 8265123247394833252438) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3342709) (lf 74772965261320) (lf 5033271307)) (node (lf 129204361715851) (lf 684626312492679184) (lf 945857082723811384) (lf 129204361715851)) (node (lf 16040714383) (lf 102262098051116) (lf 16040714383) (lf 16040714383)) (node (lf 16577650871) (lf 101161445556236) (lf 16577650871) (lf 16577650871))) (node (node (lf 83417800140907063963435012) (lf 927848735823216664) (lf 127550328864780) (lf 83417800140907063963435012)) (node (lf 64325524332597) (lf 702645109048705048) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 7379535397975390371892) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 14965997604) (lf 974959) (lf 974959))) (node (node (lf 828750302635278484) (lf 878301994572759086) (lf 945857082320945188) (lf 828750302635278484)) (node (lf 136901614280857) (lf 1134990677303099416) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990819) (lf 9298059835337991585850) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 122607895085112) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 74772696367112) (lf 2483200005)) (node (lf 15100813465) (lf 927851485340483656) (lf 1098971775352143914) (lf 15100813465)) (node (lf 1459221259480481796) (lf 9150512887853136592924) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846332147) (lf 12818571276) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 3441023) (lf 81369766199308) (lf 1140973575)) (node (lf 11142328850567594852390) (lf 9297861653864642740240) (lf 945859281747066940) (lf 11142328850567594852390)) (node (lf 12470512453668972421186) (lf 1135017065582231596) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445145505848) (lf 6376095756) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268876933) (lf 878297595318222876) (lf 9002812830075578630164) (lf 10268876933)) (node (lf 134702859493557) (lf 963853888912719896) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332555816989) (lf 900818889037381684) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 122606687125542) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 878301994975412276) (lf 127550328700964) (lf 12550627475)) (node (lf 138001394393259) (lf 9150548914451132366872) (lf 138001394393259) (lf 138001394393259)) (node (lf 16040927463) (lf 1135017065582231616) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 122608163569724) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 6936723444023752441864) (lf 11208351879)) (node (lf 10773348927598900822020) (lf 1008919579315667022) (lf 891810588660383794) (lf 10773348927598900822020)) (node (lf 8486430125394151096454) (lf 810743593928343596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13724918087124272316468) (lf 860278797419986952) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892968591) (lf 878301992559493136) (lf 891806189405683724) (lf 13892968591)) (node (lf 32439150206995) (lf 8264952072126085890064) (lf 134148203937860) (lf 32439150206995)) (node (lf 1998996) (lf 136347495825452) (lf 1998996) (lf 1998996)) (node (lf 8389615723) (lf 1004406080929234964) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282175639) (lf 107212853608476) (lf 1098959680724205588) (lf 12282175639)) (node (lf 93696104730989123407757334) (lf 810731500105793560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843297) (lf 837769590544482358) (lf 1843297) (lf 1843297)) (node (lf 141304157634784) (lf 105014769516586) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 85837127663781805736280084) (lf 1135014320561684532) (lf 765703201084489766) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 85766202294300) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282160193960349040712) (lf 1135030259721961536) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457327) (lf 12818513988) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432583) (lf 3260771) (lf 8560090965708674318344) (lf 84122371432583)) (node (lf 1908903) (lf 1117012567442522202) (lf 7748479288848530505784) (lf 1908903)) (node (lf 15638012041) (lf 1008905279020367916) (lf 15638012041) (lf 15638012041)) (node (lf 139104664461493) (lf 1044940126038065160) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5570224147) (lf 1116982327450206224) (lf 1098979471933243404) (lf 5570224147)) (node (lf 8929043885775664726162) (lf 9150485859658302554128) (lf 134148203970648) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 8265042160611307880494) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 105015306240036) (lf 2072701) (lf 2072701))) (node (node (lf 48930482233353) (lf 109964249595948) (lf 93464662720548) (lf 48930482233353)) (node (lf 66524816023607) (lf 819738702581776408) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 9298086854736732602422) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 1004406082942500914) (lf 3293449) (lf 3293449))) (node (node (lf 778263) (lf 102265520652346) (lf 945847187119161382) (lf 778263)) (node (lf 139100906021021) (lf 8043591149838238384156) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925291) (lf 9150566955237920948296) (lf 1925291) (lf 1925291)) (node (lf 3277113) (lf 1099000917913403462) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3277117) (lf 134148203995210) (lf 548869)) (node (lf 1319055) (lf 927848738104918074) (lf 6936804527508742930474) (lf 1319055)) (node (lf 138551150198940) (lf 819740898383806492) (lf 138551150198940) (lf 138551150198940)) (node (lf 16913350884) (lf 1117002666804641864) (lf 16913350884) (lf 16913350884))) (node (node (lf 9731907717) (lf 3309929) (lf 828737104132898824) (lf 9731907717)) (node (lf 1908873) (lf 1135030264486920288) (lf 891813885987291192) (lf 1908873)) (node (lf 12175256455500754599946) (lf 100059853537324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147479) (lf 81370235961356) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 107212584615960) (lf 1098981670956531724) (lf 10403094675)) (node (lf 31339638579237) (lf 9150548910053085855760) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348761) (lf 1008901981559586862) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025498824769596) (lf 122608163455012) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 84628054252196339615170568) (lf 119857706909740) (lf 891810587452260388) (lf 84628054252196339615170568)) (node (lf 66524816023577) (lf 7600896311467144855576) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 1008906379606097974) (lf 1990885) (lf 1990885)) (node (lf 3326221) (lf 105015306436658) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3260743) (lf 134155384815708) (lf 1335443)) (node (lf 6509830173) (lf 119859854393408) (lf 93463454973994) (lf 6509830173)) (node (lf 1597507) (lf 1116978477548437532) (lf 1597507) (lf 1597507)) (node (lf 202317723713640) (lf 9150593984532266614870) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 11476787339) (lf 3539321) (lf 9002902895471056437256) (lf 11476787339)) (node (lf 1053944578863022218) (lf 8264825971336519286800) (lf 1098979471933538360) (lf 1053944578863022218)) (node (lf 15101190345) (lf 117653516058668) (lf 15101190345) (lf 15101190345)) (node (lf 66528440295481) (lf 6375899148) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182836931263069331460) (lf 1008895936929988632) (lf 828743699055018004) (lf 10182836931263069331460)) (node (lf 64325524299813) (lf 8264843990133075312664) (lf 64325524299813) (lf 64325524299813)) (node (lf 51133398212635) (lf 927840484519837748) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105583) (lf 134153237332004) (lf 2105583) (lf 2105583))) (node (node (lf 1946378251) (lf 900827139535339566) (lf 103358656905252) (lf 1946378251)) (node (lf 67624059232299) (lf 900803495874592792) (lf 67624059232299) (lf 67624059232299)) (node (lf 7047258149) (lf 1008908578629353530) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 122607895248952) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3342675) (lf 666607517815701512) (lf 1105927)) (node (lf 319523) (lf 1008916280780783688) (lf 9002839868166017318962) (lf 319523)) (node (lf 47834057990151) (lf 9150548916650155622428) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846315731) (lf 14965997631) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 109964249595939) (lf 4563697676) (lf 3154239495)) (node (lf 11745452175) (lf 900799095143497744) (lf 1098981670956793916) (lf 11745452175)) (node (lf 16309215443) (lf 1135020364117164076) (lf 16309215443) (lf 16309215443)) (node (lf 141303956283577) (lf 134153237331980) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12147925125) (lf 878304192388087836) (lf 8560117993903508357140) (lf 12147925125)) (node (lf 9002857885867424759956) (lf 1134990677302935576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1567320846287716380) (lf 9298086853637220974644) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 8658067553) (lf 105014501244966) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 900827139937992756) (lf 5906186276) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 9298140881439586730008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911015) (lf 1117005965339246656) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 1044940129527726140) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3293533) (lf 7305676339897124077576) (lf 7305658333200028598407)) (node (lf 10847144912193109418018) (lf 1135020368882270286) (lf 1098976173398507570) (lf 10847144912193109418018)) (node (lf 57729259987013) (lf 927837185984806956) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905641320629) (lf 1004400582565707784) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224996691971784712) (lf 900809545336029200) (lf 828760191729549324) (lf 1224996691971784712)) (node (lf 92487031319405306755432466) (lf 837748699823554576) (lf 945864779305205830) (lf 92487031319405306755432466)) (node (lf 65426915254343) (lf 8264952088618760306734) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255135803) (lf 81370236403732) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 98959536521251) (lf 91264028819492) (lf 14429642887)) (node (lf 135801968320663) (lf 8264952076524132401176) (lf 135801968320663) (lf 135801968320663)) (node (lf 106390194929471084095537184) (lf 1008906378532094006) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227907) (lf 93464864309290) (lf 3227907) (lf 3227907))) (node (node (lf 87971467575444) (lf 927841589735833654) (lf 828753596807315494) (lf 87971467575444)) (node (lf 68723839311925) (lf 1008892084880769052) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835899593) (lf 8265069196502723313736) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227955) (lf 127556167467076) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 122609640079442) (lf 1106053)) (node (lf 1269903) (lf 1008908582051905594) (lf 7748461266753439596586) (lf 1269903)) (node (lf 532543) (lf 7379535384781250838556) (lf 532543) (lf 532543)) (node (lf 7584211023) (lf 963883577471844430) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268844169) (lf 3457393) (lf 7305757404690416893960) (lf 10268844169)) (node (lf 32438747504683) (lf 138551552344176) (lf 1044936275599589432) (lf 32438747504683)) (node (lf 1695823) (lf 100063074762796) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 14965571596) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 878301993096364056) (lf 127550328700940) (lf 14161207443)) (node (lf 33538661834773) (lf 1008885488885170192) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769417) (lf 819754092523339828) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304224719037) (lf 108864469516324) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101715094462613) (lf 10939662380) (lf 97862709297188) (lf 101715094462613)) (node (lf 101717107974297) (lf 900803493190172696) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990887) (lf 927843783054721082) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 122607492628530) (lf 3490065) (lf 3490065)))) (node (node (node (lf 872488965) (lf 3244363) (lf 74769206706184) (lf 872488965)) (node (lf 4362346513) (lf 10939662400) (lf 891806189674348586) (lf 4362346513)) (node (lf 680003) (lf 8043681221830785957916) (lf 680003) (lf 680003)) (node (lf 1990771) (lf 1135026961187209306) (lf 1990771) (lf 1990771))) (node (node (lf 24740957921293) (lf 3391869) (lf 1044909887320686600) (lf 24740957921293)) (node (lf 33538124849165) (lf 702640709660016656) (lf 103360267583548) (lf 33538124849165)) (node (lf 1646737) (lf 138546787123244) (lf 1646737) (lf 1646737)) (node (lf 66528305946681) (lf 6375948300) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 99516339626131) (lf 1116982327987077144) (lf 1098959680723779604) (lf 99516339626131)) (node (lf 103916265447603) (lf 783709901133545496) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608357357961242) (lf 98963563216948) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 860285396503117862) (lf 2056431) (lf 2056431))) (node (node (lf 6107127819) (lf 1008901984982138926) (lf 103359999082532) (lf 6107127819)) (node (lf 94902964506261946789871642) (lf 8043708241229526974488) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1908965) (lf 9298276008120105762874) (lf 1908965) (lf 1908965)) (node (lf 3408159) (lf 1098983324787834936) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 846751500763168776) (lf 2617368583)) (node (lf 1400995) (lf 109964249923656) (lf 846774592655032370) (lf 1400995)) (node (lf 127008023060679) (lf 9150566931048665137180) (lf 127008023060679) (lf 127008023060679)) (node (lf 2007157) (lf 105012487356424) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 734172510832263184) (lf 127550328438796) (lf 9731956871)) (node (lf 131403384971431) (lf 1134986279256424464) (lf 1044943972181000260) (lf 131403384971431)) (node (lf 8929206034056095482002) (lf 1008926169741606956) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9445854497302812360888) (lf 81370236092436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691192343) (lf 927831143905607708) (lf 846758099712180244) (lf 3691192343)) (node (lf 1499191) (lf 7379481339386699038744) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 8265123228703135580212) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 1044957720237375526) (lf 8658034753) (lf 8658034753))) (node (node (lf 18143888187405) (lf 981891933230809140) (lf 134148203937828) (lf 18143888187405)) (node (lf 35738222026805) (lf 1116976278525575192) (lf 35738222026805) (lf 35738222026805)) (node (lf 9076870068535266164902) (lf 117655261069376) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 12818399300) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 9002776794681489833992) (lf 40133852274697)) (node (lf 11745419399) (lf 117660831318102) (lf 1098976173398622258) (lf 11745419399)) (node (lf 57729259986953) (lf 819754091852234796) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104933028069) (lf 1004406080123928584) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187977) (lf 963877532305375248) (lf 846777889042399244) (lf 1187977)) (node (lf 133602945179827) (lf 927820693310537744) (lf 1098987168514932806) (lf 133602945179827)) (node (lf 103366625961301253300994070) (lf 837765192497971246) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980598971) (lf 122605479329812) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 100066497314860) (lf 801734195516096548) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 6863008534118911098904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 7896107283534492270646) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 122606955724842) (lf 3318163) (lf 3318163))) (node (node (lf 103364831715476) (lf 981891933365026870) (lf 846767995316830246) (lf 103364831715476)) (node (lf 33538661785629) (lf 7379481341585722294300) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925227) (lf 8043744296414825070664) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 134155384815684) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1099000918718709842) (lf 1597573)) (node (lf 1826967) (lf 1116999922454822970) (lf 9002839863767970807850) (lf 1826967)) (node (lf 1564859) (lf 9150422815860589019164) (lf 1564859) (lf 1564859)) (node (lf 16040943823) (lf 981897975981359182) (lf 16040943823) (lf 16040943823))) (node (node (lf 7379382255801213173892) (lf 3178869) (lf 9002857859474782650376) (lf 7379382255801213173892)) (node (lf 90068884532266470469812234) (lf 6641512492847125954576) (lf 101160975941688) (lf 90068884532266470469812234)) (node (lf 12322920488879339913230) (lf 900822184887795756) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880247) (lf 105015306240012) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 900803493189935128) (lf 5906186252) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 6641530511643681980440) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900407449987498056) (lf 819754095744565300) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1056891) (lf 115461539381284) (lf 1056891) (lf 1056891))) (node (node (lf 101715094446217) (lf 138551552344108) (lf 101159633616932) (lf 101715094446217)) (node (lf 136901614297241) (lf 1008889885857677336) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925315) (lf 1135009369000771642) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 1099000916571226162) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 846751500762972168) (lf 1409392645)) (node (lf 10805813393) (lf 136352529055808) (lf 93464662982698) (lf 10805813393)) (node (lf 1459205866317692932) (lf 9298059818845317169180) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8255332403) (lf 9298276029010826690656) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887652997285959254020) (lf 3359103) (lf 828743699054886924) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 8264843985735028801552) (lf 8560181066288524214332) (lf 25841409253391)) (node (lf 1728595) (lf 1008916274136809516) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943320) (lf 6376062988) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 99516339658901) (lf 89620667007004) (lf 765693305077186580) (lf 99516339658901)) (node (lf 134702859460787) (lf 83567179038744) (lf 134702859460787) (lf 134702859460787)) (node (lf 1126021967331868826) (lf 7896107282434980642868) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023647) (lf 860290894061338662) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 1116999921649516590) (lf 108856349327396) (lf 10537361547)) (node (lf 103916399648923) (lf 8043744270026546003992) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047274567) (lf 1008916274136809536) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 122608163520572) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 74772964999176) (lf 10134560903)) (node (lf 10773132750418740527108) (lf 981897979403911246) (lf 97862441009202) (lf 10773132750418740527108)) (node (lf 127007486173319) (lf 1116978477548830748) (lf 127007486173319) (lf 127007486173319)) (node (lf 13724936103172250681444) (lf 105012487553032) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 878297594512916496) (lf 91264028819468) (lf 13892706443)) (node (lf 1466419) (lf 7379508356586416799760) (lf 115454627168324) (lf 1466419)) (node (lf 16376283284) (lf 123152819290156) (lf 16376283284) (lf 16376283284)) (node (lf 1153058410180968632) (lf 1004396185324437524) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838921751) (lf 1008895937198424092) (lf 81369766641684) (lf 5838921751)) (node (lf 30239992635415) (lf 9150368770466037219352) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 9298167918430513791028) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 1004400584847409194) (lf 17249050873) (lf 17249050873))) (node (node (lf 51131384569877) (lf 107214464221236) (lf 6789167522324991524902) (lf 51131384569877)) (node (lf 33539064504365) (lf 810733698323677212) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454227529) (lf 1135026961187029056) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391789) (lf 115455096930372) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740205143286557491204) (lf 3539297) (lf 7305712368694143107080) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 1008926176385433690) (lf 846777889579302968) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 927840484519739436) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905641205941) (lf 1004411577682149384) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1812111379) (lf 1008913528579162128) (lf 101160975794188) (lf 1812111379)) (node (lf 133603213631667) (lf 1134986279256588304) (lf 115454895652946) (lf 133603213631667)) (node (lf 118211661586583) (lf 1116988373153087534) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 122606686879780) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 10939269164) (lf 891806189405683748) (lf 48929945329673)) (node (lf 31339772813337) (lf 7896026202248525037592) (lf 31339772813337) (lf 31339772813337)) (node (lf 942183) (lf 9298059833138968330294) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 860288695843356722) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 1116992774085738550) (lf 1044926379994939430) (lf 778273)) (node (lf 95509714830349899919687724) (lf 7379508363183486566428) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7181262891) (lf 9298122893429356281928) (lf 7181262891) (lf 7181262891)) (node (lf 3506487) (lf 1044943978019749958) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 127558314950744) (lf 1597575)) (node (lf 1318945) (lf 113260637044800) (lf 846770194608521258) (lf 1318945)) (node (lf 11806492703664705601592) (lf 963856087936139292) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040714415) (lf 981902374027870294) (lf 16040714415) (lf 16040714415))) (node (node (lf 2885804043) (lf 3252619) (lf 1044909887320522760) (lf 2885804043)) (node (lf 129205167022219) (lf 7379382255796850196496) (lf 101161244491832) (lf 129205167022219)) (node (lf 1071978770998018190) (lf 1116994970222805036) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9150697582724241866934) (lf 122607894986764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 963859940656201752) (lf 134148203937804) (lf 10182728842672787832836)) (node (lf 31339638464533) (lf 7379400274593406222360) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 8264979113515059462196) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 6376095780) (lf 909407) (lf 909407))) (node (node (lf 828746454143238280) (lf 837765199141748782) (lf 101160975794212) (lf 828746454143238280)) (node (lf 16711622809) (lf 7600959361861928157208) (lf 16711622809) (lf 16711622809)) (node (lf 8929278100447367282850) (lf 7896134307331279798330) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 1004411580903374904) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 74772964802568) (lf 4630683653)) (node (lf 15100813457) (lf 927851487487967304) (lf 6936804531906789441586) (lf 15100813457)) (node (lf 1630279) (lf 9298086840443081441308) (lf 1630279) (lf 1630279)) (node (lf 16443662547) (lf 12818571300) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 3506559) (lf 91262015537164) (lf 3154255887)) (node (lf 11142328850567594852366) (lf 810727101253910544) (lf 103360267747388) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 981897974504865836) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554793) (lf 14966030348) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147957909) (lf 810737553593761820) (lf 6936804515414115024916) (lf 12147957909)) (node (lf 134702591025301) (lf 981868287690637336) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725718605853) (lf 9150485879449511854132) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 891817740720455718) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 878304193998700596) (lf 134148203773988) (lf 14698111123)) (node (lf 102816351084699) (lf 9298122867041077215256) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577798375) (lf 963883575726948416) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 1004418178241675324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 747672310840082440) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 113260637323342) (lf 891810588928819250) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 819750793317302316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724936101522781798452) (lf 1004393985495842824) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187857) (lf 837759150552727568) (lf 93463454760972) (lf 1187857)) (node (lf 32439284424723) (lf 9150395787665754980368) (lf 127550328897604) (lf 32439284424723)) (node (lf 1761367) (lf 138546787516460) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 105013293121556) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 1116999920441557020) (lf 765703198936973348) (lf 14429659287)) (node (lf 101717107957927) (lf 7379508360984463310872) (lf 101717107957927) (lf 101717107957927)) (node (lf 70925010313305) (lf 9150422830154240180278) (lf 70925010313305) (lf 70925010313305)) (node (lf 3162371) (lf 93464864260138) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 765703202024013862) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 900805692213264412) (lf 68723570860077) (lf 68723570860077)) (node (lf 13282196222757368004680) (lf 136347495825472) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506479) (lf 6376063044) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9731907719) (lf 3309923) (lf 9002812823478508863496) (lf 9731907719)) (node (lf 12416508041) (lf 1135026965952036954) (lf 846777890921480248) (lf 12416508041)) (node (lf 127556839325832) (lf 98963563118636) (lf 127556839325832) (lf 127556839325832)) (node (lf 16980549813) (lf 1044957718224109576) (lf 16980549813) (lf 16980549813))) (node (node (lf 3422773267) (lf 1116999919636250640) (lf 103358656905228) (lf 3422773267)) (node (lf 8929061900174174208146) (lf 9298059812248247402512) (lf 1099005860212703320) (lf 8929061900174174208146)) (node (lf 1108007568553853078) (lf 900815590502498350) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329235005) (lf 122607492284452) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846089) (lf 113260637044780) (lf 1044928579017981988) (lf 48932092846089)) (node (lf 66524279136281) (lf 9150404799263056248856) (lf 66524279136281) (lf 66524279136281)) (node (lf 876579) (lf 8265105215404137693238) (lf 876579) (lf 876579)) (node (lf 3326217) (lf 105015306387506) (lf 3326217) (lf 3326217))) (node (node (lf 778255) (lf 107214866481210) (lf 1044926379995103270) (lf 778255)) (node (lf 139100905971869) (lf 8264952078723155656732) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040943787) (lf 9298140907827865796680) (lf 16040943787) (lf 16040943787)) (node (lf 3359035) (lf 14965997642) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p37515 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ff620c869302ba0db29fdc54d0eaa159a9fcc22710ee4fde0ee87ab902e1eaa9f3c23327cd4fd611d8198a7e71bbc1e2456b8a9a15aa9f8c41902ba0da29f7c86f1143228c4505047a7de411c0eb81d92059411e82381d3207d4fbe822903703aa424a9f6c429007e048c9ce843aa7d710cc26c53dba7b6309c60b83d117d54fa62ac8699089e13fa9f3c54d0eaa159c9f2d37526414f6e9ed8cad07a6327a2b6c555047a1d642b643c7882e0f1a9f1c203041a06629f0c23d0ad91f5640487d4a7bf4f7411a820d03d1172e180802b053207041e445c78b96171c39f42e584960b929eec23503314f6e1ee83e91b294f6637783c6a7af16dc02685df00ee4f56443877d90d21df299bc23b03411f6699b87d8a7a702fc16053d1846e0ff49e643c9882e0f229e7c4170dde0f229e6c1b903d54f2e3a186550e054f262d285dea78f092404d8292a78b187430c859ea787138428d53c18492026c14b52eba5d64b6c23792caa77f4c7423f52eb88ea11a497553bd962202bc62953bb99a6313c0578b0ca77314546f853b7988e33340578b06a76b1434283850b1c054ece5958aab015e2d129d8d3b102fe05dc85b53b1a1ee05d485e53af88ea169421d4d19a63e4ebc9d88d0f070e34629d8c37b06fe34c29d7d31f16d62d641be8b5ca75b1cb439186d4a7571d1438153a982be13f29d3c203041a066a9d2c249014a0a5a410c86910414e8e101820d03414d4e07d803d06564d4c9a581228f3321a43cc53a18b661c4c341539f885207549ab9365273b208c3cdc8090f354e6e2d785c326f54e663a893978c2221c4448888f0c514e563088415017e0afa211c747081e08cc1f58422a727184431453918e9210829c7c54d0ea215a29c6d37b0eae1cfa365c4310ab6156423046c38d861b2c39f47e3814a0a520d1c8a90fc5067e0cf820503454e2e08a84ce86b7104c1ad53898ec2206a9b9c40f26e510e601a8438a70f10c402f80dd08c14e1645c87d8a70721b43d3c8b10f4d4e060af81a0a6ff1d442a6860f092e4df63159337106d4dee37586e90b3d4de6308862aa6ef153411993730ad24dd6409887390ea21ca9b9c23308494dc637381b107614dbe2aa856ca6db178436653678ce21c520f7c64b022a0bf20f6c1ed040607ba9b2c31701f204929b1c5a704b9450e2dd8053089520b6987877780ea1dbe3dd876191561dda2bfc7610afe421c8cf8245105a16cc95185a10b16161c945876f04ba0c0c1958327062a450c93f924302124d923b7c57f210e4a2c23a882d252e10b42d087c10ede208421d46d7896e134a369c6d70e4a1b4a416c033233d15fe87b85a10b664a8c9b1928b0afe10d4410876f0f82467c12293670042162c2c3936d24224c3c12e82af06060c5493f882d24854db6410876f0f82467c12d928a886b10a421a536b8b12160c23d845ca6c74a2c8cf8041085209142d992a30b424d8c021914306564d5c410876f0f8209729b1d19f008209149b185b3254616842c58589005610f4410876f0f820974195831522860424921443d885210f29b4c23503394d8e9b19367a33e01049455363a6c64a2c8cf805923ce091c00d85b3254616842c5858704ba0c0c193831524fe490c9b2c2ff076a484412d90f6a6c7016c949928b0f821dbc410842b0b42119c21d457f88c615fa9b0c8210ede4d7e3e0930e8ed71dac44c865ea6bb1a740b4836c905b0ed417f457fa52e15fc3b0c5af254115fe9af935d10421dbc3e088190ec220b421485a10b060264012801900223e947d3846708ea4a4c843845d08be123c06b84890afe17dc90880a90b66467c95180ef012e057c12e821d0656064c8a1535f807643da9aec4290b4210f29adc82d1152206212dc03b04920aac2d6825aa6b3064c0c6821ca6af16a401f843ca6ab03ec09253538b560cac12f53518d3a05a427e534f844e08042b387ad117221aa9a6c12526971efc3cbc8890f2d1ebe100885911621eba9a4c6bf0d8a1cfa9a3c1510d0e06249a2c6bd26871e8443a88a4a6831bb429b533fa67a06540a4533d820a08740c78148a6771bdc1e24105820e041410e531b8ab6187c24f47cb84a20ce498d47738ee61f2a414c86910514ce6390862b116e4cde45c888aa66b22a441648258ec220923e6c8a90f994cce4408897266121163b58844910716dc22447658eca220a998c5df0aee195a3f4c76b0fd144ae417889f10851f1e45587c690671dbc41947cf8f8e22ac3e747e7a256465c19d91a68f8b22a43e247d18fce227c3e8532f8b72177a003c007000a1302996c8710f1b22443c6532b82c6059c015532982ca0584015532782b6056401553258dda06ec29b5323817e039a990c40f0845021e198810905f901fe03f808700554c7e98f9321070a0de45b85321a63e35ac1bb8b9aa63f0e0c1ba838116fd4c7622f84a108c14c6e084864105f94c66102820d03d54c5e11a815d03414c56103820f03d54c4e953832723414c46233847508e2428a987c24504b54c2e126858f05ee09da983d30926164c1a874d0e9218a0c54883530ba61646d41839252a6134c2418e83050632464a986c72b0e4606e41e3530b86160c848c15307a60e4c269848311064e4602984d1a5061a491a983d195247e0c54942530587020e0c498405d80ba018410e4437885210da981c2330841) (ReplayFast.packedGroup 6 0x3542a44c753291152a63cf878aa94f0974a52c7c31045528e996856aa9434e143c4549f884250fc0c4549da6520dbaa4dc0cb092d523ea308811111e204c41e878f0ea60894a1dd48f287551c66aa850328e152661128541283d525e37c8536a8ab089c057941b28aa21c40fc878d01c95256281844129271a2c0ab84f2a92305741b6548f895a128c69f8d450c1e5236060849708de18aaa45d32128b20392a44d461290f51143145485838a14e23d5c7ab1169520e0d886e70765516e9c287ff28b60afaa40c2f506d151fe1038213033551f60ae836ea8f70a941e55425a84a15a2a3cd459264151de0a88188a8eb1d249905473837614e2a38cd4d28df1314299546d8c1e1252a35c5cd08bd51a60d5853f28cf1b7c29854658e261372a2ac22728a9518e11a813903cd51763a2945d283550f637088bf0c220a3c44593850ffe50f415f4719838a1be429c462d8e6a13fa313c62d0e32189aa30c22528bd517643688711132223ca2e545f8ea64c82a2ec7050e3618a2a2dc71b076551663c78812a64b15642629324a8af1d549905455a836514e9c181dea83f1d54a0f545180320a9aa27c78d01cd5136447862aa897502421a54498dda14e2a23c60f0882125aa22c8151129510e3af8818a88350dc2b5543f8f42204aa1ec1f9076550ee07380c109463512a1cc569286f21cc44954358f22039aa19c8370f1150c630a82c0a85f1e44315542d908a207aa15c6df0a5d50a610981a0a84f159ca12c705284722644365421a65a039aa0fd321102621cc2b4541d805604b40ce53d790f221aa9e9c1bb1aa14ebe3b8886aa73f015402b821ca7371db43d95391840221f29bbc0e526db18a43c8c791112916064448580a6cf113427f53658182039a9b1c5410acd4d4e4028876a69f04549a3c64b05fd172e12885caa66715349a753318b464cc298ec46f27ad20b6019882ca60714349a348c18b464cca45fc745272522f62079376917700d49d748b9882a4f4a45bc24d273522c62079390915f09149a94439885210e2455c03f273d1f8e2fb87e2910710ac44148a9848a4d8a451c03f26c9227e347936c91231d5c9b342e184960b8212bc24504ad10962078424857f105415f429784920a5a14ac24905291236216848c90eb08bc99145698a9a15a2225c42b08950d76209835c84d7091c1354267848e099a134c24704d10b0620a82c08577105415d4489885a1222161c41505850af620a82bc84bb091412e4259848a0962149c2490525097e122825e85d3092c17442e784960b9a171c24b05c521a620793028843103c210441f881e107a20ec40f08392176218931c902f00fc21b44c1885e1302224c42b089112f621784bc897f10bc25f452d8a9e14b2298c54f0a6112562a984948f5b205c3d64815902e2052402c81710091fe640b87f88fc3205c3f04791902e1e42100c87504011ea643a87a8907b21d441e480990ea21723c7c8750f1d1e8643a87a0801b202400647c390121f0a3c3c8090f0d1dfe404877e8fd720243f5476d90d21db2433c86910cd1e164348784911f2244447483b912220ea3eec8910fb91fbe45187ee9097228c4254899916222ba42cc8b110b1200645888008fdb22c43f647d791621f5a43cc8b910f11dc645c877090af22e442b48499172212241bc8b9106d1ffe45c87fe8fe322e43f8488991122262432c88910c921564448854900f222440347fd91121ff20d9c89f0365218e44f8862905f227c4174783913e1e0a429c8ab10a51fee45587fa8f6b22a43da475f91521d7a420c8a910811c86460872090ff22ec390487d917e1c8243dc8bd0e4121e645b87208b0321f42c047b790f616023dac8790b011ece43f858084031ed410047b18f6608023d6c7b704011e8e3d882008ee31eb410041b38f4606ca006c77100191db63b6800c8ed31da400647678ece00323b1c76300191d7e3af800c875f10441d743b188220ec21d9c411076514be2a7852e89db154427644f18aa213c2277c55109dd13ce2a884f2892f154c24b4487885a121a245c42d0915130e21784c28acf15342b345638a9a158a2b2c54d0ac90b1e12782c6a7f708cc9fd53f3882e4fca9a0c55726814f862aa93e0a75315649d453d9882e4f62a0dc231271d50663aa9372a74b17dc9d2538b8c964e2a9abc42926ad505e11c936ea6d7016c9b5537188224dc28a1c42b22854cee20b933a85a3106c168449f8ab6127a150c24f05410a9612782a48547093c15145338aae14ca043c251010d0dae20c836a86df10641b7437188320dc21e5c41707950f1620b83c48787105c1e14277849a09da153c24f054d0be612882f885fb094417e44cf8866133a22fc43108bd14062ac850089ff156427f44fd8ab213f21b4c41906d10db620c836c8603094418042fb84a20bea17fc25105fd1186218846088bb10c422e44598862116222dc43108b513e62ac84f889f7156427d45378aae14da29ac5570a6914e62ab8538a80710c4a0153fd872e4ff29a8c55926a107be12881eea6bb10649ae5415830a504e437879f91461e7aa08c1390335503e01f843aa81b163c341484f90ea213a3fac8a30fe9502e32e94099042226a163c2c7014e0a92a03c7991135501602c806508fd500e03285cd08c1500612886ef0dd20c029ffc0d901aa00aa21dc4290875)) (q (ReplayFast.packedGroup 6 0x4dbc39284fe8d6f1a1c28486b6a9f31744a7c847ea9bb032ca6e551182be066aa65c53b0dbe1d1c11394cb07e65442a93c2310182549c2b555a3846e07aaad0c4712791567e01985ab0642567603b876f04b9566e025803500ee4e2421b5599845a565e0c2879f10de15aaa4bc1c5292d56563ab86710da1544e3a39512ab271d6c3685591819a033c015558f8eb6505aa2cd45908490ec60d486e10761563634d8370ab171d1c29d8568ab131d6c9b755878eaa56126a2c2311a895616118856aab070fd414794c4ab03054434384f086970b5c327834aaaff16b421d5423a8461c1aabec8a1111e1af438e8622a8a7089c0d5853d28a6159aabdc37f029e1a241ae5579a7722f2c5d2850917714ee69da93b91c4d55b666c8cb70a2a2d02ab4d5692ad955de288850f165542f60eb81d921793356abb8cd50a7a2fb2abbc53b0a822f92ab4c5112ad155d60b48500a95708b4a5555738a762cb2ab8c6df284955be1168188aadb55ac6fa8513174155ae2828507175155a628785031779322e34386ba8227053c0a88c8a821f044c087821caacf1414591556583d64f340db82a69b4b1b8436f8da4aac706e41fc81e4aac308ac1f3874907021082aafc41703720872aaec1b90791556e03794b097a72f4c29d8bc4aab308d4a8494109a9b4c2c6a65521a91e548401555578ea21b7c29d8704aaab09b41685409a812195aaa9c0d7015554160ab9504aaa30f441479482aa9f17b4145554d83c60412aa5c3032a324c1aaa3c3b32a8e4c82aa4c3b32a8f200440654eda9da10eaaa2c5fd054934861fe8d20a8af08cca2b554383724f62aa0c37515c954fe11793950ea64e14a9ec80b0849538643c94e0aa77532c99680e4aa731d441188d30aa6f055c34582010fee0d6aa9ac12d027a00aa56fcadf01c954ce26284fca75f15342838151275e15aaa98c5b30d0554be025826aaa5b01bc0c4552b844e532a401c80303b954a60218096aa4f1254a92c83b10e1548e0da8131080607a2a90c1b50262079aa8fc2d926e1547616c83b0aa37224c314551982120be2a8bc16909fd54560af84feaa27159ca88d4230e05543e1148d30a84b1d1ca12550da84615a2a85c4330a6954261069462aa0f07ec07355058d160d6aa81c1c30a715076a0e81a1033e04f4993541d81020224993941ca877183c3c4878f106e224ca1d550180360522a7fc74529fb088ca7dc0af26ed52e6a5c8838a9f301a40735433a866039a401c7a9100553de3cf87a2a9eb057c9b354f38eca1edaa78c4c526a153be3c38822a9db177ca75c765103553a6021939f0055539ea118566a9cb12dc26a54e387d23562a69c79f2993203c21254bb82ba0672277c50702a215ac2779485909621baa38c88f0c4d4f4e42c886c9ab34c840ef8d558f52204a6a2c0c101c934fea52843a9a63183c060937698072124435856a93b327642588c0280ff06d40db807e99d31f643144c81836a06dc0154c039aaa300c1198d30980735544ec84a51a8a300c0658ce8980727642528d45095e34fc6ac948528e2300c11b8d3128ae4f4c64054b1829e0622601cd5913b212bc69f84a51a8a51c46018d312992515aa38c60f0ea2204c4088873107a223c2b5943b892e11ac3154d5b837607aa6a6c36505f92b7e3c687b093b33564a698adf29762b7c4ec8d5928e208e4a42943b190234c49e9945e9a4306e49e749d99aaa35643a882d5190235346ad8adf046251c4a588203046a2dac4ec8813102221cc3c7883d111e15ac2888d3f0942351430789db8182125c31580e7087e1744034847e93b334c4a4289db13b2515ca0c83d11a32348413693cf0536538aa58d4851aaa51c40f68d590ea232046988adf04624f3469083d128ae204c4398139296215ac5b585111a7d353656f823128e2353469854e383724f641b99319279a08d468c836f05ee1a6c302859ea9c3222c3144d4d8eaa3532a6fc6950e7d537630a84948c8b191439f54db8c2a0afa6a6c3eb08463534a0f54d98bbe535e3b287ba9a9b3534a6ac81310e615aa9e9d3cd07a234826a8c6f707913536a42931927a614ec10182351aa22dac2838d4d098a14dc39684fca7a7521429d93d303d5534e3a98d30a9a31d649b7547587da51d2a67c0bf01c951c6a388c02a99b1cd416854cb8a821d1c2b4547195be51c46988d5904461d4ca1d94c928bd51c6698947129930fa464054c787da5262a38cadf1ab235543aa8223283e517c29e881310223544439888f28e215aaa62c1a90dc20ecaa61c5fd054553063a494bfa6421c1409ac899101904a609a8129005552f614783b2a973212c2794ce985a633a2a42d4851ab20f342588d3115be1d4c11794b8a97708bc69854b9a876517aa5bc06f01cd50ee408888f102620f43c7943aa90b35646aa87511a6208cc1e6945f102621cc2b594851a7e52c66ac8d550ea208cca2f8811111e52c2a5ac6ed28e55216a4289db13b214445b5813928c606d40db93a70112020401554b38466507aa20d4410c5151c66ac8d550ea251c469f94b189423514a57c60f0c5151c66aa851128e2140c5b5872d1a9a52b626293a8a95715aca098188a91f050c0f354859ab2300c1e6948515be0b4c6748d3129131844a445485980652146aa83cd291e34c2a42cc03044e102c1e684011a621bbca0f853d290a) (q (ReplayFast.packedGroup 6 0x3a941558f5c81ff592c73a96470b4e091472e95fb081a594c034930f0f721f043dd88250efa20843b28ff71c863f2c7529641205210ac2db8fb92c76112c03a85df045205443af80e101fe040c3d688512b01594eb258e752c8e169c987964b1cea591c2d38e5d2bf61f04410961b2c3a3972b28c6b50bbd586eb0d843aac9f208c3e18e5d2c9639d4b2385a72c2234fc454564d84f6393ab25ce5d04f6592673a8033008239c2b23ce5d04f65924b088ec12c8e39d4b088e5d05563bd47b95649ac222132b23d6111cea39f4019930f2c221f044108fe71fef39d40198ff7087539d672e827b1cea395c0178e8aac8b591401a802f1d495916738803b1c9d590e2db85dcac8339c40268fca9ceb39d478450299ce211bc7e54e75ac223c8c2d28e5d2bf609ec73a843b10361d9413c8f0f1e0240a4ae54ff7ac223974afd847508d23fda560c37b158158fe02080351cad58f66b0837f1b75405607d841708325784180864120293c5e07c80fb1dfb3bf4af08f16ac7702747e75639806a10ec9c48074ac6f20a43d95635806a208c40d877f0eca01dc1bf93c8ac670dfc1c38c869ceb119c23a8e749deb105c20c841b05463bd4150484d909a169c2d28f08909b3f9c2d68f22907720ec4265631869a0d14b17c417083258b60848300ac2f05446459613a6860612814c6b51e353fee020962d04b93ee602680769f5f1ab44ec4f99807a05d4ace4f779e6e3dca7aac5950d0534fe20b83032c4634fc7848f7f2c5e0c347f595bd1f6534fe18196232bf6106469f8f231e1e3bf42338f551e0209fc72b8035009a3ddc793863306223c14aea86fd0876208c40f877f111201dc32b8f8382da574a7bbcd3f0606588c77e8f551e023ddc766830f1e8e3c127bbcf1b2bf63c3c13f8e57009a00d479184670b6e3ebc40c84d1104a3c5c270844a9eab0c0c20b830b060a3c9cade8f049a7f0c0c7bb8d3f061a0c1c7aa8f992baa3e0a7d7d5fb087611cc9754f83808257ec7c14f99808257ec3898f839f8e3ee47cc84670876585c13f8e6c9eab0104afd8ffb20523ebc2db846704fe3a040269613087534feb1195fb1f2a3e0c7c88f55008234fc9874f55882e3cdc7aa82a92b7a3dea69fc4671a7d3dde1819623062a0c8413c8f76ac5f3c2418a8f7ea9af535c2ed562d8f761d94ae5562b808258a669f825cac4f01340ba8076ac4b09ec7325623882e106420d82fb05f2163c00d82769e5f105c20c8feb1e5e3dfa7c1c41708323e0c7978ffaac430cdc7d9561b88ce11d4b0d561f813602d2b0ec27b1ce1586e13d8e74ac3309ec7305617806611bc026841b10461dfc03a961581be0b52b09c4191046206c3bf87c30eca01dc45485df02da0c0c1c286a107423ebaa79d4f30bbd584613e8e5ca9b3169c18f94d8ac1f17dc244553d8fe254f2b06c5131c39579e2d183172bcd582e4228826ac13169ca6cd4d91151581e01988a8ac0b141c71656038b560c5412e4b058a1a144c5824b07960e2aac2838b108edf1dbc98756018aa6032c10055ff95320df454e534b81f20c4c9a555e78c66579aafec76d0f8157ee20c841b2bf317340328276a03b57e4afd90210d5a4072afdc6b50d5e40a2afccfa51f561aac7d74f3b807a0c7c0ba934a9deb163400c82769cbb3cec77a80410b5a3974afbc3032beb529c21e55f38f8609726aacd5503b957c60bf8076abdf00cc2d684732bdb34fc12f55eb80b6117aaf4c0a50bee122aaf3c6ab0cb957760e495dcabcb0f8464a4ceb99d60dfc5a655e381de025aaf0c4170832577e08a864b0601577637e8406abb7095c3de80b48007000c00282970fa20b9aaeccddf06fe35a2addc41b05a93d46656837b19213cde20b841b29853cbe32082fa9cbb397477a47bd8f061ef272ed5bb1e5e397418a8f51061a3cdc7a3c4172b79397672e82851e8d3d36239843a9e8f3d342d38f3b008222a43e08821087611c47a355d797ea2fcc1ea8c04abab105c201534b82464d2c45455d38d420e82ae6c46f0b6e01342254e5d9cba3ceaadcc03d1e67048c769d34b04b9397672e816d0b5a010412e87c10f323ccc76995b90245572e23385b727913cce72e95bb1e5e16b4020825d0f7221043e088211e65571e2e0957f8b5e17b27a1c0412afd3cfe2e0845e9e673ccc39587391e8e3cfc7a886d10d5e276279fcf471e7e2764268843b1e861424ae2c6390206130279fc215041206843958739050e1b5272ecf33042a106439c8d192b8a571cae685eb0bc6572c7a38f3b0b5a11cc232825d1cba3cfc3e0805b08be1e6427e95d309a23b4aae9d5b902f2048aae8cb672b9f2d9429d8b6cab9b10647998d190e561ce436a55cb883257266888b5f06f63492ae3c0411e75571620c8f331a321cac39c86d0ab77105c20c82fb05f2546432080f31da63d44195803d0b5609743e087bf0f32222409195bb02da1a841d08d191e65570e12f865d2b8322243df55bf8c661972adec713080556ee20b841905f618bc320865d1ea156e620b841901e603e417c8f2eab6f0e7409f819cab031434ac055b587ce22c2ad9c4110dc221e268ed5b31a4a0f5468e55b387b60f9c6c655b187aa055c34582d906ea0d6c45895af8fe2202aad6c753291708bca4555ab80824d8421a46458c921912382c6e10e0956a601e8256ab4f19a433d93c4ab4b) (ReplayFast.packedGroup 6 0x2ede2aa85590aae387c7d68c49176e2ee4812853d0a762c8c5df96890ce219fcb428bbcad131cc439485590e6e1b3c38a8bbd07fe5a165b183831725536e06594da9893387c6248217041606726a4d67b09b531268128fad042e15641058557027204fcb428c4118925a1c8158671203e06846a4853d1c42143c04a8dee9a93311c2878095185931262ac85571a9214f45fd4c41988215642ab8c48ad0b04fc7d685550ab25a146a5568786423c92b42c2170e5215542ac820b0e6e1b540d08e2706f235fc13d836e9c474dcc2b44c499c4614f4624568380823c92620c5590aae14ec2a08c40aceb4e7408f485390a6206ab37c7530c1e08bca268424aa1f1d44a0d9373a86e18aa70fd50f06e615542ac82110aae40949b983cd2cde389470f853d28c63112b37c5550ab2189c44a88152cde3734b39c753083d59be2ac82110aae50646e5853d28c6307a9b9d0251d8a15542ac820b0422156c7e481eb03b2310c61c8c1f188a1d549b9860f289b5134408550f8ab215545dc855b175a0dcc5dd860f0ea218ac44a881528322e4a9dcc0df09694dde11987550dbe14ec1f395b51d7304d43814e518d4215542ac8513277105f676285a52ce63ae4b37967508763b1435a8e9f0506208c40d87650efe20643e28ec50d6215642ad8e5102fa500c755950f1f7105f67288ec50d623a442dc804b04d2177403b8075017e18440be9376acdf3b14b3985a52cde5a064438821086959fe08584ceacfb14346a5567b88664e2ab3cc32b04b9543e40d876510461dfc40c88250b6e593c02685dd2a1e01d2b3bceab28063a42b3ac0411d1d59ce2ac855b08c611d42338e511d5659c602d845aacdf16942ac855b2b963aaca018e910b72177c231847508b6016c72847078e8e1c1ab36c759282d59ae34381510e9e0e1c212880f0f3e212c450818909e611bc35e56698df207141e4566787da0f845c154bf8e921b7ca5f46378c6e1b84173546b80ca51aaab9c3fb27b12c965929573164d59961c9836eacc753ac2ee4b0788e21694b284b05960a2c1ab30c05304d1587604e961ca6bf1e149af565f8b821172b2ac2af2ca959762ca82a6acb71bb42995659858a5512b2bc5a7261d595619281d3269a097ab29c5b9009609a2b27c5b708de0134224564d8b7254bab12c4ab08b91d8e3e38762abbb0d7c17e55758f36048aa16c69d2ae91fa6020825e85c300e401990388007000c2b982590f721f340d182e080070b8c00187e90f7e095a7a3ce972c820c3475083031e8d4c0ea16843c9d0b589412f42e185c60b842be800b052d397674580a11d4a01042d695dd1d2e3a147509303062603e412f87c10f323974092564b8a2a314ab11c19b05120672aeecea51d160284aee85ad0082588ab24c5ad2c8f010412e56239d2e3a1474d80f9062609743e08799024605e475a55dd9d163a942d6804101423a5c74280f9062657747638ed32c455776319831301f25772b20c5ad2beb0104afa562581fe1f02b11c33d082e10640928123039205b42028671074156f620b833d2b79586e0d187b8abbb00f42d595dd04b95846a3a8771101535661128d58abbb105c3e087bf0f32222409295dd0cbd546e081951aabf716b4020930eabe74d8421e551b8c72130a981c2a91e6e3a4a814c3510711405600582e69fef0f5463948a7902a229a7e5c22b08493e1e3a786bb1d77229c40a84249d631d3c212409f87da3282027c247013e013c0064e758ee6208a72ec1d71d751bfe3e2826881433a2c05085ad1d49028605095ba8a6350b426040ff904210f2050c6ff1d0a028475280ff0a6138f607990148a63016402080df063e09743e0877d1a7e3b041438e4e81433a9402086ff01fe578471e8eb11d0a3a6c05085311d8d028619580a08a63105c20c864106660bea050c25d0c6203ec2178059048e10343dc87c10f7e21043cc88890982130c9aa81230cba197c286868702a21b7c29f81ab04421d0c35e9303114a012c40482010ebe02842984d3f809605d40384b4b86563cba37fc6ff1d490a4613282910f691bfe20c84172a320c0c02086ff113b57cc44e46ff8832105ca8c8335060658bc31787cb1d8e3a8432f86ff1d7522ee1be8387169503fe20b84191d4a010407f87cb2c5e54643178303066222a43df88891d8e3a6c0aac6ad0cb903fe7428ea5008203fc45487c110424d5c02088a90f8220843cc84292bc2105c20c8eb11d8e03ec32088bb0876048c1808e4f08c605b4009801b2bc503feaf0841708320c0c17d864109b5016672e8e752c8e169c02c803302aa03fcb11830311521f044108ff71d4903fe0aa80ff1d2d05560aa8e7500b200cc07f96470b4e39747e78f8708ea10e4b11882306061f0c4544155813a10b473a8059006601a407f96470b4e0914b088e5d2bf6103469f88a90f721f043dd88250efa20843b28ff71efe3f2c7219641205257842db844b08923ee43af80750bba177c7ea81550c1e124c11481010e960804a8d40599cba106420d96252c36592cb17858f04ee0164b24564b9cea00f40208edeac3b147c245561b9cba5894b1183031cea591c45487c11042169cafd961b2c39589607f96251cb9586606f95ba9deb01d49ea85dc81ff397407f964b2c9a397477a8e7505565862b25ce7501fe397477a88512c8e169cb278ff690a3)))) (q (q (ReplayFast.packedGroup 6 0x1904084833905fd2f1e39882111ec23da47b58f6f1ee2169401d851f08e210f440c881b266a21043b2961d2a3615d47ab864102120ce417f83c927421a849e4452189a2013c10582110aae14847868f211e323c542d2803b087a147c04e88191046207c420878710ca546c77f864102120ce417f83b503d63c1c0ec80b70a8e0fc45fe45218bfa16cc027885b09a2148410582110aae07ac5e38fd91fa63f947db851f03b22f925e3c0390b4e10f45dbc0390b4e4d82290c0390b4e15642ad82af167e3edc7e28fc31f7e3ef428f843d10321f1499a88412c3a546c2ba857d1efa130c25e87cb001213841a78fbb280609ac79c404f8a423b140278f25055e0aac7e48f75167f17f4451c5b310b71c4c30345219fd23c942d6901f0a4256aa3f4c5ad0fd1201602985bb08911da62898e10809f013c7f446d7908a1da2027d683009d18de25b84da88874fbc35e404f8dae2edc81585a9087a207c44488190346208c2218e490ab2152c2ab901308664e2c7c98633009e3bcc80f8637167e197231bd025205618cc221850d0a262cfc2aa85590cbe352c29f81451885013e319879b0b5210a418b88a301f2197c32e8221035618dc17382e50a7e14bc1f0814f10b6217c3fa88050f5a55ec02794c4976f110c39485550ab21cdc2ab901f0d9a2edcb028e20976f15542ac85570a1a58325bcc151045a141c3a394150acd2cfe18a8f24913711ecb38476b80b61b2a221c4431d891a8e3b5881e8a4314842328ff889cb3eb426944438d463fa401d9005204a02742168bb70ab2155c272901308664e2c2688f931de6407c12580f903aa047c3c987970ebe207c21b852108863fe2272c4e50422518c7f4803b200a40945db82170ab21cdc2ad851f29ca04fc80f84e11ff2500c290843710322104a8d8f930f9619041b7839727422cfc0ec8fc88d4740945bc889b20561a8c2694b7980763fa244dd02b09ca15642ab889b1fd216a421e881f11121b5c809843327163e4c09f81390c663c9415783151f92197c37e840a967f15542ab8c4b0a0a313a44dcef303aa3c942d5832b1da6049a351c5590aae10cc9c58f931fd23c9401d85a9062a3a12291d575104514862ac855b08c611cc22d805b1cfd03262aa855b0a41031606280c90ebd14865d88505176513962aa820b0422155c812889b164a079c59f889b204a15545e68557178e156c5da86a3176e39242a584d1203e404c27284e30a0615842af85230a422eac2578bd1155a183c0609390967f409459f889b0d4616cc7928ec505563dd4491c5fd0c0d04d609a87008d47409444d902b0d46248c5bc8ec51e4a0c547c98bd305563dd41da840297a740945e98b3f8aaa2cfc29d8b40967f155c59f4bd3a04a155c44d86a3124640ac5e38f25062a3e4c7d690130a3e40125bcd02511361a8c491902b1f920c9c79246a38d463bcc81285550aae226c5adc14516491a8e81590250aaa155c44d8b2503921a8c1058211023207a45ad8303065e3e4c79280f9007a16ac08eced302392d6e812889b2056248c1958f24924715542ab95d091373c945bc871316f24ce40e48b5b1de600f449186fd204a2edc7248555205616ac1958b67024e2d743cc875511362f4c3438660a6732d6c7798923204a15542ab933920560cac5b38b650a7a2c5a99cc71316f13eb62ac85572cf52d6e5bc871320563b144918b7916b63c94812855526724d1c29e8b671f5a2d029a3c55716ca3eb459f5339962e2c547d6c31505563e4c7ba8c49876a10025dfc0412be52ef61b883a096b73c945de8f9316f23b141fe83cd12461a8c1b98b5b062a1c4c8154b5b8aaa155c5b38b6516b62d7459881b10dce1d5411982ab2a9210825decb7907fa248c5c0c10905fe4d1c32084d296f3082c10881eb16f2248c39887290e2a2ef47e48bb7203e13448098fe909c23fe45c081091f260c347924b818ab61564a018f4f0292003c021845b1cfe118cacd4b7992461cc43948715177a3f2477983251e49248e35187310e52248c5b6c67f0e29248e18186fd065e1c4c19d8f9320563bcc79280f90c6616ac01e8123280e197a351d0250e621ca439b85571f5a2e043678b6d0e2a31241ff96850d462f1429e8b2a8d4740947d687290e6e2e043678b6d0e62312438a83ff2d0a0fec8158e49042e155c3a686a3177e24944918b9506fa4ce45bc4bbf8a96156c29e8b2116361b9c5df8b28ad0b085c2aa87371252249c5e58b9706fa2dec99cc6050c060db41b782ef1c3f09d42cf4c4997021cc43948b6d0e2a1cdc367902b1f5a409472485552d0e2dac3518b670e9a2f4e2a585570ab62d945b0853d162e0ff45ad8b690dce2efe307933896db1ca439b8b810d9e40ac81285550aae2efc6248bd316da14ec32a8b6496db3eb4b438b6c98932f345b3865517952efe81285550aae2c941058211177305140f34b81a04a15542ab8bb9177a2e0433f8b25964a2efc5e08541178d2efe29e853f17992e065dc8bbd1f5a40941058211170205140f44b81842e1cdc2ab83ff066e0db45c08b79172a0df433c8bc4970315542ab8b81172e2dec1be867917952e0629d8b9d17020df433c8bd2977b40945db85550aae2d9c5b2853b16da19c45b58505203d2ee67d68bb7042e156439b855b1e4a0c7c1838ef31f261f2c80f84d106de500c80984e11ff1) (ReplayFast.packedGroup 6 0x1aac5b5476b8af6397c0bb803326964d1c19784770b4e1484320876b0bbe1a849d0476b8af6397c0bb803326964d1c7d68ff101f60cbc23b88870f321df408f807b0392037c20083b51dd515ee2bd93388d9700f4b2a457b88f63fe22bcc03d2cf114862da85b90b6e15e472f876b1e8214849a3857b0d9514862e885b50b7216dc2bc8e5f0ed6361429083031cee4094aba83191da63eec3208ffc9cef1daca0346cb84fe40922bcc5b90b6e15e49a385210ba23614189901e8af714841838d848af3567423b80690a420c0c2db85b90b6a085c394855904161cdc2ad85d10af240940d086d502fe55d435a8ba91da619042bd940308fd15ee10b87371e820dbc365801b05f915e629085b70b7253ac2bc94f31da515e6a7585210c8215e41928d848af316e42db8fad1fe253ac07d959d02ee00c429083030af215ec2da85590ab640aca0186cb1cee3ce4023801b0eea405c3af82ff01360ed4796559d8b6e16e42f853478ab2156c9a355758a420c846c254f386563612290c5b70b7214842f854eb8b7216dc2e893baa98b19c420547958ec21e52a51c03d0245501e13f8f40a7833eeca018f388a4314842b793611b094eee0649016a6c301042389628a68f3e14a018f309fe315642ad8f4528063fc299cc27b1e8139de2ac855b08b21b2c231804700ed397e2ac855b1cee500c72f502b84f23d02812c5590ab63e7ca018f34a03f032402785b90b6e405e2ac855b2ced404e2c38606a0131f143ba500581923a3a6c2c5590ab636127fec7290e6e1b549d04ff98ab2156cb384fe9809656727e4cfc32cfa2d9a7e1c5050a262d8a0bec0c902f93a260648e889f2711ac2338fe09eeb20948a14f6b87023da60c2943f084138be7178c5882fb05f475440b7855a076405b4f5789a23c62792d4eb27913bce2388ed72b413bc60108148905b012c4164e2f9c5e14f471a4eeb8e76086c774c2d504f20b4276ec19702913b5ea75843a9cff11d421c4e4d88ea58d2724c5770cb9390619d840a9beb17f41534d858b7216dc260cef728063c42064c4c1019213723f0cc350a7a380a36bc6d70d5a1aac7d346d7a0461ad47d846b1a6b610f22f9c0c104621776a5180e68a4315642ad85b90b6e3cf4a018fcc89cf10b43ea81030dad032629084c1009e1ca42ac87370ab61b342ee8fd31fde3f8435585f309ce3cf4358851f01923f64231846b1d8a3f342c784588d633cf47f082170aaa156439b85571c4238b453e84d30a0e4e2c5e28f8106e2065c6c283511f3903262dc82470d56168c216851f1fb23b14064862f29e5139e7f78fe10d56168c2168e410ab2155c2ad94031f9a16dc23584e70d62147c7ec843327163b147c080c90c5e092ca7946b18aaa15642ab8e211c5a141c04a8bc48d4b149c292939089cf15542ac854b0aae156c27345f3809e3fbc7f086ab013a10b472087370e521b342aa85590a96155c2ad8e73005e11dc2f98f3d28063f3423f84e79bd6380c6fe8df5092612442b0855f0a4e149427484e7272117ce7f084771fde1aac2d185590aae091c2dc804b0bbe220444287c50ebe2224b2684d308664e2c7628f810c5e0b6c32e45dd8e6e130439486cd0a42013c2d2803b087a208c3e185dd0be61aac78e88a9062a13947c645f39dae39222f8c5590ab63d24a018ff28bbb013c2ee85b90b6e3b4a2eec04f204611c401d85a5087a206499a90091cfe206c3b288230efe209421487370e521b342ac85571c921ac435286b51f62134c762858f0bba10cc9c5843f1f2e092c3da85f11ea617cc728827f1f723a0a2f9c27f08fd17c621f85550aae450c40285050a1a12045e08df9032e11fa2eece4d0f8a013c2ac854b0ab63b4c7fe82470f6a17dc2f885f30e421f8422c86cb08f6011c74185dd00ea4e541344ed78b4a15dc2dc85b71da6134c01d85590aae156c219938b087a207c444865d1dae500c7c283151e213b5e79883151ded3b4e2ac855b1ea6500c7fe4e498076169421485550ab208442ab8e492012408c238843d10324cd473f84d308664e2c7cb824b0f6a03247108e2d1bfa141c5e284af28c64eea064c5550ab2156c2408e1b1c2214f42838c3d02720322762c5590aae59fa73fc5590aae15f4317961d2cfe405a724c03b0b4a10f440f8889176e134a625c10905fd2ede2d285590aae042c267862f0b2a161c32b86fd0c0d1486260804f204e168c2908bb71fca10f440d876520361aacad04bb780763f92290c5590ab616e42db8f4b28063fd2260c04f041608442608ef11dd2079c04e8bb718963b8c2d2803b087a20644118787016e07642908edc98970c0c76885a700722f1c3e08821087a3b8a5e3c5a70072097a5dbc4c1176e3b741578ed0976f16cc3898ed10556248c76b47d58a3e546a290c71310824cd420485211dd6147cb0e951b0bee3b641da8ed68a431c4c2d987310ab208442ab84332716248c1e544c1809e13442908bc7013609243ea901b2022400c7f2842f0bee169401d843d1032208c3e68841176e2f4c7c781030c72130400687b509c2011c2da86cb1fe92ede1d193c105563c823eac04f09a214845e387d51fa6169401d843d10461f0c12d8f148fab17dc5db8fd90a3e587441a88310faa2114a8d8f8117a60e8c9e082ab1e192ede2fb85a5007610f440c93352c3a3c641558bb697a7)) (q (ReplayFast.packedGroup 6 0x5a4e3a7822b2d255ac611590af8842229c35e4767a15e4c4484d41b383661d9ab57c1c503761022b56c3b705fd5aae5e7850f174d5aa628885131c0d5a9e26284d2ad4b1d0c32a86baad47144c66b568d8e9a08b4289856a99235a34648837519595a865a0850516795a7e289850d19915a765a28cd90a0e33323e7c7cf04d15a6e3e4882922855a66b4c969b20a21194829569b88da11cc8db54778a1a51dab3cc2332cf158060089600ad3341548dc846923815a5e2349638ad2b32ec1c38ca2ad2755ecad78420ad230df459946238e96188ab47c3bb054d5a1e1159686ad1b0de41c18c86ad17143c59c5689888213cab43c5132cf15a1608482fcad071f343f1567d820a0522434d3fb26ea21a2b3cc75529aa21a29ead3d500e94f5e37393d6acef152c63c566b809658e2b32c10f099d595609f834cac6b143c221c4430ad558a6136836eac4f09b4ab556178d121af2b06d38908714fbe9f7856a8c471a2431186bd11422232b02c8211cfd3286b0283e7079e3282b02cc9507b632bab00c019012d402601a84750096594c8048074abe70544a5555e780b61172aeec22726951dbe5578ac307c22b3a273c0330edd092e12584e69de7169477955d18a1a585aa9bc5512a6d4ebe11693ae82ab168c0aa4f4781423d1a05bc09b016d4d862d29360aae31424b35534b8a7655c27fdc03d269535362d28ffa80c301846a6555b8452556aa1ec3df28794e2e2de938a8acf089c2b3454b8a0a152a775c03d1dd52c1e2dc8b06ab4300ec21e559d882a5802a0fc231283d4ce60b29338ab170fa4a3055758066595aab5c15d2cc90b8602082e087630f841d85475844a51d26adc2391ab53d3e11e93808fc709243f148698eaa21a25dbcbb71e9d545e20194f3881606e41e54e7f8b4a39fa742c5ad1d093d362d48f4ca9d70104afb54e58d3a545aa71c5bd0b7e1cfa814c3072051532e344835aa91b1314a08c1bb0a6d501e97492e70a3e4b929f6c23528214f062c885890bd94eee031845aa76f083410281e6a71717e42d7859ea69b171422e534780be087299cc27306dd4b462dc8268a4ab4b4418a9254800701647d58f731f220aa41d2835100051dbe3b780709e8f3d1c752502b8c8a0bfa490c22b0309159e29e8566923f247c490859ea04b0894117822b1525245e2828916a03f147c3ea854710c6210a80dc2d90659405e30780c1102620443c7883d111e52340734ffd8c2e167a7f8c2270eaa538a45ec75511793e663a286289efb030430784969d0b01047424f338eae1b32769c6ef05d60fec1e3820d06d139be33c86d29c8f183ca874e45844e07726c2c2312b15300e11381de97430df41bd8bca922f1d3464547af8c660b922f8c5550aae37e461785411bfd152e3a6822d18065602298c32b062e3bfa039c5d100e605f2296c4e10c72040c29844e989c25712197c0fb01f23e2213fc5590aae02b631f84ce80e72edc13d827f065e3e4c2d2803f0876208c3e1879b023210fc2e8847f00e602b426a85590aae10cc9c584e91f1a3c74189825c89d3155c31f8559099e03cc219938b0aaa05e40bb8e6b1cce396c189812503ae3b4c737833d1a6d02b6039901b02ee39ea039c1190416085c0cd832f087e174423f827f1f26169401f843b10461dfc3cd8819176e1ca42aa85590e6e155c2ad8ba117462e7c5d289171b0a17c403980f301f603e48078f892ad6190436a86792bb901ce223842b0a96047c062875f044e06ac24184e91c8e39e4807807309d602b456f44e98a9613a42708e450f5e14b22f8c1190416085c0cd8555174a155c5d18559174200fc21d88230f36193c31f84cf203603cc2f84d85823215642ab853d09aa047c31f80f3099d09fe1978f93087e085c2aa85590416155c2e88fe11efa046413f8e7308fe066c0bb8ba117462e94ab58671175614ec7f2427f9efa15642ab8f991fb218fc2678f0d01e6169c01e8d851e662edc13f8fe09f333df408c94e484ff05e413f4f7d8ba23d4e0648ea89e8319043414f3b807a4d3412e4f39a73a0492796ce8f03aa3c82783c5fd10b53bae18f825c9d231d34a294e5f9e42075c7834c4198823bfc1928f7c98830c4c1878f06976f3d2479e85d1176e03247484bb79e960cbc2358119176e15542ac820b0422155c6208def1be214f40f38c2c98833bac197846b0b4a10ec411879b02322edc2aa85590aae13847a2843327163cc426e80f918823b4c72f93ec9da7141c9da811b0cf234ea620c0f91e592ede197846b0a4215642ab85d11e7a1694769843327163cc4775843b1046207c3cd8889176e3a24af38f531e96310407c8e9103aa047c2d2850d1de531067a5843b10461e6c40c8825089600242578c411d213cb60928e5f86263bda620c5550ab2082c10881d503ce047c6218c410a2619c49db4bb789a23d4c72f8bb69dd7010477b4ed38ba23a440648e778232135272fcf530d563d226c2c31f1e7a09fe13f8f9c898300c4b13432f865e13025b5c11909b517c69f6811f2ad619c4a658baa898315642ad84c0865f174419793ba8af717440be432f8be215ec72f80330b4e15642ad847702ee4d2c9a38fad1fe21dac07d9025065e3ccc19293c08ed7169c18f8f3b00123e62197c1190af6082c10b819b1cbe05dc01987290e6e17449a59347065e1dac76986cd0656) (q (ReplayFast.packedGroup 6 0x5f26102936eaf8f0f641ed8c288f570fcc3d54c8b8caa1d0c11783832b6a229c6454b6d8e5e1c9c5b657c58456088455957c387065d72610c53b18415f0689f923f06264652bdbc2330ad5110e3a686870a0a110abb5d7b7171d5b06b60976b15ea0e1454e576b87020e0c55556c193b22b541c38a96aa835504b608af4aa8355041c1837d15a55506aa089d8abff0bacbb583c695cb2b94aff838706fe2b82572caf515560dec57257bf88aa019abdec46925d95eee24c9514a15f08941f290ae889b1cd42268ffc960b05b458257b98216134abdbc3851a495ed658e837d163115960d4856496df2e0c1be8b6eaf67278c1be890eaf634a4c950846725155ebe51b837b13f11c162a08704af5b567440957ab8b26166431057a98e9e1082bd3cc231b220f846ee56c5ad8a5ea4bd38bc8af53144c2868e24af4f14145dd57a58b8a1182bd1c7c52c995e8632082fcaf3f1d343a78dd8a15f1d3c857579d819e019ab7fcb7d06fa2e62aecd6ff2bb15ac63a796b0af37013402591faaf3336e47038387174d5e5e1198227045a2c72bcacd411a7614ec69c5793a5ba0c5492b5791af2211c423b908caf234ac42399094af1f4b04956847521215e36a729568ad775aec697578b8b8a116211fc23f26dd5e266f08c2507c2364ab8cc74f045657426ebcc290a7a375aabccba5070e380aab4d5692af14c16b9597189387270c98289d9070e242a4e1c9c3146e0e1448a5787879e0f941f38c18af0b2e5c1108c22aeff0e1c1c18b5eaefb5dfcbbe97850a0a2902bbfd77f15095e16287977caf070e0c6ba57818e9e1d4c7034cf98a1e141467c4c478a06311abbfca710a062942bbeca6b0a12291abbdc50f0a0a36cabbcc5af2e895b8e6ec8db70bb25b8aba9c5912ea55dde02f845ca5d71a1c22092eb09e55dd62ff82a4aee70b64a82577181520872714d7711c52140c70357718a1e14146f9576f812a5d829efc235026e0e649ef81e9011202040da81b7005609441a153338a0a055c999576d85d655ccbb5c20d06d9585e21984d2a7af05a4b93837090fb11d481e45818d5a4bf22b3c14b06e10b0e2a693d70acd09963448415019656743ef88a510fa0b0cb0b86bb0dc61b9413285a30b011eae36f853f03561eaa999c53d03564cca9a9c5ff0545213e4278812875f089c0d496ef26a60ebabb4c50516ed278e48a837f13c55d9e4be897b0b3d5d9641e8812aa4b11042b5952529355d8e00e845caec304fc1cc819eaebf023c0ae8393266d5d7611283e508415b5e1c196d6a797163c2ca86208f5707743d593caac27053c3449612aeb70e044ec5759aeb22f5c1e98c70aeb30f941e78bdaad8f070415247a3ad8e1e8aba8d75106e15d5e26384fca68308349a05755873619e4ac957538b2e1882ba8c20d07955d3e2658532ae9b17e4303574b83720fe417583c6ae930934128836aae8f1cbc393871490070ec41f081a910055d162de85ec889b1134b8a4ffd8c363ff2ba1c2f3078d5d065f483ed19bd504ea098182ae7f5cac2cf4f6987023da2b9ec3f317b95cee1cd86672b254d0e9a189209ed308ac7b45731871a5cc2b9cc26f00cd5cc61369730ae6f1cbc39a84c70cda1932b9ac26d072a5b427b4c11b07ca3da2b99c39f0e4e1cd44ca573185de0daab97c4c709fa13e40b3845cae5b328c1bd8c88ae5710cc21884f89ea358cc7a85729879e325ab93c2510866192c2cf49958bd61b52483c905120e167a4c9c993132a167a4c6c98b131a167ab92c2ef06d95c8e1be9616ae430ca48e7571f862e4632b8ed71d19b2140c666571d8a1e14246645683ad062062b8dd1c508d246f2b8cd32b09fd5c5e26393a8ae2b131c27c4c03844e2aca2b2cc030ac95c4e05382a4a82b08b40a79414a973032c0ab94b8a9cf1b7c0d587030f560772382d4e70e095a1e1c39686a973110434594b8ae235c441c3838316615c4659b838518e55c3e1f68be6ac27584c35d570d876a0a8ab85c74d0ad55056a0a8564ae1305a41b84707a9ce1c1ab83c15709e1508e2a0952b07e6508a311c50f0c454fe666c837f19194e0e9fc856898074e0c60146238bb2188ab82d69b2cc141f682c831520f95c0e1018536a97352e424b570187d24ab2b54d6a91c02145471956ff870e0dec6c548698a820fb443456fd871a0d32b7dc22d2db952ae0a794aaadf30bacab956f7841a0dc2b7ac14f29955bce1f19678ade31a1c27956ef8ea215aa2b1c7510ac516062c0865eadd71764b7552eb83f6125a3b3d2eb0ecd5bb623a846f236d5bae28796dcadd316dcb0456e7808210f2b72c5d91a115b8e6ed86231acd5b8628885131b755b7e2ec8cf6adbb1d449b9856aadb7113431054f7a9ee0612a4fc749293d5b662858cccadaf0f9443456d598c60e1c59756d3806655d4237804d0eed5b460b4836e8dff1bfc3dc56cf8036025ab66c5112b0959862dd9660ad3f5a7cb4e56ad82225ab2b65c22507da22c242cc85910194d7e01c935f2c3d5abe08d818083e75abc29c418b876a0d220c3c18b03e6061ab64c32b1d095b1e3fa94caad035a049e456c59c662f3c2838e28ad870ed420356c195c20de456a56bf9b7235cc1bd8ba6ad7b1f1496856bb97320e146ef549f8456527ab5cc299080558d63a69634ad6f07141e556b5a71201eab59c51315514d1634493452ab5) (ReplayFast.packedGroup 6 0x8dc0f358598cc63ccac2bc4f700c6117a03dc69109fd01e603d800100f161561fc955cb0a705040f6585188b25e2cc27c5c90e7d61060659840b09b538c2f658439a3a610ac25d3a703cd5ef696e97bd216160ee284983ab09309341685847845e604ab9cc0812e715336a668370b06708e409c9832815b137405684d480bf017c22d531787264c5ac19c1e7276e60cc9d35845845e4c82c21cdbd079e36723ecc61105821f646af58418c2218a43ec82c09abf1d2c6af583b8c1e1d2c2ec862b111a224c425983ab07f5164072583d82ba066208ec03d0239553e12685930b16553ac1dc83d25d560e62ec86bcaec7164cbb1583785a20b52c1ad83518ea328c1f38cbcb06b60d469283eb1a8160d61f183f11b7960ce141819cb063183cc09582f8d0e1424b445479a8f203a2c16c13903d125f6307812092f725ec4be802ab0571b840f858298c820c02aa3c5830b1a181a7fbcc711fee320a75cc3e70e923ae4ab054878bf6181a400c6711e651f6e3a782332832143ca6a41f187a20a3c3a9861103e20afc0fa81f92a8d07c63ed93851002202c1d981f128bd049e039804e82431d4ca43841e800b049c0028120b04f091402595fdabfa095a976d2ff08de4bb2bebc3d518b15e9ebeb97a6b04b1d443a38de0b04738ac71a853f18a134fe0188d3e80c3043403057c584525f12babc6952ead5e7e3a5979eae631a5cb9857358d265cd2b7ac37f2de95c5634a9714a9371854a4d4f4d806a3d32b8bc6952e2d5b4634e96d0b0431bd4a39554387fa550a352c54f0d494efebed93beb03f04fc26e56a186861c4c1a4569f9c0237ec29e8c32ad3b5a74b4f96a0a82708b4a0953d7a7ae4d42b15d2ad22be46ba9a6c05b269950fe8d99105055648828bad43f0839218e1068536903b150c431881c9eeb3dd440c515f8b5a58aa85fd0bf055a457a86dd17505520abc86d55ed808257b2bf8d7f1286d35fe0a781511afd3ff67fe8ddaa8731d44a1c8628b01f603ca1b581d85d64fcac0dc147008960663559608b02f328c45e8cb6b02b169c237804d0eed5f6609f819eaf23171424c86209827304cbec578faf225e3abf8d4452fe1604ec07945ea07740ec2339040aae308acab85811858636dac07d4452fbd583e052960eb01b5ecc6555175a2ea0ab486350d3855e0aa4869580ba20246bc155921ca0630aa48185809855a4122c03c5a923a952963f494a51e85601619d84dcb00718cc32f580190324cd424557ff8c62197abfec04b09cd388e3a88e2296eb0df45ba577580961dda167c2cf2ee91dde019877704b95fee99381a0ad6b10e401a96b4abb7026c15595daafef16b49af57d9afee308a607cc0f1836328c1ee8d8caf0b5f64bc257f99ea22cda2b2c2270ac955463ff9550a89b1d4ca269460afef36441ee8ca8afc7381c1be8d72981f303c1f483d3192d303e5ef83d1181d5e761bf8d62ad233d44b488b4498175e7460557b58ea208b4a20579784560e1ca1b5785af2e5e12bd9d7e317d20f4460a579d870e5ed2b4ac28f29b5357e2ec862a924f08cc115892697432e846af838716f536beb4a8b3893c7278c6d75753835614f472256ab92b614f453c54378ea610927fecdcd0a1a2e5a6c3c5ad2b55278ebd9838713c5158e2b18b71a86e189a516cd8706f62f22311d4d5283109962fc873d0e5e1cec39382d32d5603bc25284b1095e4f2cba997ab0c424e2c2e385c50c4628b41328399051528b61ff95a303da4c640db81b502825e7401546238e4e1cd41cd97ec84cb4e2c302828b0c123ff45168373071a2dc431197970e9a510413257f388d24452b71c24d05153ff65cd8ddf1bb608b4b7082c284cb576433f82652e8d28c60a2834c945b5fd458e8b97044e5fca161c751288109963a6822d0a9a0fec37e83030e5e182467a8d69145e28c45168cab184a364c20a8689029e06a414782c304ca37547fe8dc496e31824b71462397322e3c5b88623172d5fd628985151b6d5fce5cc96eb171d5aaeb5597ef87fe5f2abf0c38706fa2432b55c2d30bf21cf4397873b0e4e03bcb5584a527965d4cbd5862127165fbab92c2332d631d542b5937528ad5aae25882d30c120dcc1cd838d07325f6425284af2d621d54a0c8813102221cc447856b0c525aa4b5556b18c125c943a78425101e204c408879f107a223c3148e011b0e314466b8bc91a0e3864344814f07d25aa4a4d96b108de0622609d7e118260f445f357f18ea61892bf7c5c705155fb633986ceafd716e4b0457e98ce61b42ba7cb450a2232ea7fed74f1ff95f9e3a986252fcb5114a2f57e387d20f4c64e57e187d20f4c64d572599b2314c1f48d091c6652246294e1f871a5d240b496d12e4a387a9afc2ab26bd5b1e9f996c727b15f7e3a9862889db1a1c27657dd9862144c58f568baada144cb4557db886211fabecd7970456089459357d7afae0f541f68c12afaf36a41e98c54afab1b7c0d5853f0a5d302e605837b16555ebe11582251655357e5d08d8897172e2c1bd8d5e9b5f5ebc4984c179b5e0f541f68c169b5f316c1e98daeaf771cd4bdd57d38b663d02b6dc5c52db55cfeb8b973ea7df1d3428293ef122d5f46234910aaf9f083410980ab264d5a9628a876690ff229cb5243b185b221fc40083b0a75f06ac9d757cd80a609aabe5c14503d94d8e3a1851326c5))))) (q (q (q (ReplayFast.packedGroup 6 0xe412f87bd01610bb62c685850bd90b96127984885bb0e0c1f3865506590b6e349836c85230bb41b442698d2651f20e7c74f02a24d0cc344173812a067a08ec76304d10146784841905b621440288ea52c7600e40e78edf023a3dfc797832b12ea31ba08ec05908320c4c08e817318dd073e7848ea5007258ec428805105b601641238417083254647bf811d02e625c463782dd060e3e6c14282831fce39c402587632c9905ce12382df05b2098c4b595fc823b106420d8c5d05b2317a028cea506063c2401c825705223dfc3dc87c500a2002407c8edf1fea10b41488f7f05b601641d28fb3067609ac2dc8fe7050e39c47cd8215041210647ee81a102fe2cca028c7b903463c2401c963b083210b464389710836317c1488f7f06060b6c02c82471c86103417298270ebe1ebc2b985770dc618d473880c700a23fac14182871f363f9c79b8f5d074a04747d983411dbd04763dd87650f7e1ff41d482b9023a40a42ed81730ea64e4208ec74f2c661c8408e81cf0f5910b61488f7f06060b6c784805905be0d447cd86591f660cec76f8e5d007a58ec457842d1f9d22be7848059304e0a0c738465985b60e947fa429186060b6c7848059048e105c20c841b2bbe02847ea8039085e22bc76f8331066a58bc19c8f9b1f6618bc2ca8feb054616ac12b8f5d0f721efc4448b4b0cb20a44631465987aa0df432c4b4b8606106464383d307aa2f6432c81372c662cca457c419082e577c7ea842f1e12028401c963b0606016407d98271ce20a1c141884d1f362d2c7a8811d115e074cb108fea9697106420b95df1faa10bc7848059014200e4181963b01f6609c738897505060a1c64382db0e561ce436783370ce63ecc1ea8c9292eb106420b95df1faa10bc7848059014200e4b1d80fb304e39c4123841b04ae1ee43e0875f0f32098c63182831f360deca5142db9e12016412384170832106c80182db1dbe397401e963b10a231844ba826316960c0c12b87b90ebe03e407d8f7f2bbe3f525a5c2db10a23b7c784841718e20c4c5a542dba0063c2402c8247082e106420d885118c225d41318ea52c7600e464f951918e23dfc16d83070ebe3e6c3dc8285109a4c3a64fd003082e214464a8215041240441bd837d166a56dc64f5011a006016420d841710a231841318ea52c76091c784803912ea0c0c12b87b90ebe054c64a81191f360a141cc839b067e3f9c59a8c9f1fd608ac3a786ab30d5400e20b8419190a21467848f3710a13fd679b8f5c9fcb0dec5a14fc5882e106419882f89f5308ac1178aa69f1f1854a5c4f718ce662627a5c5b906a2177c44087c5034609ac00482e49e43092404d875e887310e47904ebf9d8a134a21ccfe51d7e00e421c85ad261e39ee3e088212b4110e612290111fca10a402085ad204e3ea473d90031d7e3dc4064809d1f1e10e4a21804b024e09f47a54fa98ab63ea47fa855911353ea68088fc5024e014c0278521204e3f942d68f4322be206440d87c50eca09ac2ef837905063ea27e2cebf1ee340442d882ab055e3dc47838fc4a04f3f9423190271cf63fe47fa8467050e013a813c4630ab2156c23a8469009e629c7fa5011a0223dc41558ebea023409c2d59011007a0cac75f8fe5294e5682808d0273162013c2fe85ab315e1bf475f8fe520220c841428fa8a023404435195a0913b16ac44e97feb16317440648ebeb15f16bc3034f8f81f603e47c750118c6618c47c7cf8f1f5a4042383c7470e0d56ae31884c28f9f16b423995aa8adf026c14ad8af0ae215bc3e78294b15f4c3c37f87b90aea1f3414a46ff8dfe4c3aa89c541044e544a312c71b0c4962b675d9375286d62ae34884f88ceb19d4332859ea087106c30e873ea06740cc8218315205d62a619b935cb14f170422c589d83866272380c8b50e0162963788538b147071437c83c6916b22d440a9320b1431a449b348a7914e1ae2c4fca2d1bb162760df802ab1370e740cf58998eae0e74368534586fe4d12280c5c10a011bc637886f50b3d625eaa3957eb12b16a4ad058938b7e1a542cf58918aa6153c05285f70919623e3ad986490a710ec4298516b11b154c2a7809d090d622e0ea854490c3121c99a8860b1132094ae6588786fe177a99bc63905c901f603e93369c9b00bc03a47a38b72012c40c8e4d0f8a54ba279d6ef290a13ca07bc75b27c103d607b80f501f21e8ac42c4190d261cfa9a2c5152689620e032988480bb017413b5225a44a48ac2379064ae37442c889846722395bb6c4196ed2e3562162e6845cb1074164828846720a5620634c84feb0ff10cc26493feb0fb191417d55c38b56570ac3dd07920ee119483a46478c8e190c39f58798d2a1cfc32385008c7b18f431d873e83bf088c1fa80af03bd61de37783cab0eb08bcc39c3eb264161c6098814327fd50c611783d126413e9e06594309f4b3e9c7d2821c8c471d54311586f902621ccac246238466188a9bcc68f0d1a167a3c8c75310ea1e449bc586d884a07ec407879f2a59556e117837b29a6556ac35d4d3030951661179458b0d31a1c28686bcb0cf0e5ca3e58658d221b32a2cd45901cd618e3499626ade3054428696f0aa5b08a4a9658618bc2618275dc7512b09245e3a683831d76245ac30c5e726f5617e1c39418b0bb185420a854f101e204c405884b2b3a21e429484f0b0b7) (ReplayFast.packedGroup 6 0x41548bd851f006a10dc05285f7300120a62318431056a20a48e091b922d24154b3080351cea10da414c8e5056a12b4218847f0ba2118c4a592cb25164b4c8fa909b00a6598401987c910521df4402807709220e1c54596fb1509252e7a1915f0082206441187c50efe2694b3091e71296417a4d2d0a32526252ebcd838100ed24562d2931c91e7150429d88f28a5f633c515852f1296089c50e891511ca269451989798c220b0a297c52f12f212945104979b19628ec472897931a627fa4bcc8e5134a032c30a98cf145628cc3a88979051e33a415f58d3804a165cc68c2a51a41287629784af1439633e258852f91ca0b52072c23101c9138e271852eb19b193c26958cb8dfa62f62c485970c0d40763089438946f1d6c9f098c092c328dcc5e896091cb0b4c4725011a03a4042c64c60f046250e252ac5130a0e298cc588a54b18f10cc5019497148563164f9942d14d523ce468982711e5630ec618a850ea22a2ac61c74b0e9a2a0a9b6c59b0b1210cc26a936d09a562f6c5e8a86b18300a400b843309aa134c33c8148b17f1c8c29958bd8a7a29fa818d037206240bac5dd1d3231e0c2c8d058b98c1e0b0ac5bca7714220f84a734a37946e14fc2a08a76946f256429d8954944b051426d49158866143c2888503146e2454a3c8a24a9ff166c2c4958f26db05143414a2789a6135433f814891cb28ccc248a2111ca289c9b684b500d253fcc5ac5eb2fb553fe51587510462183c0608431146e53fcc598a250a0a15ac438878d111e53e431558b3886210ccc4cc15f09f553fe51b8a2b0ea208c430789152877144ca20536d895a61245108a330c1e030450e806f122a60cc4a5856d147653fc4bc4a27946623945138751316628aa513d849144228cc30788e501824db45138a3aa6db239451998b53092288430780c1287628acc4c936d01cd50ee060823101ce1e344388ebb2876287404a9617122a19c4b468a36b16b6124510860f018210c4c598a2b0462039c3c6878f10e2224c75d862b2876174423f8a1cb1676124510860f0182626407384ad0f121e3c50e88371126511c6af8a25146e62c6348972a944f289c515989901ce1e3c4498f98b133088c114894b30662452c35c6712c2d619e219965ab093187cc244a27818208c4073878d10e23614a958a27304e252ac24c43101ba127ac1cc20705a14dd63aa958726ea50c2c13c1bb2a15601e397849eaff355cc37783390e294c6e06e931aafaf08d409b81e885b70bac16d57c7864e46320dac1b5025e07a2bc4c3972975062e0c5834caf0f5e1c1939010af0f5e1c897831122495e1e187832923255dc6598851118e95d0eba185150a1e2d9aba1cd3b0a262d7ab85c22d04662e62b84c36f2d67172434e95eaad47089c29e9382a84b15041139424ad23123c24456638bf217ec39f556f8a26053c1bf956eaca3212cb78563b889e4f5e34e93d6ac674d44b938fdca27745748968315227558be190831925852af61f48abc8c9b1c8c32655d78e1a13726d6c6932b293056bc495d7182a0fb46d655d787a65f5a7aac5851ea92df65be95d706f60ddc6975621863e457aafec7350e4e1b52337c6630cde167aaf8d1cd0d5a473aaf0d6a31685575e5b48375173156de0b184fc96fb345c5be83811ad155f621a85b92cc5554635591f8816b027405a55498862113cb8b859ea9df5acc58754dfa3461aac8d25015874a405414b4f39807e3ce421d54b981f23ce2a58d10b22be432aa53d34f26b951e60af945d8d2213f275ac1ab1d6915a6113853d0ad1510e33a9864a86708c4b854f4b8c660c2c7a553d38d3a5c22792c4751e4a39fa9cbc5b92ca14d0e0bf8fb8a66f012caf845cd8b9a09e49ae8276a667006400895e2a04f03cc26f84cea043163c2c385eca03b0c54193832b227140468088313064a494a808d153061a44f2806c2251f833f04a1b50038d26619a7e0c811111e1d4ca574f8b845e0fa405794789edb1a1c28498389e370f4ca304eed86f6603a75ac2270a7a4e3c9e9852e9cf70deca584e3dabae5e1cbe38c0c8d97014475a86cb1cf61c4c71e83032ba938f679b8f6d1c7a3c6a365cfc11d6a3c6c3658f8b061a0abc7424e7b9e363ad42d690210d963e2c18a80411e6e3db41558e7b04bd38f61558e848d97105c20c86cb204238f4181832b2a323bb271ed5e10d96105c20c8e3d2a32136271ed5e1201a1b2c8108631014201042d6872b0e7238f4b178331066a163c3688fc1055e57b4ae184632afe407271ed5e109b61b2e05085ad082e10643278bd30c823bb417d8e3d066e1b2c7e04ff585b248fa7f5c55929bd3f9e32283009fbb05a434e826d06e13f560df84cd0a693f3e1db830083eb57645e740e98b5a5682071c0e303ea03a27d9c74b101e55f440847ad8826053c3d64f9b841208540cd4f7f841a0f1a7aec749035614fc6ac4f47818256b2797c22f018250cc7be4f0987a651840d495489dbf1d349994ea58de65d0a738c04b1c87169423a9638993f0fc4a2e4b7196e2506a150c2a1014e5dc2649c6730da5318634986d498bf14442b54b4b8c221d449b98eba96671d449cb8eba92eb08aca69497182064cda457c5a704b121462f185e90b3d1ef67a38e8a8f5f53bc05947638b26162c2f64659aaa2202a31ad6912ff1176e2d685a7251d10b62d298068753)) (q (ReplayFast.packedGroup 6 0x92c9728467050e4bca125c35f01fe20cc12582698b5a2efa125c463003e005c02480970866135409f81970b3600a42c884312382119c8e6828122d2014c865803b013a092c8c682fd04d255fa48ac3030672495ca8d88470f86095c01c910a90670d7c21892d925d2119c97d8805850e0122383c327064a4572249c56d01ee1a0a223c59b0b12563c341435f89260f34223835f0b3600a42c485970b221c1cc5e966d07fa52d417f896d131a2624297875f060e59e2383c49306be10cc383871309a51c1e2cd85890866134c3278683146e265c2cd85890b2e16444c683cd1276089c2a087068f47490c18a92a28927111c2498d872559124e1af896d092624ec1f2852e8ebf10cc93592690a3e4992249c4470ebe124c6c392d28ebf10cc6c392d68927111cc1384930a3e2622249cd8725b1111e01285970866471c8e4844722f60a9ca4b88051311111e21891c1086647248e391b906be166c0148427049202942fb84930fa64e941d182ff231a1e8c081843710324cd4420875f0912111cae247a3a37200ec8654493a38e17dc0528433239220cc402848a86bf0d7c1818431092652948e04493804a00a400f801712f60d7c181804900d2166c2c485970b2252948e380ef095a128446a8991131a26041188ebb092650821afd1b900920d7c2d3828725b50d7e181804906be15be13d91f486bf10c496585bb004a00a400f801712f601242cd85890b2e164412c8287050602543dc87bb25b64a2c48387c50eca621c4d240ff81de012207ec0390add03d621991c70a3e4722024c59b005210c40248767050a09f4b4c80f5069e03f48519293259647ec01985ad06a24974afb82fc81fb03d41a7843100921d9c07e827d050a4f041af908720be0d4407f987a86bf0d3c234928b23ea0d4492b80ff8052166c18082fd0b2e62bc3ab94010ce60fec38a40f581ea10c4024876701fa09f49e080250b2e10cc07f846925a64b5c7f091f5134a4b643e4851f106657a491482a5054e0b24c5794970dde1d5cc4289ee81ff10c402480f50ece5a6413e909b20be2a2c2d689a501fe1f2207ac43100921d9cb4c827d21464b2c2d6843123f610cc97392cb25ca4ba488995a110321f1499a952f0aea5872024c049060603d48af835f238d13ae175836b06d21cb47bf435f81fa00942cb84332392472c4a5851f054e0e8cc6341378f4639fa07ad09b08624b2c026843325ae3f6c7ef8049060603f409b928b071a0e6c1cc828504f246e44f28a510a5e246496d91f50066053c344874f0456605445484250f72203c41287c510821e7c45088832b9a594c49086bb0182617407a95aa826f14bc8dc837301fa00a400f8025002e25ec09b837b070e27941af8a50826f0dcc84d84312596013407e89192b3e067c96e813706825c044a6435f8b12165c34988290c0d012607e8029003e009400b8431138e0124965909b237200cc1af897b04aa13ac945852f07020e0c98e891525b513ae21892cb08664b5ca168a4109d60e541c98a510a5e24643a783e3045639dc7b54915850a09f451d928a86bf10cc96b92d3138e166c01489e505fa495c16c98c70a3e4b62024c0fd138e166c01484330092471c8e4835f13ca0bf48c682d9318e201628f91ca86bf03f4218804923820d7c54589c7100a14bc1c08a3b070609f448a91cc900b10ccc66919f086639dc519404981fa2a2c1af8805138e361c5278049309223941368a3f07c628ec4be404981fa293c545835f100a271c6c385ad134e1844b0a88e92ebe14bc48c83e304560e0420e880b270a58e40258049058120162d689c70b3600a421889e505fa201492e804d15be04645bc80751f7208a41bb814f030a490c3ce82850fe210ec9369505311220625bcc77f10463d0a56fc43309a920164f289c708660c4c16c98c7100a455c8ac851f22b520164f289c705b2631c18a8433100a4bd497c851f25f920164f289c705b2280cc638313061a0c54183859b0b5a162421884330876501c411877f100a294c34186df3162290456f813929fe2464523853b16f12b7e0148017129a0524a8988c781ee291a402c59b00520bf400b9543029205b47dc435f81fa271c2cd8029086642ac854835f13ca0bf483c82d915bd0d7e82a900b210e16b454580fd138e0d7c83c8315062628ca1afc0fd086210cca168a41215242ac85188c70b3600a4213835f05fe417c1d18053318e12ec21d8819104a1d7c2418804a01742a421990ab01fa271c2cd8029060e41e417f83a315bf631c28f90ac951700d4020905494770e041ba8383123227948018a5094670dcc2188433285a0e541c98a4114a214bcb8c8918945716a4b1c4a21b09226da50ed60d00ed27fe39687230da120a63ab97e881fb10c423f85d101fa166c2c485970b22264425684af0942263446a89810ea23aec307937281fb10c423f8463004a165c2f5828504fa20a4152894b01fa48a4155910a81fb118c4a584331e86206499a80fd215641ac85490ad0a4f147caf440fd9e86208c3bf8819266a1f14020915f048a109c21884332f3601d403b822913fe0aac88b9891014a583caf485270ebe030480c92f7035a03f456f452784524cd4213843331220294b0795e90ebe030428f8527029a402c56f49ffa42248c48ef8377134b16ecbe6494b886647248dc91c72396) (q (ReplayFast.packedGroup 6 0xba4543867f0292274caa18a1105b2532c3f987ed20360f5c4c642e988660b9cc59843109f60814b95872526de24a4c588a8509a650b426a87cb0232193c3968533041a166c2c486fd0e864db44b0868312b20d0411083c7316d0b9e17382e9092603dc54182e705d2124c07b986b150e24ec4e98d5512e2256440185510b3600a42198b790e8a0fcca4b853314220bfc36c93fd13e61a2c1d843f385ce0ba424980f730d62a1c3a28b7912e2256449d89d307e610cc269864f1aaa200c2a8896114ee06ac36f93ab116622b440484e310f1124e1748493086604fc26a449385ce0ba4381849313a51c0e40187030d0e0b9c4b882e90866134c249864f12b25df404a97db0ba2630c297822507ca0e0c45397a88e070b9c174849315090b9e401897105d2166c2c485970b2210cc282870312be134c26a8119027e2764341986714fa0b9c1f7899285cf06ac173852e8e07200c281897105d21c0c711894c8e071c0c6ac852f07ca61ac174893b13b91c0e381843309a6193c26a81190f4a14f40d58e450f4e21b4c358227271e2a3a3d2c53d044e1d1ca734703ac2e1c0c3aa852e8e071e9433887028f4b24ec17447038c9e200c28182e9086613543d287030a82388c52947a594fe508c4e747038232193c21994972a1614cc5e981a50db24ff472287a50f521ffc459870313ba2864a8e89fa900725c4174843312a6134c26a864f023204fc4e6849314d6089c75c867114e615043a383f329ce29a4a4b8a0b17a6200c9fe82d913d93ae64b8895305d2124c53582270866135409f89cd0232134c2cd858914e21a0c3a6986714d206ac29e938307de2612249c43309aa04fc269859b0b12124a4b8c2e90adf10cc09c84d485d30ba42b78a6b12e22946b36958f26d925c6174856f0a5e165c2c885890b36247c01480170866254c26984d531820524538867f067e0d0419c838714e60fb493b927b247e4a048ca885b24f915be2b798c11dba25c4286850b095a29424b8c9310a1212b448c456f8ade3b74b36936c8adf14bc21984d309aa563c4b88671023224a44e98a8702a2142c11595610702291c407879f030201a4bed84af0942174447b8a832cde2952174c4330aba134c32782e90a0e3ae4c6086710cf2609c499890b0ade14ec3a3852f04660f9ca8687d485d310cc269864f0b3616242cb8591123e144c53898c10ce219e4c138a73139a29a429d82e90a5d3b76494850d15093ae628285071261295652e8a55123939de3aa8749150d1f461f68f5c8c7318e43e841e5846a0794106819c9c470254c5a40d381a6127a6d6c5eb0da524ee219893a9ab30fb42974d55881e105447289b0977f1104a4d4b798c1e1844545ca5d309226c251dc60f1c4528dec588a370a2214545424a37b16662c4494850f1261262615283c292e3051433c93ea927719e44a5484790e615a2421cd55308920be40c80e8900b184453047eba34a485c15590fc83bb08940d581dc8fab1b7c3a487028adf24942838a7685d3166c2c485970b22247c5348a730dbe3ae2173c7552d4509560578d5884a703fc12982af05524382129c0ff21960ab48bd410381ea012401480170866040c129825505ce135212ac6a104aa4db2173c33f1db9095602484332cda13541b9864f086210cc08c833f032e274c485874d045a584cae889bd285a2732129c10301ea1a8407f80490b3600a42c4801708660c0c34186fd09aa065c0a481c905ce094c1868255274228da173c433238e15bc8e4410381ea1a842cd82e902060c0c1828307274246ba081c2e902064b4c96c843325ae10c496580f5003e16443ea884709aa1dcc3f5893b12e247d41a7837d11ca09da081c0250b2e10cc40291c72392472c08186390a3e130c42388430fd620bc17395e907460a9c8bd480581ea1a8407f898914762a2c40282af0866446442d91169517166c9d04a3b81ea1a842cd8a3b27424afa51dc0ff055e446a4c4c5ad29d5216e02085ad10b5201602085ad08662622174d19f251616b40208a8a81eb28ec07a928b233e0ba421888052f62457a56fd58f13a50ba617480ff04aa094c07a8a3b151710cc945929d252e216c94f4a3b8506012251bc433255a262695e92b9257e216e98187d485d303fc21991c723920ba48d783ef07e215be80f91ca85d310cc2c4859710b6134a07ac0250b2e10cc2b78307238e47240818639239603d43ea884710861fac41795e922f6551415388e507460dd4174456f8ade01244c48a3b04f628da51dc9890ade0124218828714761ee444096492382572c8e64a3b886210cc3e281a3134a25c4973498980920d4413d8989050e47fa51bc43322d247f42d689712c36591a3f2c341081515be02487e506a215ba3f2c43325ae10c4965804912e21f943e389a50add28ce349836a932f1f144d24989886245a48fa8d4d23f51f4608183a505ce1f449d2497da66a2064ad046a38d4610d24a5c13f09b124560dc83c290674ad423392c086bf0c643f4424b950a36b44f940ff86be118c024859b003e005c2188433106603fc04b824b25964b4c96b91b90a3e134c26a8915031a065c27d928b12960c6418392ad24ae5ab4a858988929710c421989cf139a542c2998441041e1cbc24f89ca9277014c2dd826b069e0d443e59256849710cc12582692391092e1af80490862) (ReplayFast.packedGroup 6 0x14ec9fd93e710d60f349c283c3051a0af23cec2e7133a26f405f80cb11ba27a406984ab13ea18241328e77288227ca381c69306dd1b761fd80250b2e3b4cc0e826d05491b6e01a8a1c8d7b1b7436d87b68d6f06e42cd802907fa550cbeb82fc8adf1cb438a4347868e20144d544e393ae183c4e544bb8e9617649a24493845650da1d8d0d3217d0d1e307861513690ba6c2498d2820714bc081859b0b12165c2c8834705d2264a1a3c103317a0d1c2718a84868f0ec408184bb09260d1a25dc103076223fc060856f150a0d1e2078103068e24c4c5e986714fa0b9c21884330eaa59e44f189c3285a242453893af12bd0ec608184b107622a12222c44509764e6a1d8c1030b3616242cb85911326040c1a38931045a0b9c29787552f6e0ba49f243478a5e040c2cd85890b2e16444c982e7020662f42b68a850eaa5edc43b881504664c84174c103317a0f8c1f489d91212257a081c2e702061c0c08198b30ade0ec417498bd14821adc477852f0fb60e0c4e68909068e261235bc6b705d215bc1d88103316662f4c338a6905ce08ec1c9808f307a04e409f89530f4a273235bc2e90ade0ec408198b313da29043f6852e830f0b9c00f80172bc60122081c2e7009201a42188433030e50b42b783b10e9a62f4c3384d509a61f2c33f81030ebe270c49294ab13dd061e17380490b2e164417485890b36247c2b783b1317a0b9c21980692d1a21bc3cf84d509a6046433f8187070a27322b7d8bd09c715b40148017086659b451343b185d262f417384310866138c535942d316627cc494837f0762630c5418b790ade256435b87a1114a1af42ec8a470126012235bd8b3125208842188433285a27cc0a798bd05ce061408c811b13a619fc26d456f93e6619c53b854f1aaa138c2cd80291212274c17e954314221b9c16c87210ff25bd21d8d8b3125210c4219942d13e60dfc0a7986714ee0b9c47b822907621e740c4842180d201221d8c8f70762153c6aa87f10ee2243ca6581b105ae550c50842e9b17a0ba42b6856f05ce10843818a46884362f4174856d084215be45984630e9a15bcc5e82e90ada619c173893b122e08c4ac288710f1a242c35b84b53092200c05794cf133626b429e894290070b9c4ae8b3312791adec5e82e912160b9c3a688b3122e561443788a11006193c35b85d90a5e252c4eb494384620b9c05796d707de533c4728e9113590d1e173874d2b0a21dc40a867f027e14bc9ba941906fa515c1b983cd07d20d1c4a382eb1285245e2b798bd05d2242c48b88d8927762f4174890b12da245e4a5852e916715bcc5e8029003e009400b88b311d225ec1738917134e2ccc527491785ce50cc43b88150e9a2394a1894572832280c1f4837d0dde253449d974b13c922ce17382e90e070254024456f85d20244c5e856d1166291c45998bd05d215b4210c56f086614bc381842113a51c0e1c1868705ce256438190ae8adf15bc17448b385d262f4173874d1216245c29797b710de2284459894b1282200c32786b70bb2275a4a5c2e70e9a5edc43b881504660e0c21248b385ce1d34bdb8877102a619c45997c3139d22ce173874d2f6e21ac41b886f109614f4b6b88b3133661244e592eb0c1e275a459c23311665bac4eb491792160244c3382e7138e290c48b87a51299245e048890b138e10cc09c84db0c9e14bc119891681230b9c048804892770b9c014801f004a005c4e383832de625ea485c433084319fc4a540d38862034a174c2e90842242cc5e867f2c2d243e4ac8d5511ee06ac1d8877085d3243c3cf880f05d214bc3a78fca921f0b9cc5e890f0cfe054421982e90a5e2dac4904933818202fc4a898491279243e48780170052052426f98bd0052619c056490f884262f4484890b138662f4484890f2cda274a487c15105ce10cc3a6822d27de565c3278b6a921310cc33f8a2488430c0c4e18421121224a4173859b0b12165c2c8852f2de6241a484ca51060600a400b8433029213523d2c53d2dae14ba210c151070a1a1c173852f0e9e08ac21094c9070a1e7c450818506521aea210c22b0e9e0e14173843308423dac407811911421e9435d48b38c22275a456c3e707d625b243dc2770515200e09c93ea8fef1d1cc379874884708cc3a394d508451fce30a95248fdb0df43ed47a58c9e136a381c5d91505138e21884330d0e1a24c62449391fe298c05f8a2087e715442a78a688763030405f8a8a85d30e1c29742e78052005c218843305ce50b4b9584fb316262cc392872d040a4dbc2998a3709a6135408c83b102920c0c33f8341067e258417489e325024a348d085ad0a5e0facaf642e985d20b9cc5998b11266144c54843b188660b9c26a98b1028a4db417398b3316210c4219942d0b3600a417e84d32a86193c68c82e9086210cc17384fb040a5cac392936f31661cd4109849f14aa1cb4299814b0d0a62c4a1683b1126227e453e89d9142e08b40d882d906b61fdc3f9959d0fda26dc80d83cf11c90ec6174843108660b9c27d82052e561c949b798b30e6a084c24f8a550aa61cb4299814b0d0a50b4289874d121e2494485891108261b9c16c94cb0fe61fd43f6887b203618541e788e512110ba6218843305ce13ec102972b0e4a4dbc0a598b3316250b42cd80290b12165c2c8801712522a144f9837f09a6135432781190f96)))) (q (q (ReplayFast.packedGroup 6 0x1d4c069822f095259b4210802510261e3c02480ff00d2039c7c58932804b0094297875305ce165cc22852b056a0a9412944218a5e1d4c2108893295d1086060852f045e0b9c3c7842101cd164624f84b48a571dc4c24898107d22542254c09101be118c25a984905a9034e223852f05ce166c2c485970b22034c46a898d05a608cc4bc8964888f06b4081844701ee2332223c1030eae08fa069c0d311ee06b4295892881a714bc17382332d6218541f183e9088e0b4c173852f0ea65edc43b8815046600942cb82a501a634844bc877081a714bc1198091035a040c1738433122226844df947904ca282c06987f3140d111e0128597088e2384c6888d0888f612404881ad02060b9c21988cd11da23dc47d947930c65bbc47788dd290a5252048c4470f3a02440d684a9123a24b4307852f096624a411982e705851e7622381ad123214ae173808f0091111e0d6852b123214bc173804900d2040c46388e9045e0b9c3aa856b088e21c451f878d309221d44d3452b8206388c29581ad095a24a403481ad119a08c417384a1123a24b43a88446835b06b4213477192ca562c49e461587a25ac20d6c27b050e06b41b981030b3600a429783810ee228cc30a82fe8ee3166c014830102061a84173843101ea495c8c6926d1a9a497230ac1030bbb0a1c737452bb16a040a271c7572fd9111e06085dc884f0b9c02443f390ea528445c43478ff61eea160c47524650af69968874857717ac73741ad835a0dcc297837b057a10cca4b89ef070226f415d82d5309227a44fa88dd02060b9c3a9860f058227ccac28871111e18ac2e88e6e8583237430787530a9e08ac2078103316227b40a882c11e5e039c220878913ca20dc3b881af092a1a14295887885830b9c21042bb8a5e0dec0d68381137a0af4169899d13ea12944f4822b02060b9c15d89f3316212cc4f689e502a2511c41c884b0f425d5215dc7530c2a51020d6c2bd0a5e0e040d682bb11b2129446c82d3139610c4219942d139a236411582e713360b044e987550fe612bc4e342c1886210cca1689cd02a2525c4e783f304560b044ee8a510fe22502160c1030eb615542cb85910dde1884c4242bb82060dcc29782bd0d265d5408182eb146609b416d820d0d265db4219949705ce0aec53f8a77058225844aa83ed27cd0aee08186932eda0bac519826d05b608340a58433292e10c4a1683f304560aec54382c10fe22562160c0250b2e1fe215dc1030d265db473b82e72f6e040c1758a3304da0b6c1068877102a00942cb82a507860f34a2b41ad82060af42978381045605b41b982bb035a1e7424780df02061a4c2188433285a0b9c00f8017139a275c27187530582224c31585d1059e01a404b80e7035e1e344e988712b090b3e136828a8583040c1738873107a3aeca2389d3035e271a0d6c2bb057a14bc1c08373035a040c1758a3304c21a4cbb682e7058239dc167958510d64e147d389bb0fee2592167c1030d265db473b82eb146609842cd85890b2e16444d88a871f4e4e14405987513190b0608186932ea906be3ad8994835b266c4568103081e08ac2199497086250b41f98615139a054416089cf0d260b9c16781ab035a06bc4a0834729b61f7c4398426868f0e8c08182e7051a34841a38871084f561456f434793ba185446282e7084e1e341a389d32a4e1fdc9d288750fa601ac036876c868f040c2239592859f18542199497139e08ac207810305ce1dc43d8886b10161f74ac29845057e274c1e6828d279e27743f8958f12810b060d2820d0f621c0c3ee826105810aee15e852f07020dcc1a38433292e10c4a1683f30456103c167899b139a272c0a888ad057606943b8886b0f12200a15dc8ad02062294109870304c20aec4028812915b1d4c4eb42bbb08a0aec40287de90070b9c40142bb879a0aec14693cf115a2772452c431093e275c304872f0ea622943ef8813057e611414683cd079122964eb8753100b0b9c439878f10075edc43a89d300de129c4e342cf8206009421882db05d608341098a3310060b3c24f480382060bac16d820d02961a4cbb68433292e10c4a1683f3045600942cb8a5914ce1fc44a887f987f226223f8c40f035658421a3c10330921fc215ec52f070208ac1bd837302060af4c248347018227a43f8c79d13950d1e297837b04560e0415e834705a623723f6c3f9046e4f323d2c6ef07f622423d0c10305ce1a14348968913d90d1e297837b04560e0415e837302060d1c3cec2eb04da28ca1a3c52f06f608ac1c082bd05a6236215ec37302061e743498347057a5db44cd88d9019612944e543478172040c0128597086202fc060899b13560b6c17587ec857b1e741b983470f3a02e41b98103004a165c21882bd0f4a235c46c82db05d61e843f6c20d093e1cbca3d47a582061e7434984a50f4226c4baa899a8f43040c34980cb14ba5d544e54347820600944dd89dd1206032c16d82eb14ce08343d08a32857b1e741b98103004a0d1c15e89d7136a0b6c17580cb041a28cc53087a181a60b3e39782cf07950d1e081869301720b9c21888d711b223cc9f380cb079a23b4c0395fe857b1e74219949706e60af44d6853b094a0d1c17393fb10e2223c7cc42bd8866525c0658611057a273c29d9438857b1844219949702060b9c16d82eb041a28cc13084a514b2) (q (ReplayFast.packedGroup 6 0xb9425a80f511d6234c30781b111be0f44c0941b18a5e094446540f58a5e200c3fc94571022223c406889910161ffc409878f0ee225fc119840f0a9a093412798130f42182405782d1129e189c05c820f040e4c542e880e703ce01a4145833b139203d45028403036252d452b41b180d206c4a8f820113ce05c498b891a81eb094412780f530ee295caab8a648ff31dc41e687f30ff1200e41c860f04661d444019457102620443c7883d111e276a401c52f079a200c3f98973079e5f2c4b44839aa72183c119852f04a209341279813301e0f341e8880307620ab415787f3262a4c648b794cd06a2277a2cbc4b90a5e1dc417284b50b1616644718a1f0b2e05b44668a350bd6233c41c86911002181a467c60f04620b0a466c60f04621d44a1d459784a2093448980950b2e28d446688cf06e64fc44f04597849a165a467c913012a23341bc9761138123362978913012a1dc450f860f018208c44bb875108c6093412788cd05161744221862b26fe224cb82878f22c6475c1558d44919b14bc48980950ee2287c3a8828508fe10fc462cf7d106e222ca5744b991f214bc46282e504a228bc46680f50fe629e41e694b3097214ecaa18a8c919b28bc3aa840f131e08c4060858b0b32284c3fb94312d62522c40980af0f1e256c9b288cd14f206eca31892b0a0e29b49928606919b01a42a681b10402052c0b893ed1255232e07a87f311e20f34a59853d0a76233caa18900918f1dc43fc48c58ee2297a1abc3ab06ae0d649c848b3b0ee1002456c74930e9212611797f0907328a4489850714451f76060945889735aac54042e5896214bc25687dd3066007400a95e3107208e43b8824d10920a2c1b988ad05ca297c517892b018201bc25c958915110b963b888b3143e246c1178753286e01bc4089459111e02e417286092fbd22ce3078029122608a403793650f1e224c7cc966d147100a61178753005122b629784ad003a00543ee98332bc6093441c884905160dcc3b88a3d1496286c30788a5845e603a424c58b0b26563c2f648398ee2094412688eb11f2239c465860f11c608ac41c828b2a9e174451997f106f6236a41cc60f06e65fc42ec958f11f920162ec944c90070f343f987fb12ee25241ee89fc8ff71fec49b83d312e51fee1e883e912891f7e11794368fbb14bc2c585990fba562410387df05ca1cd439797550802224430347dd90061fec3ee8251049a093c40297c929992016103936e9007162c2cc856d0c0d1fee256801d002a578caa783a10ff60cf4c0247df84a2093c10182070fbe0f2a3fdc7fb26de081c1728b6d0ebd1fee2c585990eb2181a3fcc97f07a228123fbc98f145e0f4450947f384a2093c1e183c5041e1f7e39782e48fbb0944126824f0e4a1c9c1b887d384260b423d8c22f30611e8611795ad0172604c30482e48f3b0f54c22477181ba187c172475f8b16166430346dd828a1372297c2d50a5e268c4d984a5096226a44d786bb8c1e08ccc09452f92c6268c1e883eb07c6267c4dc852f13311ade96391b1062a493a2cdc53f0fa9165e1cf85eb05151626128813f069103d60e280f48a5f094412783fb27e514ae30c82d089731d3ca2c44a98472079a220c441106e212424b871d2d110af615e9586888f0bd41e5434b8d12053c3cf87f511420614b7a86bb02320d2a219c4690b5200d41a889a50f92208421d4431802e19c439698611e65109e7028c310a7e37e2210d46b2d6651f2174c3fd03d10b9e2dc85a70bbd061e01f818684971cd439386cc830f59d421d41038a8222f207fc227044a088c57840f584a2093c37c83ca81a71314a3c40498092423423792b0809311a423390948053405ca1b401f8b5210ea00bc2e70092007c00b81030d4210c4143828301a5007e0148877102a03fc00f80170a5e1d4c1f1841e805316242cb860730ce0ba42108103030e03dc53b83030d420b9c2cd802901ea1d7c17e834f072e092a210c01f05ce089cb7742e98b12165c303818701fe005c08182e705d2108449e88e52de603dc4ac442181fe007c00b82e72cda14bcb7983e316f20482174c0ff003e005c308852f07c604820c3c18705d224a417380ff002e5bcc29742e9830e14bc07f801f002e0b9cb7983e304562de4c094187895a061a129c7512b3103fe17380fe835b11bc943401f803e005c08186a105ce166c0148433316206b418082fd292e0c0c1cd929d233e4a2c2d6804104ba29bc53d87bf0cf212e4444865d254506b608186a105ce03d402480170506490a069d19f25164a4c6a692a0803f040c1ca801e812342142339088804b11a423a9294803f14bc00f892d086210cca168a6f02a20b9c0248069002e040c35080f5248603fc349859b005208ac0c4879f004a203c50a82ff07a220a44588a8e804b007c4968431086650b4537815105ce0124034801702061a8407a924301fe1a4c17589d72b2a0f8ca4f8a8e803f109c00f8095149d007e213810320060e5c218801705ce0a04bd840178b12165c3038017088e005c012852f012206b408182e7086624b44c88a8311f651e416982330eaa29bc4da96b10fe60fa41e88a6112ba0ba450a4017802e14bc1178025035a0dcc173892d13222a0c9ba96b1142a0fa41f1895d13ae1b7435b401781be0244231810305ce007c00b804901ee025a012c52f05ce) (ReplayFast.packedGroup 6 0xba60dc82e8925321dc40a985e862f46d418b9182924f036c0154925871e52ea172c1bb05c9247e26293412a65217e0d583ed2856247442f817927ed1b0e3619594923b06aca1588592d951b0e40088f10d851a5627c94e50d2a0bf248dd6370891130e07d84c29233370c6798d671f1e373248bd36f040a54ca488c22900de243ea1a8d5e921b5a6c4d2487f8b8a613a337c38310fe56d200bc0170cdd242e00b944290a3005c4284675802e19d2484c01731491bc600b86f0920f005cc494903802e6272480c01730e123fe00b8c8091fb005c9bc48fb802e527247cc0172ff523de00b97ce91eb005c70f407f802e01fa226c017089923ce00b93de91e3005c9c548ef802e569a476c0172b2104a600b812891d7005ca9a48e9802e5482473c0172789239600b94e891c7005ca0e45cb802e172a45bc017116d238600b938c91bf005c9bd48dd802e4ca246dc017264d236600b932a8057005c015459f802e167a46bcfc913b1235600b93490c0219d2469c03b0f5e10ea468c251049a0e4451948cd8a0a5c92465c53d1fe1232648689eb0a0e27c2463c03b2199230e350968a89cf089c2734839845e10923cec7490f39166e1f6859a90070f34bc347fb807610da3fcc22d18bd173603285cc8fef1d2c7b647f3846662b23e3c0d92e711ede34a83b2888f06f422342db87220b6a3d9c1111f9d10b62d6842c8f43169c775407d82b601f23b6c2331f510a460b082908e0b1a34c2c46e78eaa6092372c3fb30391b8e0848fc48c2b005c15a80f527fd139e3a38704897300e4aed43b38b1e5cba1d5c5112df50d5e209953686ab08849b142df8d1a5cea121c37b2d25030e3a79722811f0d5416f808f01ea10542ce858b0b32164c3b88357075625dc4c7896f0c221d4c061898b0a9a515c40587ff2b4606ec4c386e72a3e21e44b4868904850eae12782df01ea0d541479173049a47643b880df094a12bc07797632432418c90d85ad00965a5a1abc56704a209349e9877101be0b7c047824f09624c641b48393095e55a490e9101255a5fdc8d7435581ea0ad416a8251049e1d7c9f984b1141e284c3a880f50c220b7c3148895102a515c4fe42df85be0d54128824f0ebe4fcc4b9808f0ee2568c0dd89870dce12c44c587510a9a4c6407a8611082a16742c585990b261294257897f2ec65d9c065862929c2224c342883d288e13fc4c142438486264a1aac35507ae03d4147877101be093412783b1094a12bcbb190db06ae0abc2d690dd01de40c4234977486af12942579763011e093c8bb80ef209211a4be589c486ab03d416f86110ee2023c128824f0ebe4fcc20a824d0962568c1d88a0f03761294257854d0ea228345028a010c52032c449888b107a4e14a6e944729b6282415482ad27a6430486689df0a4a0d64a7042df84a2093c3af93f30fed098e348880084871d7c128867307360d120f8c5132d1a0dfc1a5886e818f5f8430a89f6818712c43b8408f81ea0ad416a84b1018e023c128824f0ebe4fcc3fd8976811f031c4c58937044e0944127875f27e625cc0d480c3011e0944127875f27e625cc8c183ab01ea09348b282b7057207c44b789770a9a03d420a8251049a1d54a2b88131016080425c887883e303d415b82b90a9a10540f8408f818e262c49b822704a2093c3af93f312e606a40618771011e25dc07a945710164e147d38242811f037c2a68251049e1d7c9f9897301ea10542ce858b0b32164c15c82b705be25bc13189770eaa515c1ab88130402053c1aa8907247e023c142907324a2169c27342df81ea0adc128824d27a6260c2a680f5082a16742c585990b2625dca2b88130402052c0a883690726241a0f8c3570eaa25da063c0c301ea0a3c0638251049e1d7c9f9894504a2093c3af93f313fa03d4128824f0ebe4fcca448a12818f0944127875f27e603d4147894507d227f2061c0c31316031c06180f503e225dc49b898f1e36202c9c294db048712944bf41f184a2093c3af93f301ea25dc49b88d30ff606a405f945728b6202a063c0c304a2093c3af93f312e5030e128824f0ebe4fcc07a80c3141e27f43fd877128ae202c9c294db094a2812061c24f0eda0f748b9825124061dc43af80f5076628a44648a812b1618440f8880b0dca1b8c9c282bf018e030c1219207060e0b7c4e843b381ea0ecc51786110ea2129450f8ce929b50ece1ee82270352515c40587ff07661c6c25280f528ae202c9c294db3026297a3b6c9570eda0f444a4476d8eda093c07a895b049a476430888c305062524831945703e2012c40586e50dc6090c9c280c3057d1db6127917304a2480c3af9207060e24fc16fc67f0689090e127917304a2480c12691d904860a14141922120c616e42d380330f661edc3b687c705be54ba3b8c0f5056a0b522cbc3cf0b2d18561bd837d125d165e1ba8ff48acf09441268395146514be4938a29045a244a25cc6850acd0b9611a982c81eb0b9407a8a290a5e0b4c17280f5150214bc3b88a5b0c1e12e4c2388f4897303d4172852f079a1fcc5078a2907a2262a07ac52f05a603d20d8c7510c1e50bc6a240f581ea165c11996b1097214bc2cb81b104660f343f988df0c2a234a0d8c2332dde21c43a8852f315a5ac41b983cd0fe6231c447878d049a183c9b2862b00d2174414540f58b2e08cc25c852f0ee2))) (q (ReplayFast.packedGroup 6 0x1b4426887cb1f463de444ec4e1132a582cae2473b80120a24108821b042e082c4b48fa48e63002403982891f3e084410d821704163e942bdc46d050e39aa144c0090e6e085c13e836f0e521cec44e87310512260c36886790af5260e39d800912d10a26039827d0e76227414480090e6e260caca8968930715542ab85f102722e8c5d2853b17551cc644e873b00121cdc10b827d06de01cc39485550aae3c444b486d10cf21cc43e58f85060e5654bca4969842e15542ac820b2ad20a1c0d0473180121cdc10b836f0e521b4433c84d10e610a260048737042e0dbc39485550ab205b4ab486d12b2a19e426887cb051215542ac85572f2a0ddc6b885071add227639d889d02f205fc1438e54913b1cdc00485590aaa1cec1058217033a55a4aca82110aae25a239dc009042e155410582110aae1cec0ce889d050e07444b4c1e71649227639b80092b2a1cec1058217033a09f41b784dd0cfe25a239dc27d00121cdc10b836f023e3c744c1873b0dfa565481185ed06420a1c2c78e791d8a00cc44e900e930709f40048737042e0dbc3948f1d0e761b44c4b457b88ca13443e5857b1e19219e00487290e6e219a4bdc0090436085c10582111f4a1cec78e49698436085c2aa855904160844ab48d191f49219e33c86d08e771f2c29847318f960a261448f1108ca3c32144c0090e6e085c1b7857b1f9a0a247c2457b8ab2119479e8f811fb20d4418384e11a2514c67f082891f190d5e1bb8d66851316b418395f483a3086c10b820b0422261a08fc5b1023d072e0218148823f161c4b1400984f20022029c1d51e7100260298ef70012047c7fc8f110b7614c478e8f0d08ca072c02785a5086a206441289951e321344768803f03a21a8477941d19ff23c4423285a5086a206441289951e3209fc07984d11da2450c2aa93b51e5a061a0e5c289023f014c78680531e3a396c77b80090a62085c2aa8559041600d423984371032209408f804f0d9201ccab48f11033626547ab411f88e614847928e512b3501ce2ac855b314d014e0298285009d014e2bd81190a6201cc00483730ab2155c2ad873b0e6213540568fad01e6006c22d80531fc239444d04053807a169c21a915f1032208c1898969104a1f143cd8f851ca2047c02989a52cc2220c8a181cb03a2032c1ab473b8af6002408c85a709aa1cec7d695f508e225a239dcf930ab2156c7f08fcd08ee59c473945478fc237f2004c463050a013c5db80090d42151c173888710423d0c7a9873185ce221c4108f430a4204644c184d50626256a2a3c0090d420a14027852108c63c34133c5a52d0105f6027852105ce221c4108f431f6e05f4192898280130a144338e8904ce1cc402784630a6215642ab85b300123c3472f85a5086a207c432873b188259ec7a086fd12f6151a39dc46313363eb439d40098a620dcc14282670e62219c2d9820b042207a4744804f08c6169c00485a70a42193c2ac8557086a457c40c881f10363104192884110ca1d94b3d8f411f7e177c37e80fb1f7a147c2a38543097e07449f7400988c615542ad8fb703ae0c945eb8bf917fe300479d82af050654e400487771ce5219e142899c8e630a1402784630a620c0c19f83331d121cc439dcf0d1dfe397c2d28435007e52e2133c2850a62085c39b833d095e267c1d0834f06e2099c16a873b0436312416842678aae1564b3d804f0a422edc39d821b03920b5415a82d104ce0ed43e48bd3080620844338e890dfa26244c2854693470c4cafa49a19e1a3fec7c0499f850a085c10580950336267608c817c9337118c7688f0d1e32397c07d8999807e04949ce84368f2f17942cf47318ab2155c056802101e613547d685310e620844181833d078e59047718fb71f0200f40eb81250f261e5c3e681a30f7e266c12f85710ae640544cc499b855226666fa8f60932b13848a1499392c618bc8118fe113023c722f8c5550aae109c2f8853d0a7630da4c5ce5b1ce6399c4c58e82932331ec63e853b190526362d583153005262e2d583152be925862ac855b0b8211e422c4531850a013c4ae88ab0a623fbc75480c903aa046419584db1e763eb44b045319156013c4ae85590aae5b9c41187c32c92262c76580c902323524298498b865605f2455cf2b1e1a3a3c06481191156136c7d68efe9313169401f843c930f3e9473c81751ddd26167ec851f1fa505de0bb81791cd5260e01e9608930316a4a0596e692ff3e242708f8492f73c5428f8f1892e713447ff851f201d25c678e8fe11f1a403c42d8ffe92db0544acc49699f1a0c4c78e45318a623e5c1898f2a92cb075c7df49639d7e13724b0c0f91f01257e4a78d5692bb168c2d38f2a92b73eb47c043b18762476486a82ab22c92566b338b1b07aa2c724abc33d31512556345970692a7180c30288fc8cef19dc333859e8ed31da45d9850517591da628387688d2b1a540b184fa92a31aac2388435103e206c44487652661253e5ff853f1a9d253630897e692970464b5042bf857e1c6ca5e4949815e54ea4a3d0c321fa0c5487349458d221b424a1d64d127b0d3c49e4565815e15924a0c7510c55247629f891c927b177c7c1807683bf1e9c0ef493b88ca4452499c8db033524c60319346925f19c43ab889f09a6181430184cb0b3d21261c18848925b02bca4548e591ca079a495c8ff03cd) (q (ReplayFast.packedGroup 6 0x16ee00398848af7001c9ac455b800e538a2acc0070c89155e003954c8aab001caaf410f800e043a298c007273d14b600385c68a47001c4704521800e4d22274c007267d1396003933c820b001c08244c1800e1cfa10ec0070439112e00386472cc910e61ff867f146110de38987e4876b23f436843a9800e24c422e432f800e17fc46a4289800e0934384870d0c06171c2cf427f807200dc893421b83a60abc1d442179a76141469b417d8b761ed20aac1ab2d45049e0199608824736cc2838b8e823f00cc7f440f3869e574a064c03b087501ce5538aa30a0a2aaa027c00f2a01002654c83751539001e21c82170aaa156439b8009000e01cc091821b0192049c130836f009e03cc1bb83851b023624283897a81e7048c0048007023203ca027c007009e002408f8f0304fe3e7208fc0090e6e085c00380c9024e09841b7812304360464039816d009e15542ac897b0d6a55a44ec8463068205f414440c989a6001c09181550982047c08c80c91f5a3a620aac009000e013c36b81551e063ec47ce89630c5e26020aac21b0012001c02786d712ba01cc0b685210aaa15644b189930c5e55a423185df000e013c4ae8887110a2084444843502aa3fba091c12309b909fe2d295f483a334ac696853b1a65048e0918007009e049c744807302f200242ac855b03a23f8421b898906a220643e289a511363fca091c0071d12013c0048f9d0b4a13547d68f7913463c0a039c00900e60ed4003804f02463fec7bc81190aae1564b3d84d4824701cc004800701e7032474f407380121cdc10b80070896049c130836f009e0ed429080731d12086c3e585310d6a03cc4ec83071f02010477940f3889615542ab867f027e2d6a039c0090e6e085c003844b024e09841b7804f076a169c775831f2b721f04079879904fe0cbc03986410245112e003804f076a169c260844b02320c7c7fd84db2bea256a225c4c1076a001c2ac85571d121394190830708963e5a272c007009e0ed4260873700121ca436785a70aaa155cafa8fef0d5a276409f814516562f1429e8bca8983001c02783b50b4e00247ce8fb100825b9c41187c309ca580c7bc444bacf6134a1dacf0d076a00fc144443789aa3eb47c643b5800e0ed409388aa876b00247818007009e169421e881b0eca2c1c78e4289800e401210dc00700121ca439b86d4841709841454177929e150429d8bfc8247528c079832f066e0bf2039d4a3000a03ec4b2400792c2001c0bb820b00e63e141838f1080e7082c00380731f9a048c0bb84630ab2155cb3d84d317a63c447a1831910463eec3e183b51ec6096c755420b800e01cc7e6846322be3c42091c00702ee01cc23185590aae02b426a80f300363eb40918fcd1dca3e14184844b1fe5048e2ac855b0511001e0bb807308c6002410b855904161cdc2ab80071f5a0db410d819d015a03cc09184371dc63e040bc830909d20d4479e82811ce63c34a518795098110de091855900e6155c10d80ad01e6001c7d6817708c610dc76c844b063e3bfa21bc21b02ee10dc18483071da110de091855900e6155c10d80ad01e605dc231843708963b42274c5550ab22d645bd88672ed22dfa225c179007e148c40b443780e6118c8af41238ab201cc2ab821b015a03cc00480071f5a05dc2318fe11f1a3bbc184803f086e208c3cd8123050e074210dc0071f5a05dc039846309a23b14317859504363f847c69023061616a421a881f1112197c37e98ae843713a40038ec50c5e13447d6817700e6118c225847d0ff600ec411877f043513a6003873700121ca426886d11f5a05dc0398f811fde0c2c35789d9027e05142748e73095e05fc9d98ea889d311f4039444b9d963a6418586af0b52512c32e421ba686262a108c17f1649047e18583071e55001e0bb807308c6047c00382111e3a3d247f0824d0b863d0c40c933509a613544b88fff12e61904af4859f0bfa3dba108c07309aa134c0bb800704fa118c00482170e6e0dbc7a28ef71e7a1f2c7a1852d1e61001e26984d5087e118c00482170e6e09841b787cb000e450c108899512fe3f641a889a50f9220847a18f188423135426980090e6e085c130836f0f96118c7f08f8d06a2084421a8997103108467f085ad1e39001e26984d5104a20640038fe11e863c72003c8251032209c42280090e6e085c130836f0f9610fc108897f1f023e2421a84370ae6001a108c82b0ee60d444d2417780e6118c004821b042e082c1088fa50af6112c7bc84e91e6a05dc44e8fa282ef01cc23180091f3a05dc2688fb10b5210d441187c308963de423e8e6b006a17c2274c00908963de410b857b02ee01cc7ce82110436082c7d28463050239ac01a84371032208c42087c309d23e8c2688fb10be3580c781444b8af600240398f9d0422086c10b820b1f4a118c2ac85572cf63e8c2708f031e862064412884108fa39ac026844b0aee12f428f8fa08af7002403984791f3d05de00485590aae156c056801b02ee3e7c144c5c108c105de039846300123e7476d881710461dfc01f847d0012084410d821704163e940bb8fb91cd501ce004821b042e082c108807305123e947cf857b0e6e00242ac85550422086c10b820b05123e94398819d2ad256540f385f08e63002403982891f3e084410d821704163e9413e8f350e6e0dbc39487310e76) (ReplayFast.packedGroup 6 0x391690f9103055646c20e1c1c303821bea71ed80b1c7a438415490ca9c7b0ab4157917a9c473c1475082ab1eb5387e3a394269b03535c4544d7b85fa545a6b7c6750d9927d629889f494f30bac53c46458c8a62042cf4bb78d32173a0b1c163176d356605588ff0382101a6aad20921e20aac8cb46a3885a1a8a6a6c2ab2451352e20b821c9a93018c0af84609a6f101c20582eb079534ae19b8f409a5326142034c5f8b5a59aa614c4510055041646d802b020a067260ccc5f183230341ef8c2899db55a4bc6988327a533a662f8e3c992305a434e82eb06e130661e883eb183132064ac8b2c98bf0fa41fa83dd1b2d31366268dbd07be3632626c3eb07a23672617cc2f17522dcc1be8b8e98930f8c1f783f1185131063248344985f58f41bd83871ae930865cb97f51bb530062878b9a97fb11cc236925497f329641b64a6194b2524252eca6114b92f16054968e977302a41534bb7899213ea5d1c5af15212dfe53883ca96f317f44918f0711fa1c443684b6da07a5f448894b5b8b5e55fcaa387110e1617fa5a7c29b080d2cce71785410a76313258dc7350e4e1b42582c6f30dee2142573c5c131012b7e099802a95ab0cec1d04a2994520a82569c8fd0d992556a428954957b1ab49154ab38a82308254cc5b315231b5c3034a898c022a22547d6a9179e2e9c2878bc8951b577c26d46f98df25ada545c5b31eaa181a3d5c6050c06296208dc11b0f552a261de82a2950f529c9a84a85a23a1ab488f4a83800e117a540c72d07720dc253fc52d00b929f652c84c087230e4433b86ce94ef29dc81d84752fe5138e349839109c529ee3ab85ba94f30e3ca484a77a212443c23790388d2b07bc34a4117822e00aa1abcd2d06ae2e5a539c399143129c62fd86f30b3d29be7f586990b3d29b65b3837f1a2927164e28dda932f44ec4cb971f239d29ae56a8a9706f62b4a49dc93b221211ac887493b88e224ea534ca69236e11ac8de4a6988e211948e24a219ace28846ed4a679a1e349c4ec8bf51a5234ac532c41301823b7a531c22d153929869d8902d02f240f252fd1110d5a443a52ed3b12069296e87b86ab21f5296634d86970b3d0eee15a80f508360a641dd88db043901ce582807294af240c29c4a55854e16541804a53856a03d430e86190cea092a528d4130ff1293e3a5874d1c01291e36086c70981290e8e691b908ce4702520d055239a11d48dc4a3f8d3e130251cc5fd0b3d28de8df86ab237928d626083cb0ab21a7a2abc55703c607844fa4a31877602a46fa4a2987760872513c2b501ea106c38886030c0a17c42cf4123824636da512c70b0e221302511cd6106f236ea4f7d10513de43fa510c37f172d287e1fa8b9c9433081c10989630331280e0bf8a02942f30941ee8d92942b49dc238927e9417282c50a92c90d5e4b0250ac6ad0d6a4b0a509cced06f62d5a508ca11256211ac9544a1188ca11c495b4a0f88ea41aa160d225141e0b048334a0f88ce11a48364a0d91fa1b3a4f8c0af1835012602489f1255121f688e887d2215282e94292830d5649fa504cae707be2bda503c6ad0b463d2a502c7150e5a173c46f49fda26e05d490449fb93fa27ea4f5c9eb0c0d280e0ba914e83d3083c10381e894031cb439186ce93cf28044f38c1a94030fac1f48c3693fb0fac55e49fb95660fd457b49f998660fa46dc49f7863e56e24fac16b043927ce2dc91ec93e34adc23a908e86574a14195913e93df11d481b49ed8bda27ae47e852293d31c342e349e787ea36f24f2d1b308ea413a4f1c04b0b723bd24f0d3cb11e1277e19191b493bb33c45a783871a01276e2758c0e93af14b413b49d3a19e1ab486849d19b8e358c1bf8b90939f23fc10e49cd846e06e40f349cb841e084c08b49c98cf25312197c32f0ce9271e5718afd06fa2bb217ac2f5053e00aa4e2c3791acd270e6488c6f18e626fe1be89d8937b102cb61834893775d0c4ec40c7818e28d4489837f13c126e6055802a8de31bc429949b7821a05aa4dac9af00ae057404b49b38b561bfa0fad5d92dfe07d24d8cdc706f635ea4d7c70306de16fc2f645798b5615e22b8c51f0ae215ccb0e912b097926b66db837d1ae126ae2fe970c816b00e405a49a9842e27624d3c387173d268e19592c29343156417e499f88062ee4203499da69e1c64b3d4217842e143c2848d4a9337240c0554997a2760cac189926e9327430c8d081d5224d262eb8e8cbb1966141465b49878a8214ec6174985838206f40154983a12211a495a497f8a22188a4bdc3d12e4925ce20c815d043925c6a7983c4925324a4b46496981ae033425a4965846e15524b1c12b0276185218bd011062e44a24b0c13f0cf20d324aec23d12b7057c0ce494f8b5a5b9a4a0c61505a124c62d183150eed2386026846f11c123962d1932e91c305d4018807691ab0efc10e48b7ab1a058426748ab8b52503a44ec8d91137050c9db48858152087243fc22507025aba433c39f033d1f9610e88ff0e511e6e2d788b7290d1e5634886d48ee7070410e473f818208c43c6888f29f22502003c00712611cee003887e8e6f001c47246c3800e1b0a398c00730f91ca6003967c8daf001cb3142a1800e0a8232fc0071fcd191e00390428c8b001cc3c463d800e40aa2ffc007309917c600386468b8f001c31e45c3800e614202ec00700b9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46545bbd15f24ed048e0918eef0a22140c5c94b6396e62dec5b185110a060dd45bb4fe19fc22e741ef8b82a047408c950908708ea4a2a81dc6690cf6167a816c3012bbe56da507d23b141e48a2815c4751b0d408e811928f08ee420a811c47108e6422280dc53d11792e86573859f120e2e8280cd01906420c2c8255019a0fe0c1c82d5017a482465c18a92909f8b0d14b16834c9dff3f1477f90829307260c956466d8cda405626384d899034a2c6c3919e982f49dc6c39194971b5e9c4ac851307c125664ac8c81173a0f4c5c643e1982e0f82809d2990d564a6a1c5c38b068e097237dc6010df53fcec418ff29f7b043417e4fbb9f7a3eea808c4772131403e05588eaa017082410a81a0a00b081ca144fff8b822a0a6cdcd9b1b7625ec7014ffba63612d27fcc47900cd0a7614e82d09fef0aac8354ff594b20dba7f9d6d108b24eec2e4836e9fe3551471e47c9aca658143e44fef8c3e12d27f5c72712813f9e30f8fe69fd3415423791c09fcf03741684fe187d60f445c64fdf89821cec34f4fdb94b20daa7ecc4a501e20ea25bcc24f16f13f4e25087688cc3083c168465b855a45c22b9c6610ae6196a7e7c04d14552b7e0a38ade94b7296c87e4fcd933a134a7e5d47110213f261f594b29f8b11cc232908496c7140c2888b629f8732dc65a8cbd0a76605a068c0d12e253efe08883c89f7b58bc8d7831d239d0cae19591949f77467c93f832725453e4e08682fe98430f8c600cc011841355ea1b84252f3e38ca68fcd1f07aa355a1f0cf931b2a0f846f14fb98c4632aa7dbc2d1037237d27d8c59520253a1696d8e8523993e5e7cb91a69f5b36f46db853b1b6937de6f88df70a7637ba1edcd9107b6377268ecd1d30863502486c4e112193ea6bc991b89f4b3e948dd4fa78e5e0b427d2d2e1062a49626a7cbff1a9e34b448e8d569f470d841db821c9f3f3e7c7d0c327061a496a7cfd1bf062246127ceccdb193632a2401c10d0b950c5e40183169f33495c96b92d30c7248a27cbd219097243fa7c9cc17184d3e36386870914f93e265c9850517353e1633c84dc9f071ce439586cc9deb160ca06410d821a3bd250bd7b3142e6032534c72d2919290e5348a4298c31d6c6304f818d261b32367c7390e561b3a7b1c1bb30b53d867b097b0967b3d8c59e96d916892cf6284851516793dfe2d986d70e12181a7bccd3b0c4634927b7d7a10c82352e088810d1a960bea7b6c3872eb53dae38288e71db119161fa83e91a6518b631686449ec732cc59c850d19753d867b0928f08ca4a527b0c46b08e24a1a7aec71b298128363ab8a0c9eb701ec6644e999d32328a7abc7570e2929f620c8a7c937323fc4dc4f53a236074c8ad4185830a2cda7a5c72d0e461b327a4c4c70b3d3d160b1969c8997132c3784f41a55a52948d74ed98eae3b6279ec6112f69139e6f084e71b253cee296859e9e731eac79ac26514493cc6af08cdc9ddb3f0c4ec4b338aba2cca17ac24f05e90a26302828884370c9410d496d8a0e25b2748c3e912591fc611287f0989308ac77640fd855603f247ac8f52eb12fce6248e9091eb0f8c5f941cf870e073a458c69d11e91bce37988b08deb1bd4a37416182c252023e3c15b0f8d024e046808501261dc4015452d84c214b2421c22310850476123811c8fe3153c3f84eed8c223bb2797c22b1ed509561f482549e5b0fecbfc4f2bac7653920e7c50d039d3c7611a984a9e370c9419391489e333b146564f15ae2a5a72788d6692cf51ece1a487b306993c361938311231d2fe65fc824d06d1046ebc28b971bba308c6e9811b1bb523eeba488fa9e0f0e045d44f039c162eac1c38dbc9447288c1ba97829dff11b49434ba18be213f2510cba114410d5e1ab8b7b9dfe2d9c1ba8b7a9dff0dec1c08d1496e757241ba838116e53bde00b86d09deb044410e48b185e60f12095c12b033904d63a4813511613bbe5cb850b1b993bae46c84fc98035b846008b8e821f135408780ac9dcb328c65d838318e93b8e65d8ca306fa322276fd711168a5d6c6564ed1968233641c38ca89bff328c7688dfe94df29bc26048699d2221a275fcc831d7e31ca76ecca11fed2cd659a8b369d233a44b9e8cae89cf0f8427348fd91fa2002434c86918f93aae7558ca89db732dc3118ca29db323f4569870909813a7e63e89d92cee2cc2747ce9f166d2596205896508053a26a728cc99d123a3c6648b409da70dcc3114ed197be0f9463a4ecb85d65b1a762cbeb07da338204fc3d3013d3afe1f68bd692c30e744b04eb98c463362664ce8f0a1633220c2c6231681044e0898184966b2d1c1ea8b349d575c3c66d4c9b87aa326a754c12f028200aa74fcb4707da2c5274cccbd07da2f7a748c3e707ca2fb2747ce890a06144459e413b827604ac0154e89967232dc2838cb290d331cc641886917ad3a0e9c0898a916722cc2054e79866a0da2694c8ff1a51230e461974f2ad914b602c852c9bff328cb3c8cb6986f4edc0a18e5e939b32346648f8f1981261e4e68402884f109c4c38c370a7a37fa73bc2ab20c539ce86682ad22f939ae15782a921c5399e93f919f055e43da72fc20d015623723d7c03b0f5e1fea602cc4917ea0fac6024e239e6e388a72dc3dd17e9395693c9081232a60549414bf387a20fa45f94e51a1de4654155920693430f240de89a10789) (ReplayFast.packedGroup 6 0x75487746498c920fbc1f28ca88c932f9c1f18c2285f30424b42864905f14a5e8a982d4a52b0b24310465b8cb639423f9cbdd17ce2fa43f98aae8cb70abc32d5293a6360b5289bd62b1e36469c8f592b125660b8489b4f1ba2be413c8b287c9236525462d189509c4f17f4b6394c2991b321c3118c8c9aff0e349324d6b8c1e456a4aacf1b1afe376c6e88d6b12aa15aa6bfd4370c46603c4078bcb1c4e1c744258d7f09e14a363ac8714a50f31cc63f8bd7201a31da942d69d21b949ceb1482d49f7b17f4a6197131f7a5b1a824c22d2091044617e82fb02224f3a934ce3d1dbd4996145925984da0b5272dc8f51a36396c6395257a1e2457c861525192820b52926d17313b139ae7358e44a2e72cc463e892918e5454e13696d0a1c72cc463f8c7d21c631da472c6ad11c944be8d28d8725213c6e71986231bbd268e4d189d899cf46c419092c693bf339c67191731a590ca6194832ba2a60cac4ef912886570c7418d912e86530cac78d91a50652449a86ac72521a9300e1188c02a4975c946ef5243a6264a02538ca710791454e18f83190642454a920d40504ed48ee1b583690e4a5f22919c7351281404e8099296a4634a9c94f86ab254944b613e96d0969333a450549a39d560e1c5a4470793461c1cb90912c89f35b6c27c5225889e13e2330c6611aa1487e1078d50a357492c95d8315235548769c3940305a1229661388a518ad46be0db80aa9b574afc97e83272395268e8a789a3235d368eb5681e6923b12dc48e4ae99b4636546d587b115d1486e55d8c2718ae1ec461e49d5a5da42c24e0c3a126a255a2419ca1110664ab249fc93f01ea2704a4489d48a63078c0f085308dff00e437f511580265b3a216d115085a46fc2d191bca42f4abcb2091b0a40716e413351ff883205a43f251fd8fba30aa60fcc072926307a4f2c9e5234d256626991df099d0f864ac851507c141d6850831520e947ee4839514a3ef2b9c03d957ea3db276456e8513152d3d065388f4105ee0f2a8f3c7090e1a17fa8efd7b909b9472652c82f72dee4f6246dc8db0055410e269934f21b938de8218e3683e308b40f84311a32246cc18891d4a38f1d2c31451b7a04a5ea2569c75b15a545f691686ab24550a4e1d28292a2f7361c21d91c72d0645ea8bbc6ab256522de2c7967b116d34761818d1ca2e725e46975149a12e4b2472192b29e8308341db83709ceb36e470483ed1865372e21f8f7c88c346cc18a925081933d0423091b322ca469c827964d1cea0322230c2e1222a372a18bd3d308c20c5a87dc7cb03de1352862c5410a7e38ac6e98e150f622c227d0d1490981249e06b89269f331b5cbc884c088c3013c2304dcba61e361c3dc92b123d65e8c8464b959b0e2e5488c401f862a007c355925084bf0b842d5825f2b8226325cacd871f4125b66e5896d1729339e3118d5321f6339a7a0d0c51b0e43fa2b7c7250add18e67a08639294a3e628aed3d706e205949df515ba04a603a5dbc453176d456602886cb08e611c473e44fda1aa13f28abc18f0439007e00f85a9281145262968620a287087446cc0ab11b103f602580fca277026c06f821aa26f1aacbf5512baaa247da37fc5b90dfd448e109958ca23b2d7c6728d3d1a4a3124688511b91be1c5288cd1a724920c5495946498c92557268acd2d1a2a339c5b38c491aa5445e7d98492a22b10b42d585a725c536a61e283c30e46080c9b7484f909e5bc268fd1b11b0e4aba1edcd1f07b60f9c1e78da8a2273f2ca1b5103a57e424c8d895ef255d347e68f8d2ca1f71844c0750e3845a62e2870c1bb0a693c360f693cd18951ade78686b68c7347248bd91c70c724632064c42d01913c3678691d3061a49ca86ed0dd21c20c44be350e1a4de0c348e750dda586493418a91aea1ab1cb439a873914dd352e6a582fca1a71cec2cf50a982724f72820ccc7194a0f5464c4eab99c633dc1c28b4c935b26b47014e999a76380c1c18db695b72b6c7554c558d5e1ad48914adb95b637741fa8c2295b70fac1f48c54929308c44a44ab195622b6c0aa8adc938b27144ec8d2d06fa34526c4c03f006a4112053c007043a029c01549c5938a0dd41c18d8891b7236c0334d5d94b251f2596c407066a1be2511ca23165922160538884965b2cb44ec4a1994320b42596cd1106fa3492514d7131451287e50f8b2d1639287e1f48a1e992f0dfc6ae4009801229aa43ec87d192e41042389038992f11cc23b910e835b31346518c9707aa32f2048c9e71d3100960d680250121421e77f908721524a2a674cce91db92dceae48b73171e0ddc6b050bf8b72049a4f8c9f115d942be58a837b17b12b065608a9493e716dc4f950ad9b7a2eac1bd8d768e031d2438050ab99b637741e88da8965b0fac59646fb87821bea560cac1158941ceb968b3881b7059c06d4c4198823f12783d0732efe3c1c4ec50a988d24a4a06dc0db2f7d428eabc8db6a1332bf41c38a9ea10b02bc605cc0b180e2c741bf8c26a0e75dac6dd4ac9958a188c56441ada51e06b4841506b86d2397e1098e5ea0cf2b14566838715292bde1038aeb9202079a504d06714122bdc5cb4a09870a0e046ed49b794120fac57548d5936e2352833c9d91a5a0e1c5b34af787062f2a575caf707a22baa82fc223154d412611882271525410e29f8e2c9ddf4a348af91a096f7)) (q (ReplayFast.packedGroup 6 0x50c48087e48f2f1e5c33f8e729533217426689408f2f39cc2d9833f12465d3402287971532132413c92508f2f12b4aa3839b07320e3418184631ce616cc199833d1246181c3cb97cb267601443658b8d22be3c12739c39b07326014016499187ce0fac4c84e459a662fd42a09216822708aca69811294c708c45314e3187d6530254cc4d5067e134a363c6d721a51b0636086c7153138be8ef84dd12b251cc0e5804f277d36ae0f081489aff17c47ef4d6b8d36191a6b2d02516392dd65ba8b909ab34e8c80280aa9a8f1b5c7d04ad995b22762698d05721660c5483d4cf7a16241e418a905499cf447c8758315219532860bf9018989f14b413b4c37a62a4a8a60fc6b51de5045e47f811696572c9cab38b2a982b1aac84b4ad995ba141456c4bb7a1224ab4acd91ee92c7081c109896303392e4e3ad86d493970b444e5894091b346c49278307250105de0bb8b330f62351a18ed24319ce0c7418c91d289f7236427d4b7b8136027491b48d18652312c983439191a20e424d8ccf713612c8e3a28d3090bf14fc42f4ae9a1aa5cfa528d54b06510fc61f88ca0947f1a649124a398c362eda51ac75b0f2926e63a49872853b035414e4445849e28e2217c42f088925b600c8d588e7f183c39f46a38c9e1a8a1bfc41714690d2e1bf834a92bf084c61b49559d06230a48dc42b1235240e2888a5087231a4c1c8485f8456217a45bc5b3121122961fd8eca8f2f3ec4a43875d147d182e305860d0f691dce18b91068ca7336c667853f17cd13b62d7879680e722242b9402d89ba0464016814709a6477cbe58303095a1284231877105aa0904bc2841b0c2a1dcc1b9838d050a09e4141833108fe01ccb53845109ee2b7c10e81c101520b4432988b70c125d1c798915b171a2f7465790c5220501ce16a82b509da5b14039969d114a25547fe890307d202bc78d90fe92ab1da428985052a7202bc59148a5ad8a22946ed8e1b18a60fa43d848a58ed254e430780af114922de15a830305a21cbcba383c5171a3c6c3f387efa4320aac87f44ed887e0b5420d9785048212dcb15865305921fbc37e885d0896133c3a0862f12aa13b445b890303b252c2481cc2318a235ac61d48b7a5fa1a8c96c44ed8c4639cc437884b183e13b44b68b93282a359242ec7190dda540c6fa47efaa8e3ec408d465385a21cbcba383c50ca51dce16a84dd005a051c26991df095a12843b883450c961dcc2d785e504fa23c4b9385fd12811dce26983450c9613740a391df05aa185420d97cb04821dc43f791531f8a1dcc042827b0126172c14c8fa68ee70a2c23f940509ee1dcc56f47ef89a60d1432584dd028e477c30a97cb2f0a0c0c23187712cf61c647e28d7f010a024c48180ab2a06512414686d90ca65b14039969d171a282c574921b1e1202bc7fe95391b8d194eb158c19182a5e9cc5c9040865b19543558653003e46ca18bd223055646d216ece3118a6316c29d8c4e805b134c8ef89b9050a0a0c23f827906e612b416a83a1005a17f416482dd0c0a15bc795899d06e245741069449116d0b7620d95471f621d7408d84f51fba13041e0934e8237217426780190e3237d2016c4d323be137423f84ad09421dc45bd804f05ba551c9df96a7005a21a44af91ec805b11fc26982dd23be13743b88b7b029200b4027834f056a046425684a108c636ac5f98fbb0236391216ec4a10c061814ba38f2b2aaa48744ce9122823711fcaa38bf3277e0c5cb5382d7164a4a94289811b236e203c40887ef111e0b741968e2f0d56189a7ddc34f08fe118cb4e80c9089e2fcc30186052c6536ae2168e3d22f636ac3f980c903b2442a5bdd3152632050c8d794cd005611444ce495f93b22dec7358b250a26257a5bdcf31253a31dcc648c7c93730b547dd82c50bfa12b425084630ee213748ef84d31372072c871828b1246179423c856f0b3e5c9c1b59715260e346446b8e67250d26e626984dd05aa3eec16285fd058e12b42318771263226e414c934f260e0da44ec8d1922e62dec92b8e67055e235ca6f93e92eae16bc2cf4fbb85aa1dc47fc84ad0942118c26e91df09a63bc404990e325723eec2b790931a3207bc98393f31cb62dea7ddd2b909a63eec20d8fb10eba521c9328e6b2536235c8a996a71a3226840e888f516f54a6e9838e5f22a62672932cedf250e2fcc60b50e38b0e18142d792651a32397c5bd925725364a1a7fcd315263207b48d789b9a3be050c71b92bb012626e47fc4fbb9c7a3eec87152bba3be050c04989b9051541264ec8c7d0a262cc272fc3292d0a4c1a3e9ce5f1fe90bbe1778a5906de239c3e94cf7870e5e72509ca1319ed340e3078d029ce741242b54c6792f262e46334e6b9cd639cc72248d9841a084c46c52b9ae8e5d32957d29903b2075c85b4fb9b012413a634cfb919ad318e631862318d147c647f81ea92db14f44b64c0d87de23d41eb8c0ca12758a410995548f93424c95791f10f924b1295bc26d128121a6434921703a2188c4af529d99062f5c2a08c7c90d321a494e8c049b2f365c96452b584f23f9c16a52a59c62486a778c0111de1365e8f99653212d0fc61f183d707e2365a951d1af1c6f050c098802a93730b1413789b89c6338dc2a0853d1c613efe17e8fbf05f54a862fe82c6a53f180cb63529d8c8a21a294dc9fb015e301294cd13f2502) (q (ReplayFast.packedGroup 6 0x21c316808f02aa16cca98870d09a2180c27e43d9992a0f645ee470fa06239c487f4593a0c639c490c4155821e063c09f81c72ebe0e7c1699757010e18b408c8373095e5a9c0aa87e12f1e109c35b921682ab10b406f8e2727e61c3c3b68593181e0552387ce3d150239aca1f978f0a8e1aac3b9462daeae04fc1e6840b08024e84388870b082e134c36084af094a1814301862d127e1c1c51e8a4514961aec50d46c189ea3e620aacbdf197632dc65a8a4f02a91926507935f1481164e43e86490b2611c42398a268b27164c351d05108ee46f2324cfa904d2290212fc31504bd071e25781c681fb03f47bc4593a6be41d423b922a89cb19d426941c7821e04f4096839f050a09e4169975f038e063c09f859301da023c033802b06e608ec0b680df094a1dec32480a909ca105c0289159109a2a04b5a8e6c8c931dec047899b1c7a26a4735865d0c921a8c34a978f146e1b022c9c4a5021e04fc200841708160e7cbaf81c7027a063c11d82d304f203b403384e5038223ac2c9859d2f5639ca22dd46b05a23f9cbc541c78e1e08ec087828505a60e7cbaf80ed025a04f409f837301be129422d8459008e00642c6858f054a021c3bd8e3d1352551c37e93f31502388ca1f84e5038e1bb429984d122922544188477b93161dea387c23b021e063c076813d027e259420084170dde13940e284a508b2170c2c7870f12b1066e4fc8cb8821f0e6411d947f1f3654440228ab1011e066c26e810f0b662174491419b9266066c0ad815928fe54444cd80ac956351942054a998e5a1c8c7bf4a81981a396a3bdcdff191a318c3bd8623194a3e3c653495fadda29dc15780488b13093c128808f0b1222ca2c0c6b50b011c1e4af870690f7163c2c385ed10f528767ff89d5a8d60a2a4e6cec507d60fa462d47058b461c124c8c99120a5257e4e68a2708da2872383c9d50e0e257c8e647078e0e0c5483c846f24b9298e69788bd1aa528de6b881571be1289e83e90b4943b4714978831524c1273623584770e0e264683b8315214d257e18a926c91834744980831524e1227e92f91c3062a4bba434d26b25fa0c548e547e197e60ef43b647978bb23eca3bdc9cd18c51bce379859e8edb31fc5eb8c7518e631744ec86110bb20894bf847079fd211dc23590528e0b1aac32b46a38d461a52329ccd50ca51b063828ddb1c5a314c6848e1b2ce606ac3604705af3e17646fc8c3119fa36dc6f381ab2eba1b0611297ac8d471b0438285091bb6314c3518d088e0b30c467e86a31b6d1b066e68c431a0a1a8e308944c8d2b380471285091c65197634a850f0a0a197234ac6950fc214f462346959bfa140c710465d985a14f46f746458eda298a2bac76d0aea08a457846438442417a2bac76d14c62e5a196cab31bad092e01084c91dd505dea728694803f0a0c00f411ba1ae0aac8ed40fda1ba021c383401fab760a143b8847f0236007c38687090e76180c81d401f82360a1423f82790ee20b5400f875704961c1444f843130ca4e1c1688f57146251244ac401f85aa106c15a8285085a046c37e847f04f21e5c231877109a6180c30284a1003e1c44385873b0b3e5c9c513862f098e190c16497a522ba011c1d0816d0aea19140bb80fd0cba0b8483a80770ef6222432b922d065a47e232ed1bf237a459cb5e88c08c8b10d441187c30c8a1b6c819865d04b641b44a8906e8cbb41644a8905a8c8b339c01d8a1d22f615de7fb90548aeb27642ba817701fb03f41708a36803f128408d86050c06477c26984dd05aa106c15a86fd050a11fc13c879706e6118c3b8802d2e8e05b41c99559031e065409e954903de185454c8941043a2564054862f11d6011c2bb90dd003e0c467cf9118803f10b421a88190f8a0c445ca8041143a40cc157801f212d0c46188895125a245b22bbc42d13b24a1c2ba8577225628dc08f9039055e42322bbd09b2372047c8fa4575a2be1a8c82d8461ab3645b207ed12b22fa0cb435591bd221e03f484f432da5aa444485091bf013a0aac025829482ef426c91491b9221603f48fa411b8f2e046c54595bb0d81046e25084ad2a8e3ec4142847f04f21e5c1b984630ee210b426e84d3023212dc16a82b50836046c3508395073e3d2c0438e2f09be6194b53845109ee1d045c68177261a050c8f88e37043e0264196904307e244648d5846108690cb6216832d0aea469c958908d217e47aa2bacedd0aea07441e889911a4515d688682af23750cb621a915f103e206c4448765065a4754adf9190865b177c2bb85b90cba45b20bbc42d2f0a0cb40bb8bf3223243a48d58435013a118640c881f10361f1499a88550eca365c28b84610bbe25442ba934b091505de9438d4f077a485c55881771c890ef63228c04865b4374434411b85aa106c26e95471f620a1423f82790f2e1dc408d8393005a390420181e1077a050c48081e3000e47fc717411b88360ad48ef84dd085a128425695471f6211fc1b984630742021c0b695591a92065409e840b0c2a087408d96a708a223ac0e080a919d22edc4af911921d21adc21a803b05ba20643e2832d1b2d046e20591df09a610b425095471f6211fc23193bf12b2046c023966919d22edc4af911921d210d401d8819143a1f1482e92d12129257e4ec92871e3645dca1f43bd95020ef44af4e738d3e28925c6c40b03c6) (ReplayFast.packedGroup 6 0x107c25c827905aa0ad42ab978f10fa27ec50f82af00de290451e90508aaf279c89b44b9883e0c0c558978f1e323a3c60285150bb23a1220fc2392ac90f86558978f1e325a9474743b18bfa530c15281c100b90ace81882b19f720abc73b42a1afba30d211dc04907c21d9a075c285003b02a400e8d09003a02a41cd84b1095e0e541b9807d01d60ef411b95a3279a0b4c0dd83f1088e19244ef40eb89ba02a41cd83951f625a1400e84af0d420b4c07581c9046e0a8413c842d01be164c25c825321d20c4404d88d281d73ec4b429547085a01f406f8ef1009e551413b84b91566094ca1f83b124060c4200ec4dd01520e54075823b01da1c44302860300fa61942ab801d11f908ee05484dd073603ac301860500fa03b40788729002a23f2075c0a9073613741ca840b046e0b4caa380ed12ca052c25781e1094a0ea4201871903923ec4b42875f079a10b4258811906e6037c0758f4b12b2545cc32889d051a1d0404c823b0c921c1c158889f118234c46068fa485633eb420f880d0fae0ac415982e111a602cc83a92550f0201343b08e4c8c9301f41298a631a2a1444ae7423b80fa1d9c32488691f5a5bcc7978ba481d701f45fe823b01d63f0a087cef1021d094e03e911c847701f40c2825318d105ae392864c81530a14054411ba9ca2562054c11b05a605ac252823705424f3425884af00fa02a41d0834f09ba09e41b980df04761c3c5c08cec8e1f19243b9870f2e52328a3b9c07d07c60f5c6c88cef17063cf46c9470f80fa30b4634818518c617643cb86112df6124c654464980fa277c223cb5d16ce08ac696423b885a164c25c80c907621c3ca1f416b85a601f405484dd1de2551408d83a104f20dcc25784b1094a03c40b59785085a083422384d3133a53c43248ab11cd638f42a389bb04761dcc355943e8c9301f406f978f10fa19246718c2113751c3e38782ab209e59ac8d344b98b2627bc9af89e4888f01f467690dd13bd046e05484dd04f2046c11b84a503c205ae03e83a106e6037c25784b101da0874216816906c255a49dd876709723de4bc98cf72f3658e208dc07d01520e8426e82d304f23bc420584012a8a1c2c2238149002a1eacba880ed01e23e8a054c4dd028a137419d84b106620c0c169827901be12bc0788c95085a02a46a7811b242e530c71398a3084d02a626e81330676023c0a388ed071a01f44af816b193202a4aa24c99867612c4bc7887d1932436c15784731f71353e048929f181d35260478e3685434c649e682a0992b01f44618c9482d708740b584f709a534ee69d90bd1ea534ee8a7910103aa4afa68bc71d2c6934260478d0592a63cca67ec6113025339e4ce84da99c7230c664839503de51722c9d1d90b264882613cc27234d30c66db83e9186132beaa38923141d309e8f597752119046e7cb811b076259ac82749cd939a378c1fa8c2698871c44385860314dd12e68dc91692cd6415208dcc4322be046c25c977520c9310e8af811b2eea40e23e8cc351b7637f43e88e0a82d7018c0b54a639886298a64cc39b1c7a32525aec22d04662d7264ac373071a0d2a62ecbe72e4a2f724c3c9870815094e62e8253195131763a98f2e8ef70d843bd4c47a7a605a43bdc77b04390d2e03e8c8d185a5e7c0c281f1069608ac654434b985a5e7c0f8834b1952203c6ab4c4380fa345445e8b5d19c608b480e4c2d9d7232b2608c4b32c49090e65d8c891946090c59c4b1f986a30b42868b1e981b01347214c05ae8232aa5fecc7318fa5dc4311499193222ff460883d118392ff61ee83e91b1d2a06a24954712110f6647a8a8107b2396a37dcf9306e115662ac86fb09812edeaf28cae84d716e41354b95a7aa177a094c129033905660f09156825705640954ab397be32e4632948919452ac65ef8cb9194640346584a718eb208fa52ac73b08bd29162398a3d88e24162075d69917fa03aa51bce0b1b7a0df46bb4a1d8ce6181447b4a1b849a01940154a0f811e29c24cdc711133527862d782d30bc627844f549bf9b725c9470049a99c0a5c946de499b84c2016436b893e932332945f083d3193124fe388870b144a0b347d04933866e2dfa47bc08f11be3d5a1dfc3bf18610b0616080488fc33b8c76d43bfae4a306a086c0a9021a0efc52a42c185820ab453b477b81520efcb2e8f9280fb03bcaac807c8edb1154a7246f3a6761bca1decbf3077918b611d8bdf07ca328a1f7cc0f27b2024211dc3e307de306a0e3c3750706362a0d0c9bf1a2d056e02e828a821f551445940ebb0f65a6483a8991062a1194bde4071806a10f49c48070819f34ec6928d3918ea232c5fb407d821e056c047807d0426033406788eb01d64fd203ec0ef021e08ec9d18973021e08ec0ad807d05a612c425781a1033e04f4316900b27024e8c50e81c68c5b023c2d987cb11ee16267138922838f023c0cf88eb027e402c0e386d313fe2c6c2f485e313d6540c2ca8958838f071c98385891352399c71e8a230bfa389cc5787668b13270c3b643bd877a3afa0e3c87b2d09056e0779761038e043c11d82d30816100420b86ef0e261c442c4819f027a04b4476821d12e6056c53f84d3051607bc2d7855b116611145bc84af10f513f61918fae838f03bc08793a282ab5bb416082ab14ed043e07784b1050a043c0c7813f038e5d5cbaf839f05a6)))) (q (q (ReplayFast.packedGroup 6 0x2fac5eb826d0d261d6cb988a330982424c1758601054e2144b00828a830302ec5f18bdf0a160b4c5578bdd02a254b43cf880f0fbe2fa205dcbe9089a2fac05d8bdf09662abc2538be10c1e08a43488bdd035e0dccc0740bb81762abc5f484ab17c2118c0b68bdd04563f041b990af023b3fcca7240bb80de2fa40b68bdd0ea602ec5ea8611017e0fcca2c826106e65b4485740bb97d22f743a9816d089a2fac114806f12720ad4b9a8bd9215e053ca2c8425301e02ec05e880f10261c74306879f0fea1e3c1ad818106ba038c07c8037023911365f48bdd089a2f7c072c4a717c2183c2e980e4889b14545f485d917ba0e1c88b40c3a6462f5203bc22900de14543a7838730da5162014cbe900522fac0618bdf0c121cd46af8893107a11345578497162a01dcc1d8f7d17c610fca8a4497889a2abc0148beb0c12030c5ef8d5f11261e3c037822912224d9405f88ec889b00a45f580c317be1764304807d162a2f7411583872fe100a62268be701ee00a2220c0c126ca11043c44029889a2f9c393823f092e2c6c1b980290ba22c545f48609155e08a4bf88bdc892f00a42e88b1517d211345f387270c1219e43388bd717da1d14315823f112a2abc5ee8815070220e2014cbe9089a2f9c0618bdf0e4e1cd424b861700522f8224bc4970c362f845f4844d17ce030c5ef87270e6a00a636a8373047e00a224bc7270e6a24dc6b7444d97d21cd42269595092d11362ae844d09f30e7c58a44978aba113458a84970c1201f4557823119aa030c5ef89372bfa2c6c2e885bd2dba19d428186f517c5125e2ae844d162a01f4557860917d2543c2e8839f2bf9030e2f3872701864f845f340c389f2179c0618be100fa125c55745d38452174a2f3cbe909f22c54226860909662abc1148bdd0ba70e1cc0744f997d617ac27c40c38e6a53d406144f997d65ccc5f48beb162a11342598aaf04521cd45c983730c12603c5ee444d97ce1f645f484f90c2e186c5f58727126e174c4838be30a22242c5ef85e7089913e65f585f309f217ac52944f997d22fac2f98991155e174c5f1873d0e5e1cd449b8bd527964e64a0d86c319aa1bd426284f88be726442f947d991822f9a061cbe3091e129c5f387d901862abc03e899116291f665f58be90ba65ccc58a45d38a0e241a072c4b3155d030e460807797c2187c5ea80bf17d2182439a8b1501862f9c11896eb00ee2f7c07294f50f1a2f8c43884498a0a50ca061c61f17aa2fa43048735094e5eec5ef8be30a12357c2ec87d9111a098445087f706e651f45ec80c317b901de58a8be10c3e2f5405f8be90c121cd411896eb17be53d45f1850528662d2c437886b10e2174c42593850f1a22e40738261009600bc03b956b0eea2f6441284492925125e06089ab0a26125c58a49ab9356230458a49ab97ba188c1c1976f17ad125e3a686090e6a14145f19515087e125c41b888b0c1218a45f445f3955e2f845ef851100de17cc3a88be893232fa44838511122f12bc5ef4907845a182416148ed97aa187c5f048c192522f7244fc4af2ad11f9e181889f209e46d48b287e7009628aa44fd15f256616ac61342b190fa5e3c0f882af055a0ac423b917e90f711e4b2f4869967e14ac451485f8eae254c3018ef68fc301f4c4f47d78ede32aa3b9c0511d363c04bfb8f5889cf139c612476f80fa3f946474763807226ca394c08f079a253407a45018ec60bb42d7957f120e1402387d3f916811c1e9458269233d1936945915f233d192679f89d48b9f16bc4f644cd898a245c9b7872d2e05127601c930e867f2bf40578c34821f127430f861b0bf21cf439a824f124628c49a984452a8a26ac1fd83fd0942004400c8021067e043c274857b14c2565443d433f92461c4c26d84cd124628c4a2487110e1617f479b824f1886289453e833f12a635fc010931b2a89133630f83e1894a0b5219fc5f114de133a11dc5d927b50616142818480532f740148aae830b0a0c00f823b030a16cc25a92b50cfe248a11dc01f0475087e3ac821e8477061433f833f008a0b5415a827907360e642d98333067a0dcc18187712e9a181c49195472f96128c774933b1282272cbbb987f07c2133425b823b1c7a306478d8b1f0b2602bc87f433188e60cc22c9caf9156a2a7c576885f15fd107e2298ae886631194852421f883e4dba0c2c18509b907c6bc7887d055e29020c2c39b0732087c19d802d096a0e641cd833b005a0e341b9877104f20b5495a82b50bfa061419881450606155c30281f12ad2134c51c8f4883e30c0cb158c3113f2188c3a88b8f1b7607c46b04331af1e21f41578a4118020fa40a29577164e14549de4185918630b40c28c8d0fc231a425d8ac8843f0cc419d830307320e6c016821f0b9e128c6d4827905aa193415a85930c92155a326c33b066236a41cd839906e609e416a83e10b2704bc0a08feb282d0f861f08ab1087e5e3c2c98e8f04521dba2e7d4d12e8e107e1038ee8843f0e6c1cc833b066200b41b983030ee2107c3ac966d1c4e0ad413c82c929a2128c25c856f0e2a087c10185b50b9e1bbc21f85930c920fbcb158f1b234e4ac495982e130311926bc7887d142e4f6c15785d9148246f423990588b272ac4bc78a1727b626442ec874b0c1e5fc44628ac489731d64302911a883f17f41cd8399067600b41b983030946) (q (ReplayFast.packedGroup 6 0x468c4d986b881cb028c5f58be900d62c542ec80e48303030c0518beb00f62f745f4875300d62c5403e8aaf00520e0c3ee8be1030217642508bde830308bc1c1943710261e3c071880f11421d4ca2c80bd017e4224424827b0e3a18348f491a30ec61ae2061c0a317d62f745f4806b162a01f4557822f0ba2030c5eb83832225030e0358b1500f604fc143819e81472fa45ee802900d62c5403e8aaf0146030c2e8879117aa618c5ec837517ae0a1cbb040c381462fa403d8bdd0ea601ac58a807d155e08bc0148e6f0da62f5c3388375077a2f64c22986310261e3c06140a380d62c5403e8aaf17ba2fa411794371022223c05185d10c4d028e0358b1500fa2abc0148bdd17d21d4ca2c80bd045e50dc409878f10ea038c03d8e6f0da619c44e483bd21024a0c04a827b17be47948ca85d70dfd01ee03d80a317d501ee0358b1500fa2abc5ee8be906e61d4c014807b17ce06bc3ee835b17bd01ee03d806b27c22c52051c06b09f101ee1b9806b162a0b640358b1500fa2abc5ee822f17d250dc408888f00f62f7c2ec862680f71c9403d82cf17cd01ee5ee8be90ea601ac58a807d155e00a403d81af0fba2f8c5ef94f517c100a60148be300d62c5403480a328fe4e9c0c08be7047a25cc5ec868b0ada2fb40cf837300fa2abc5ee822f06ba2facbb08bd70cde14241678bde86bb01ac58a80690146219a0c0c06b162a01a4051819f00520d745f140a380522f8c0358b150302028c5f3835d80f60b661cf8bea859f2fa40358b1500fa2abc5ee84a7045e3f045f0418183022f9c051c4ad014506060358b1500d24e8c09f8bd700522f8c03e8aaf030201ec5f585eb1b5a4eb433884d10a6e0b3a0c0cbdf0a060602051cbdf00d62c5405180f717d5028e0358b150ada2fb409f8bd700522f8c03e8aaf0a12322c5ee407b8a0a0602014cbe901462f7c0148beb00f61a745ec874b00d62c5403e8aaf17ba0df43ef881105b20d6e2508be085b3223ca57407b81462f7c0358b1502be01a403e8aaf26ce54545f0843f1efa20fc40a807b033e0dcc3ef8bdc80f701ac58a9515087e01f455780a317be057c9b38be11efa20fc40a802917d604fc5eb8bdd07061f7a014c0a317be01ac58a815f00fa2abc03d80290d22628421f8bed2a662f845f28be91efa20dc4358d8501ee2f9a051c06b162a057c034807d155e5d845eb80a317d60e7c3488f4f2b2a54cc5f382cf97ba2fcc66a941e8147028c5f4426397ce06be2878180814717640d78be70a1e028a0d7c74b00d62c54034976117ae01f4557856d1e9e2fb41b983930caa2f645ee8689114e1f7a014c06b162a51e43488029126e1d5c2188f710b7613045eb81ef17b2105c5ee8bdb11ea100416c8f7a83032fa4051c0a317d601ac58a807d155e08c4b778871111e21ac2ae8bdd0fe631741c1837d079a2f5c5ec81810c4e2f6c5ee837d17b20dcc20793850ea215340358b1500fa2abc2e885d90d4e2f7c04a82cf17aa18449ca83a710f106060358b15071e4e64275826d17a90396bb78bde814701ac58a807d155e08c4b778877102a1d442ae80a317b22f743f9984506ea0f344b08bd681471d4434980e500d62c5403e8aaf17ba028cc2240e58d2601ac58a83972b29028e5ee806b162a01f45578bed077a1e7453c8bda80d701ac5f3822d01ca2fb43a38be904c62abc0c08beb06b60e5405196ef06ba21dc136881517ba61143ce83cd035e0ef2051c18117d60d6c1ca80a317be01ac5f380e50a0e36b45f18bdd0cf253c41de8cd529650d6e0c08beb00d62f9c0518bdf01ca05b449b8bdd215e22f41ad862286bb01ac5f3822d17d25bbc438888f01ca2fb43a3939317a90d6e2838cd517c6131437a8a3f09c9098e48b80a384c6028c5eb426380d62f9c0728bed0e8e1fe443b88152ac22f72051c06b17ce03945f6874717d21fe443b881517ba124c1b9806b17ce03945f687470ff221dc40a851102da24dc5ee8c5d014642bc1e683d517d61a4c5ed81b389d657fc37b82750e462c141c841af89d62f6a0c0cbdd070e01ac5f385130c45040643881fb289d03960358be701ca144c283851117d62f8c5ef85eb04c503965ee806b17ce188c0b68029126e0e1c857838117d629ec5eb80bb8dd21bac42884e281472f74035985f17cd01ae5ee80a301762f8c035864f00da2fac11580e517aa19e43388bd717da56d4408888f117e2fa2051c0bb17c601ac327806d17d60e0433c8bd680db08ac2868687070e3e1a035c0e517aa02ec5f1815100d62f7c285806d155e08a405f806f01462fac073878b0f3e212ca96818306e60464ac986850c6e13c2051c0bb17c655c45ee406d81ca2f5405d8be302a2028c5f5806d305e20ec5df40a38eb608fa036c4ab17c101ae2598aaf00da17ac0358bea80db03945ea8be900d62fac3ad8f8117b231245ee406b81ca2fa45ea80bb17c624e449a8bdd070e1d2c343850d0c2202fc114841502a21544bcb953f101e204c405879f1096080443c81892b02028c2948101075a01ac03681b281cb2f740c081af01ca2fa20d7c18105a6007c0c08beb0bd61d6c05d8be3035e36b463093ad0d1a1a3c33c8bd917ba08ac20d893717ae272433a867117da0d6cad8829b17b50d6e5eb8bd900523efc4d0859717b506061698bdd083605b4014893703020dcc1c38381215e) (ReplayFast.packedGroup 6 0x9e405382b5003e16cc2d785870b06102c1de978f09a6021c05f83a11e960324c4796a7084e1f22064c95908be14e498d82032b1212d205fc40b077a5e3c77882b5003e0d3c1ca8fdd019225642ab871921d243741888df5062e0cfca1f865512a1021ebc780871896267438c94e508ba1f242518426812f007416a80bf0b6616bc36980990b0e025c302840b077a282c4ec8e5f260e0ca4136810903960a2a04bc097047a02fc2d985af0da602642c3860526de102c1de87251416589c0c040bf8b66607c04b815526de1c9c39186050946007416a81310b6616bc04c818b04f644549b580bf035e25020c5c2d50b16161c145826f059609b416291df09ba051c56f896d0b960d120aac01d05aa16cc2c58203040e055413782c501562b7c26e4155812e08f4103820504061814251801d05aa04c42d985af0132161c145936b017e0b4439a872f09fe14e44ac40bfac0201a418185b30b5e1b4c2c38df50e32134c4ac84b722a602fc617857f1562495c2c9833f13e202bc3a791fc817f3d845218c0b15ca18d4b2080af2212443c235971a812f04c400e8605096a16cc2d786d30132162c2c385852b761d7416a861f2636025c145826f04da0b14a3584d309ba055427a8adf0982070caa94097803a04c425a82d526360374add8605013216cc2d785870b0602fc13d95eb1fce5b440aa82cf2c02025c6fa804303150b3e04482cf146215ec4de42cf9f8a0d1417883c10b950556369840b077a282c0aa42638b66137203dce3d00f506be02184dc82ab05540c0ce5f13b1056e021819c826312b4302813082b309ec7f3415593b20f34204871905ba05540ac80291576315c62d8c9f18a505660ac8b11162657745864159844602bc6698cd9269633820aad0f922420c848664131814e16bc2c58131012a05cc1459005274650140ad413182aa029c2d985af0da6026400e8587005a04c423186d322a60f34205840706061c6416e8eef18162b940fa863528aa28820aac0a7083616cc2d786d3013200742c58155030200b40ac847f0516114416282cb0482102cc0d8d292285056600e85b30b5e1b4c2c3858b0132029c0aa8181005a11eca728085011a056420584dd09a661fc56f829912d9060604a847f051640149d1819f08a2056e162900e82b3101c7e28b4882ab12842d78155012a11fca01828a82ab16cc2d786d3013200742c381310059050615592148263101c38c895881fb537c35a86af23a902f64fe9064814f0b5400ec4af0c0a16bc077801d05160b4c07885b30da6029c03e80990b0e160c25284b131065e1407e8091017a5e342bf89bf077e2774a4489791b6d02f6048828b04c2016416986d3060601f406f80bd076230bc3d98e551dde2cb421340fd8b5e0a2c13080590b661b4c2c1876712aa5e341d88154803b12bc07785b30b5e007420d85af01de456420b80a7013216cc6078ab3300a388a072cfbd0ef6389a053c07d01be02642d985af0b0e160c07680f101de029c26e84d3009e3bc407282d3051609dcaa280fd08161004385871100c2256436094e480c3071437c8061043903f603e80990b66137477880ef01e20394169954501be029c07685af0b0e160c07e86050779046e1f283e3005103f6369807d09ba013c269978f1416276418e93071f262674b348177182212bc2a340998b6616bc2c385850b06026406f807d046e181425284af096203f436986dd014e03b407782d30516620c08d84031f260a8c983924d137638f208dc23703721c6408d80bc81fb16cc36e809901cb01f406f85b3014e036e07780ea817b0b4c0ad40a78b6616bc20c8f831e6e34641d08772813302f414180bd003e18140c285b30b5e162c2c385850b0656ec16a82790132029c25a958f0472505cc1987230e4e51cc06d8ee9041e084c06c9315171a079a06dc3a1058e311c4ac40a784f20b54add92b501ba4c6c09880a70e3206ec29c90e1269e1cb47a598571779029e25184dd09a6256427b80db171a38dcbc782991dba0f6c0f885111fc1026605e827905aa56ec00f8605030a16cc2d7858b0b0e16142c180e5091e4ad425180dd0c3e4c6c053813107423d2ca398099010e137204cc58502620e842d9858b0b0602642018a31053203f40f184dc81fb155444e8a82813316bc2d98f4b0d420a34c1a81c90b0e16142d0956504060f1c4ac8df509be619404c874101fa0504bca921682830c4487491ab0d6e10d44698fad1032207cc22933510aa202c24385170ffe14eca418d9c81fb0dcc07e4131846a3c740ac9564814f0dcc1ca93170eba04c47ee956908be3de44cb800f0036059486e8dab03c6029a098c363098215641e0934f21c1039625a958f0472505cc1987250e460e84a3980e51e1a0d84b568aeb00d503967ee89588187050402240bd8c0a16cc36e80bc817f021407240bd85aa56ec2d985af0da6162c26e8139026224040a180bf051602f4b0080970186039602d8ffa8187505c11c87370e4e3eda05fc901058a09bc95140bd812600b4b5c91ae81470ef4505407b83da34ec014406b8aaa1bea01bc47b28d500a60518beb00f62fa45ee802900d62c5403e8aaf018606045eb813f033e039401b837d17b25dbc4928bdf047a098a01bc753045e50dca2c880f102602fc05e88a10f1e038cbf8914704f61c74306803723d2))) (q (ReplayFast.packedGroup 6 0x174413e85c1069a04642408c011186121477f87e707d20a82242c1f51816189ca22958a890312047338c2f144207d4605898316da07642b144818c6a1c1a237c5fd178a0bf416994c32e1a55cc24042fd85a600742fe82a51e6e039417e80eb00322a24a61824f12462de438884af094a17fc145846f0f5624fa17ec2d3090217f415280210032530c2428f3701ca093c71382fd2616163c075828b10be12bc8104485890218140728485041a08140f580e509021814242816900fa0b4c2fe82a51c4e3bc467344859e6e17f412782d3054a530c7138019004203ac23b8ff489071bbc6fa80210c79120600e892288ef4c2c2cf827505f902a6054828a83a74abc94c90f903a64512237c6ef0e22275c14544098812257c31a44698bfa3cdc51440e581de0392163cf3713d219041648e2681cb2cfc2d985fd049e0394c578f370e121c342ad859f0c820b4c71340e585a617f41638469167e16cc4918f370b12190419980f101c911a623785b312463cdc4f4846888df2cfc2d989231e6e0b242c4864108d30a24145445d9c463a2c1568ef888b7433c8bf82ad287d114e30288df14dd11462fc8620828305048d1444d84560f948ba887e8887293c70187551b7510d656b80af17ed04ee09d9528886316cc303442f871a0d22212c30700f1105622998aa881330bc511813f0cfe0d241a684db07f6577a1fbc6df0a76387a19fc33f0fa1017ea358fe700be116a1f9cb3330450fc64db8ace82cb05941b443df96a62f345c4943d16810f6e7f08b3487974a0493e923f203e49ea1e0c5ad08e620b21ddcb6302450eb63a2875307ed0cbe13a8d5c824b00fc092939d08790a062d991e683731cf43938735174506761f8819d1a66320c1e88d22833b1bf476e83df07d6346a0c8c23502720eb4b11813910ce0eb4109819d00fa06441408b1b306e022409c81b9042608d41dd41b9832207920cec139046a558c1d68139046a1b240ce978904263dbc1d681b900fa1dc42f185b1082e0cbc5bf43ad82720e7c0cf8089027208d41cf819d2f121b4c9d68213075a07941ddc07d07760b521d6c1b930aa0eb21d8c2c505150eb67b783ca874f361c82691991f9e4692083c1071b550e5e845831520e10e567288c1687230734a7b438f8c660c54355898086bb57f476c435b8442089459b400d93b231f40068c78864726149e7431d91fe26142004317866a0daa178c59f11ce0a72137c98b0ada2cf2131c02100220a644a04073a6ae0c8c039881e81e745e49138263245e03cc23482f081e703cc178426384c609bc23d906901e748d407991dd0b5a037cb5a817f04f24832137c0f323ba1294c41426385e203cc8ee847504fa48e2079c0ef20d200cc079920d244e098c3bf882301d2437a131c10f246903ce834831704c6489c019804b01be01d43b087bb0eea1f1403e964906060a14169923904de03ccb26426388c6098c91c85b10d9217b42e0922f08da48d218bcf6501d50bc60779068859f11cc8af426f8b72169c019804b0bbe221c16a877d01be01d2131c4772469092e2d994872e9a291c5454079a1da01e492d410f88e64cda03cc0790f822084074919280f301e48c98f9504de49d42d7810f00fa092c9238263240a093c2fe8fdb094a496cb2489e1263d098e8c990ed04b6496a125c26f050a49d2087d19304c61dc41379275232643b42d78f9505560abc92d920524a617f449187110e16156c1429247050e41fc12585cf021e4a52125c07923c6012c8c985ad08c6092c36d426fa4b609bc238926e84df496c8c996490606010403c91e30b4e10ec40d876504de41fc1419247160e49ba137d1930082169c21d881b0eca208c3bf88190f8a01e48f185b9009604dcb26893d248d098eafd925a80f301e413e927480f301e41629205056a464c2d390ed055612743dc87cd0fc6499a03cc26f00f244f413e9275232609e492387a10f821df447092630b9a51ac231876a80f30b3c8768263232600e413e92750b4e01e415592052cb2585416c8ef1039202cc3c388232b42496a16cc07d05a901e613d907f04f2491cb0a919304fa49d4aba87c10efa5b4c03c42cf84de0c0c13e92752326581c3e0877d04f2491c16a80df302a01e693185cd28d6118c937817f00f109be13d907e84c70274933424b82fe49ba0e1c1d5005106be0d790b5214211c485841af835e11cc23a92fe835f4b8c23b92dc834f29bc52a418b93463aac1c1838116ad0606982824b185105566d181ec8263116c98d40c984e20b42062c26f05a9029e16a809985960a2a04bc1eb036e3522018ccb119462b1c3d88cb8801b2cc4289822d0e9a1574350896b12ce137c343815118fe5c44b468e9f09e64fbcaf984432b3221ac2db85a30c6211bc026803101f620dc42b80970eea1e4c44b807526aa5ffc2a080992c9e246c4158827001a21140d384c3090a519a04cc4b70a9a259c30795272b6631c4a4b8c7b09061204217409781f600c42db88251082182c3da964f098612040628494810f021c0b680a7056a007404b801f030a02642d985af0b0e1684302840b077a13740cb978f04f20e4cb428131062202fc064959b144d04c61de840b2f1e155c63a40c9a1ba0c4487495a110321f1405f85b92ca6305413340bfa3e6459418a91e0810f098c302801d012e061404c804f0506) (q (ReplayFast.packedGroup 6 0x6ce82291291e86208c3e196070606023c85c82ab226a596416285fd0032008413c94c3227e0ca418385b308ee44e20d1d0451cfe208c3e18d8911520c0c40d87650efe20643e284750b4a012c2dc894281d7000c075417b811e1a4c0d941538c5a31d469283e917ed053618c83050636449207ec0fd2be2467a097c0810112261208fc975124102d615095772c962c9a058c9b116ea2eca050c2ab093901d615297c51ac901660408089005501461899640800701d414180b1014201d402c800300a2395c72982150412106c23495bd1cc23a0415596c88163028403a805900060854104841b0a6e0a0c19d8e571cca11a4aea95bd1cc21bf474082ab04bd028603a80590506393a03ac1a3041501c62d294ec80b3014401a800300e2016420c884d00ea02843de8e8b1cba3b047638e9708ea0c54503811f2fd63a6c0b686a115a901d6038884d00b2012c028803500d2000c1308419016211d4add80df00fa04bc03a86a10efe208c14583a106060cec19e87771d9a22ac79340b19e4658649af8f76800701c402c8261000601a414580711e6e000c02c804b00a200d442684290e7a0864206837302f602d40a98e4b1f8e3dcc791809b093a0a543dc87c1056e3c843c28ee901be086cbfe83c1016208840a6839082a73cdc0bd80b500e2000c02c804b00a200d442684290e7a08642068475205638fc7828ef901363ba406f807d00ea402409789e30eea1de415b82b90f8a3c843c191c72c9a054c058889306b60734100417b80e2000c02c804b00a202843de8e8b1d823b1c74b84752c3224c2001cf37000605ec73481a381de56ea0bdc0711e6e000c0bd805100b2105c2068419050658fc7368e571c76398415496570f721efc3e6880703461b8c7278e6501360c341d28293190a0a5c15c83590bea32741d694e08347395c7368f371cc201c44268e5d1ca644ecadd417b9cfa0a0c7d5400380e22134028817b1f8e3dcc79182a900824c3c3dc87c10346208400180e90141000e18c8f7306e601647c8800306a20e942be82e287a32c1c2388ed682f75864038817b016a01441b983d108ba082c1b9872b0e721b5436586b508e2025457e420b80e2082c02c4347868e40a222ec41915810f461b9805904c20d7e077828a82f70dcc20c87bd0d9e02841a28d1900fa550205ac0b508b904be02580350b4a16e423a8b9480e30a140bd805100b2106478082871cae01c4365900b021e11cc3ba8c2f104a1f1423c8f0f134a26541a88efc80e305ec1438e57050a3c0402884190bd60f44038812f16e501c61e885eb02f60a1c72b82851e0201c4782805106be00ec28484170ce61b2c0bf8473170a2e3c1ea8baa8a130c0c3508f272c6216a4317940b08790f46143828520150d7e745817b80e2016420b841902f61ef47638ea101423a5c18a82851d360d141a88d0f1a1a0f44637417b850a05ec0288071050e39b473482af06be1f0441080e882f7014403880b50f9e1b2a05ac2af1c4501c6142828700a201c428485290b5a010498787b90f9a14dc1e685d100b208541048419083611a4add80df016a393c74b8e931d363ab4bfe83510fae1f8c0bd894d190d02d606f85ad00824c3c3e0878526be02d40794529850e014474585092c3214a229bc41708320cd4a8c45299e6e00ec02c8e571df2587c14287811e021d8408786ca8a1301c402882872b76037c2848e570a523c9c38983412ba914a602c804b0b5204bcb1c4509850e56ec06f828500a20854104841b08d214243de8ec71d36143e19096408a1301641558e6118be04be23986ca80e3014402c82150412106c14282871cba14242d6812f055656ec06f84691daa39847ac804b02ea01c2284c059050e395c02582851e023b3478b8e5d2c8a014421482150412106c23495bb1df2037c79087751a7d04be72e8051042a082420d85ad093a1f043c284692b76037c9af80b51ec9009e013801b025e24aa215c5a52af905f6215817c89f301f465b8b3919723cf463244f791861a4466440bb817629ea279c39b0da50b1e38982c68647023c19142f180460bc2087c035021d04c606e8130892f163c24b44f18aea13be2ae864489cb089c321429d8c320a72271c2330aba5e1403e8c0289b7161c7a044cb8836200a261c01112d90bbe12882ee896703bc4da44ab8b3a4722253c4af1fb1125e2c384ca892b287c74744878b663e32242c1bb149652d4a3984a31c121cb4391872f0e6643847ea8e010e8e129425b84c5090a2bec6f9849f046210fc243823509de2e9a243cdf3096e3ffc10e9509174e079c2a584d10d9a381a242c207291e249a241c38d0239120609c895a88df10d463a44098e961d1470542a58442088c1128a9c83e33cdc12781f1040a03443028759095a21741528409050a0d2a204cf370bfa093c396872f0dd23dfc5d08958869718142ff855b10bd0a9606887590c0a07c411e8205003a0a940c282fd87620b52152c2a5003a0b52152cf370bfa093c7b583b10742296413682c906e2120c53e41f1a9a203460438922803b12c4077801d1e6e0394075824f0bfa248c23782d31c4e0bf4a6182f30b3e4f4437788a5054a006418180d11e6e039403e80df095e03c47ab888511aa120420481f10c6a0d2a0f8ce6703e230ba204cc011186134c27b895f08120a841f48e548903) (ReplayFast.packedGroup 6 0x59b411b801d03d606dc0c18289095e0b441408ff101de0cc427c43cb8ce21c4c04787ab0b66180c86a966d0dfa07240f684d10f96550c2a984af02725a7433f801f11ae0f5c98f83ca8aa704e4ab443d787ae0f8c6c88d950a262e0a2a8c2b501ea239a2a7cffd1f12141c2898dd08017002ca70454d80161eb22a2c00b2b65080600582008a87002c39045199b961cfa125c23503ce4edc107824b27c5015e02b9528899b180c2e08584897f28047ab44bb80fa13e47ad88c2882b00748d743d3a54e468418a92448657297c8af89d285eb024caf541ff8dea43520fbc5b1081a167a0ebc5b10bd9028647885b12afe16ac2cf400b801607dcc469335103202840eb894f05ea3b3a0fbc0a103ae002c2a7854d20023b9c0ea854510ca207c4a78f12830716cc386860308ca167a050c1830142134429b85328307060c00580a10aa6153c2a8854d14ea134470e8e1503ee129471585b303fe51e409f93a931325c5c341873508aa11b20ffc0a10b66153c2a68b0909a2154470e93511b0637e42a98e15178201bc25d8e2d0cca62ac20a8455088a333ca948e63055639620fbc54f0a9a060c2a984a11c29060e05085530a9e15440c184a303ee134470693a90e4a4f820fbc18301421344c5f93e08307128c05084d1023207dc0fe818283ef028426885530a9e15445d78e0d1b824d440fb837b1af107de2a9854f1b821c7c0fb980f1c2d07f626687250655060e0eb871f0aa6153c0fb81fd03fe154425684a3096238347078b011bca36fca4b8d9f097e505c9f08c39175a0f4ca268471030512fe2a885530a9e3834a4b8d9f0e3e1c8c3ac875b2822384c7088c3907aa201217acf1f05ea3c4a246c8a30b32005c17641d780163f8c05085511fa2623417a88351dc21f0c2688fd70ae23c2c0eb849c86571c8c195446d8b661c343018709034d075e05082af05563ed459f8f5e80173a9c75e846d03ae3acc2a9854f0aa23a347a18819266a210425e84bf0afa002c2468eae88db150c75b41d783ae3a1c26880a083af3adc7538ebd023202842a785510a9a135431f85d7102e207c42a88650a32145c236854502f21a8437e81d71d3a54c419e8ea28baf3a9c75e854388e23b0c2a18ea68ba73bd4abf4543814216c42a18eae8b5717ec1ad42f5813a154c2a788610bcd096e37e87048143096c17a8087014216a42e98ebd0a87150c4a78e8c8a87153c2a68819103e4cd443298910bbe150a050c0870a9e15347538fe3311a20d441887c310ca150c37e8f0b0b56248c0508f5e84b70bd47578fd12002175c789989510461f0c37e80871246096c7b345e78a9e1534c4545df9d2a1bf449145d78a9e153440e98948ba725f4c4645cf8eb62512236c54f0a9a150a17acf291fda401c764988d266a20ba0c1c06f05ea52a40c140f381360274079446b8fbe5d947be4129845e60fa06bc23500fa1dc4109805501ae04a2125c07d0ee20224040824a86631d9c2358471066111ae2e7846d08d6427a2e7d011259d17367e588ac831301bc114886f10e21e7c3c6818903f60bd22e5c4b72fa9056e0af82350496056c9c04175845202bc0d483dd01c605d40ed4007800e597a2e3c77105aa239c77445c3859a0b522ddc6350b434214572459785561f8a2c9c0c905a910d621a8ad71a4a34f47a38d34819318740644453995a2cdc65584bb190d0896014822504462b12001c00308a50d2e001834a8153000c054435d80060d72140c003050114c600185308b17000c44241a78006069a035c00300d5018600180608b13000c62145858006173a2bfc00314a915ee0018c468aeb000c6a34563800627822adc003127d0436001810c8ab3000c363455780063ce22aac0031f31152e0018f92894f000c253454780062a4229bc003153114a60018a248a47000c79a4521800629ba284c00313e90416001810489d3000c5ad44c1800629fa23bc00313d511a600187e48897000c22543a980060ea2144c0030511001e001800688cb000c39d445d80061cda20dc0030e611066001865e882f000c2f8440d8006171a1e0c0030b850176001805c875b000c2bd43a58006156a1c8c0030a450d6e001852086b3000c260421d8006087219dc1ab11950caea9984c510c50c6e93b927f232a1f3c840431986fa3022186cb450bb22d0a182ccb9015e30ca17ac229296d0b8e17a8d50857311c4b10409f9832027a15bd00300fa4962152c22b1cf5027e014809f176d0a8e16485888543000c15382a31772004401080d509d10a5eb7585d91a2d0a561c397a881b7000c06d42938cd619f42cf425f80062214082424b800608d44e7421b847a238a10cc6912a6508563ab867100061a4406d86d0841716cc12686412fa6167c384870d0a590826001824a802f000c2d786c50d7e178c36b80171521073649984068367260c0d9846d08ca42320d9d2a908e6423a09bc5112e49012e09b90450366000c8a59129217200e402591510b4e023c0e6843b1b0e457c40c82ab06561f1489a85b3153217f449182c70b3e0a2438685b522621cec038914d06f226920e6d14b00964544238914e83670a0c89f4137a252012c8a8914b08ea01a409b8d868347121c218404b850e09f48a590452262012c239914e809744a42d6904500961b6c1428a03227d04de8949045036644c409b81a3227d))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc2d988a30e2616342ca85f905520cdc69581d72d5a0d6c06f80ef094e050498887ae8553264c6aa83ab230203e409283030551049609289990b4a118c0f9c48d0281075e19b925921f503ce26e80511aaa16cc45187130b1a16642fc81f306060cdc33c80f30282075c25782ce81e709fc1d585a51312208c3e188a92302264c07942cf85aa0b441078439039907ce389853703e6135415481ef2da259ea154c7130a6e545a079c0f9024902ce06f80f30165014686c805121f2021c87980a50bee13742eb8819103e222499a848b09120b3c293851d091e094408490f52186192cb3d82a921de0cd424382ff02ee1a74b6883b90ab2620c38884ad1b5a1d72167d0e7128e43c487e85a92b7e296c14382ce8baf43c44a790c280a3430c87990f921e20aa42d6804121de1c4c7d89547087a206499a852721ea13441d5805121ce0cdcb56899d02ee43ec2539296831314440c496cc8b5729a4a5645838e9e1d2c655457d8e9222d43ea445ba87e116c15482af21c915d66668b45159a2cf465d824f19890fce1f984270bb20b72087c10f1e990c2602597c1063e0c248c14105810204122b8c0851c79158e0bc89f6821f208c3bf810e882b2af4916408b8e121052041c08301162612010c02104c60bfa161c1f50586183c058455b89c603fc611454b8bc62872297c373064262ea28cd0f7233e021490882ab0e0d0b3e81a90c321e20b3c87b4397872e41320f1c1e103c60872284d6d518d913363a787491c7112fe75481e68587288416181f4890f0cd4b42440d8a6e1c342068182884b340cc09432186421092236d84119e511a61d2846508fd0ca64e68f1881470ca41a680a313b1110604a93a285930b5413e852a85130b241444439841e2bda1d5d0b722820eac134912687570eac89344158e1a0d62197c07d0ee2160c2c6832e87af5c9c5fc43ab855602148994035807600d4020902e853f027c1de81c11d4a167c14f8d508723331459d838719490d861178229166d0b265b78387192d0a265c58d94836f19c425f41559a4e2e441bb8d62815359b405483730c0619c430281550ee228342f589530bc60e447f782d482ab181430180a90ce20dcc0aa8a0d094a158a0aac0a90ce20dccb36824d04a2023c2978a3307fe0d5c5be86d301ea18441b9824d04a228cc2e885eb0e522dcc1d58912819b1dc43d5925911f502a61b982c901521eac3b884af01de553a054c37305925fbc054966d09e20d8414483cd141214a4304972505865aea054c0a906e60b240668213082903360db801126725d24bf7962905aa08dc066846930b502a61b982c92fde0a241eb82370152129421c836d088205542ca855a888308dc0f080ed043910e61b982c907ae08dc99c9749041a23a2054c23707fa0dbc47d836b042612bc9db80430e26152c81080a887af0dcc16482d524b258a444d88fa8513023c144931903da4ce41b78e37036e568c92c4361afde0b24b36837306c24f44543889e86c30b241b9836107fa0a2498c927286c30dccb60966d09e23b7c50482c9150e3bb4ab4854f07ae1d549908813102220f4b6285191fa50a26144856e82cb09cc0b24097846e025c0f642c986e610e468c42bf942622ec675428f83520a3c15f424f82a208a40378440834f14143114161823e193c4078119109618dcac04085803a0b542fe801d049e0b1416480870c0e2174042828b099a17ac27682c70aea17f40438607049e0b14042828b099a13b41638479094217ac23181f110ba00740b98d5d23f6058409f95590802294472d81a70c9a495c60b8ad9015e0d820d3c9d92a822714533972506fa14146894161858a021414584cd08f2093c3e381730592098c4754085810e17f430382c505924a8400e824f050e0d742438263010a05840408089020a15b40c9846c82c302142fe80870c0e4a84164824f050e0d7424386ef10ba007488a81610eb259b49b78521040602b479681ca82c31bbc2fe8087049e007425a931b00b6069ca9495d6810b0b1416492a1010e17f4303824f050e0d742438263095a024c04a808d010a06f40b091df0dde4a8400e871300ce0b1c9ec82410995121e2fe80870c0e217400e824f1bea2ee40108571095a02542ba85370e1a019c2438521048214222bac02d0e22162420b45719bea00642fe8bb9003a093cb0083ad0ada11b625a931b08da1372266c2c9003a17f41278287315e13340f88ffa8aab48f489082ab23a5154e59d80af1641033e69c80cf03562fda228c5bd094a0b4c22844f999ae5c94655441789a6105c4ac44bb948a1a8a24fc23d12e50f2e484967e86c716a421e436193b22ffc2828bfa81cb01f4199867105a60e841b08363050a0a0c389864104a21c342d9870901ca156425894e5133a01f425789c11c7a0cc425d42a39fce0f8203fcd6b05e1019e38687090e2616cc144835903da019c3208bd30aa24f4416a406785121c4c384870d06b216cc15183cb0e121c3414483590e26023c47781ed2b464c5498c808f00fe12942aa857500ce30da22cc49908b10f2e16a87090e1a0a241ac8713011e23ba144c713262a023c31d870903061cd424f81ed0f561f2caa1966d0ce204e414483cb096a118c00f84f109f2399c0fa8a21317226c44e8897b170d13e631a8c8085131c4c98a83cb0c761cd404787090ce2) (ReplayFast.packedGroup 6 0x515c409887300fa2b2c03b8ccb0206112466e410382be335c08d8cab28ae204c3c7880f0fea040c03e8acb00ee332c15b819f191e01a41ba88bd07565dcc64e80e30322070a0afccd7023631fc1cc8cab28ae204c439810300fa2b2c03b8ccb089233742ee989a8237040c66b807719960f34655811b18fe25840af8cdd06e6069a08dc11b079e0f9c11a8c9d05d2337a0afccab079a040c66b80771996258466e85050c4607940414103827e04e466b811918fe32ac08d802928ae204c3d4975319a201dc665898f020613e42818505197224bc66e410399ae32ac63f811b28ae204c43980292a56337a03bc077168601f4565810319ae60cc01482230ada07f466f8cd1035614fc6558c050e9215f4421864f02321372081c1030c0a01dc5a1815f031213fc081855d00fa263c3019549083e12d20c4c103131e1c9439a86990005040e03b8b4319be040c2a0853b005216ac6684103820632ac60294b28207040c1b981c4820701dc5a18235090101de03b8cd705b601dc66b8103197214446558ed300ee040c65581890332335c4bf8cb8831301dc66b810319721444655875504322b2c0c4806f2ab60af41b98c8f22a631aa10cc0770206335c6558cb90a22188c3b781dd850a44b2081c5eb02061e540ee828308fd077634881030d9a19e463f864f0f2a0dcc4008cdf00ee335c4c7844f121632ac9bb86f519a1040e348880119be01dc66b81030e4652346558cd10a7622f41b98199870239bc63f4077820632acac78cdd095a32e403b84b11595040e014819919be32ac6028219191e0dec0818cd706c651d44068899102620243d4853f0b365f540ee864f096e2daa10cc19919be00a46559475102620240b4835519ba086412d43558332337c0148cab28ea204c4398355070e335c0fe9351123a33421b1c1fd19a1096e9a885cb19a10666014819906c632ac63f86730eae107466b825b128a33441b9901a883b31fc339839b0b9d0d8e66e82db19ae29c42568cab159601dc65c42db99ba5a3443b881530be32aa0e2c8bd195506660cc8cd7005232ac1c0811b117a14f4668825b2d0e33720ccc029044229c42568cab159632e41c0811b083a01bc40983630f1e541a097c67f2519020e655811b18fe285c60283cd06e604bc04196f9191e0df466e86731b59020e1b9898f041a06645a18083274506661c381c4825f32ac0148cb90332080c106812f168655c40e2c37b19ba0b6c647419999565be4647837b06fa2d0c4b08cdc825f32ac3aa807d159608c44c7820d038a334429e8569117a21c41b9878d027e0664034812f01ce02e410e448b94da2762244c5451115121e9d19005093d1166a3a885928d111363388d04887b0cdc546424b8272092a006d2850019071e0e3836e849f0c843d140d78a16093a013c0d72009004e009802685ff165417f43ef8ea613321e9c5c508b10a561158294821b083c08643d18b3a125a197c393065d0ed6ba38a04874b163c26d40238046130a001c60300050e3e1e683ee86f3157432e413b8ee204ea1b1c38108990d6e302858886b3023c25c43159c521a52189c3031cbd0bfe2c384aa85c312ec520410d84060432154c2eb06d10a3eba68940831f251c190818f21a109fe7ae981283bf2524a9581f903be21b2113c3f5044e1504a1c871b2849096e348891e84a316941e84249aa8e248c379424592765c6a0f9d6bb1eda2da41c18bce838f4fc434b8c4a834306846b48d2f06f2377a0d0c1c70341075e62b8387165106565fb83831869063e18590c082fb1d6c2f4835b076900d60c78195043900be01a82e120a200bc86341418282443401c91ba8283010446341258eae254c1ac4057831a015a079c8d9242d02ce9c287ff051d027629783d281371a4c47d4065810a0146028865b00a202cc6aa809b0556484c03287eb114613442f7920f241a03a49ad961c80cb02cc6aa805101360aac90985ad0076625440c933500ca050407985ef0b2a483404e961d0916483c28e967f0a32137c23886ab03ad03cec4a881b0eca207c44482ab0a32021c1c784710d560494303920105ce1c2c38882511e76475a032d20d013a625440f88891032210499a851900ca483cb0e851f10b618c42f784bd240262bc27082510e161c441a5847924150196906933502fa17bc2ca848b091203cc28e848f0c6659fc032920082fb16bcc5786fd0e161c444c683a52e4e4802079c5af241a4cd42d682450852122c24487b50a3a123c2da80f30d4217b423c827d241605f48eb40f38b5a260432b83150dfa48047d880652cf5026e0598d55085201448b891a10492026c8cd85f7010e03cc8ce84d10fd616a4c4a8819103e4cd444484892bd2123c28e81f304fe163c317859d1f62217c12d427f89a2042c8b882492cfe01948c0935d0c661ed42da825b0d4225144ff95bf0e220c0c6bd425b8bda11e413e919902fa458a032c335090e05dcb68806510f507ce28c919b22e2625440c93352bd2147440f88890b5200ec0a080fd08e20494b3f84df03af214c29d8950824b18bc12d8fb081e700ec293933510321fec21e836308c616940f987ea81670eac0288d5501e60aa42d695a110461f0c05985790fd502ce2d683ab0556484cad088230f0e075413f80b303ae480407c831302490aa60798d5500a245c44c9809b09ba)) (q (ReplayFast.packedGroup 6 0x220c309854281b739ac68f40d188b25f5428f94be819f15dc81e403587860f6200fc01f05060a1406d8211006a12d406892b4806b084406d84b5006a02fe98d83e0806b084406d84b5256a09e410880db096a126c24c860301ca18140c2837310ba00bc21681b103ca07fc1c98139006a043451881f302a602fc87480ce817f054c3b8846f083e256418890dd017e18bc214843b04de0c54123881913e2182c09041f3835e5e3c43e82e1064e0abc0f941ff81b608440c284b5093206c40f28771074207fc3d5852883ff084406d84b501ca061424c81b103ca0e8413c885d0936180c2b781ff26320dc41048281a69e134a104c1b10422036c25a80e504f2061424c81e50742180c24d885d03fe0b54302877104c60bfc22284571c6d07fe1d082a104820bfc2bd895883cb180c3b8804f024a1bbc15041b181b6084425a84dd01cb036c0c287710362082206dc0db050607fc338801d03fe039429b8713078a0a04257821100fa19fc1ec808f0c061c3403d85b3094a5e141b983a105a629f467686092f2201240f241ff80f616cc14084af003a08443af95471f620824303830307360e3419e833326761d7404f8547242e1a7c0ff82c387e6116c3294281850203bc0758209067a5f2a140c06701b5084625882110ee214dc14087590c060614338856d20760e8434d864705a90a061088185041101c62dc8070843f20ccaf3978e84230b0c14080872572087c167856d04210b3e161808709ba134c251801f0ee2551c49185c7041e081c10997772b4a0f2a10fd589040e0a0c10f42c38ee216542c38fb10ada084414288fc8503061425187710502021c26e82c30816180c2b6821110a22b4a161c01f2b1e08e4b36983303c20e84aa383a929c90a060c28771010e256438c8a810376100210fc1f11dd10846302821f0e1659b43b8828304f20b540f882110e6a15440c283a1074a1002108c6030c0a1dc43ac8a7d0421087eba3828303e2087a108c185074107de50b8c13181e0a5c9ed404f8ee2013c142844c83cb26fc0909810809f59b4338877103be3d5c1ff804f1ff60b520efc6eb0dd2214450041d3827207920d8d29309321032050cb37152a1ec459d407b8142005c2f284af0ee201ec38981b90b62248c13e82ce80f7028414280170bca12bc3b8847908fa17ac2568463060616c4bb7867f2f9601ec491833909a2051c37884fb03625a7431c41b19c7a01447358211056501ee05084af002e0a142d884ad0cfe10c4491807b08fa12840f685eb0ba206c403b80292d3a13940e9904729ca1bd40bf870f0ca628ec59d41b18ba201440d881df02fe0aca0efd3b303be02bc2a98b2b164e2ca472386f5164906c652e81b11556077ea778aad154e089c54941b183622ca45e881df179106c60d88b27179a2ec42728b2283632dc40d88b250dea1da2050c017050207dcaa3957f0cce02820fbc48d011d005e0fb848d002d0af609c8866802f07dc14080170ba50a061408713002f023c00b41f78bd612bc54582d50ee223bc2f584af15161c343b885e50c0607da15bc1ef269e5b4478841df8a82077a12dc22b109e3ac20fcc753045e02bcac583e91f163a44409806903f21ea40ed8119033d09366a281b10f1a1ad44388eba847f36ec1f68c34843322bc3f495a922a907ee4bb896f06f624120f9cc7313b231f43ed8c74803f12bc00f41cba22a54a429881ca83af075c61241c59f8a0bea0e1c2cd2bf1069e03e82c2831714640288cc8809f013c252818a809f013c1fe87570e1611944a2845f05aa066600c8df500bd013e3b887570e1611944a2804f2bd656549d18735082e1b4c2d78908809f1d5c3858465128a117c02784dc831706640d381c300b6062ca9484dc83174d34af385c90a52062a0e1d8832b8e0a2a0d3c07d0ada12d20ccc6d30eae2514c53418b833219c40af818a83333fcc03e856f2b2a346403e851914e255a44dd84a503163fcc1d9831283171c3433d86690e261c2404785588313579cc41828a82bf01f4392823f0006146427b801d00a1046e70383871b71000e03e8725000608fcab4815f0ade0f3408d81f50312492c719418980fa06241c397251791062651787aa82f701f45aa8cf5070e342a08dc11b02be15bc0bd807d03120b4c15f41898ade03d42ab417b823601f40548725047e5e14001956909d205ec2ab824d06bd05ee4bc8a2082371c9408d415f8e4a19fc08dc07d000608fcab480a903e65e1450482d312f2062a063c07d1a31000e34c869d00fa1cd439280c70005040e03e8a8e81071b4c4ec40779956040c66b807701ce24a45a1407799ba01dc66580e71686040c66b85071956020c27c8623079a0dcc054838106f6337c63f8c8f07aa05ec64e40838206335c655875500ee332c0738b430a0e05440148f6918fe020c2a08cdf0f4a285c27c4083995601dc66580e71686141c9f380831179040e08184ad1971040e0738b4300ee332c25884a31596035c66140e780fa2b2c03b8ccb020660cc2b6802919be088c08d8cdd0e8632ac602984510261e3c0af81fb02ae039c64780690726121a0afc07d1596040c2b68cdf023633743a19833180a32acc22880f109601dc66584ad094632e4c178cc2823703dc081c11b19ae01f45658077199632aca2b881310e6040c224839f19b9040e66b811b1956) (q (ReplayFast.packedGroup 6 0x3bc00f828b04e6017400e84af000601f400684a51fe6025c1de8049072a1b4c783400d81de007c145827500ba12bc00184b100fa06dc006801f010e134c30183d6801b05a41b295690ae2003202ec0ef003e0a2cb71805d04e602cc3898060816703c4076801d00062594205820d235e23a2030c0ef003e0a2c02e827301e20b4cb7180ed003a000c38880b3043a0184022831c81670d9c252899a80c308340f0840100c20edc9ae836d0e6a105a02ec0ef003e0a2c07882d30006017438980b280bb551c4c3840b03c20172059c0ef003e0a2c07882d3000601f4388870b189e1304007810709b902463348fb08007007425780df00fa12c4bc2809105a6007c0018077016602d41238ed112f2142205ac07d09620244257801f0166099405d86730a3227fc0fd81248167230c27b88288007007c16984af01be01f42589785012203bc02880d10166300408180b507d2000c09b8cfd0a461744bc789dc8167007c02880d105a612bc06f807d09625e1404880b3019603ac0fa86e5142d03aeb77897910e20afc4ee888f0dca08ec31340cb94421b9460940b3803e014406882d3095e037c03e84b12f0a024406580eb0166048c4bc96df13b9048e85185d91bb503ae258807d2e4a428c0758cfd2dc903ae03e80ea8197007c02880d101be01f4258978501965c9409b80eb9c660e1c5e440cb803e014406882d30122037c258807d01d602ce0bd8c2503ea37646ef8b990dca5a346c9886b0166032c2528dc481d7007c02880d105a6037c03e84b12f0a02443138893111621cc9c296ef144233cc3728d912d2a12946e140d18122007c16984af01be01f4258978504ca02ec3ab867301a220a44a289ff0ba215bc1e680eb02460794313889306ea21ccb7784a5123107965178124824712c4b9281370fc103ae0488673105215bc1e680d10ba21d5c4a28265017612bc06f807d09625e1409180eb026e28b4b5f8503177504debf2862681d71d5c4a2837b1192039205dc5670175034664980918962037c03e978501222b6c07580771c6a31446ec89b9102620240688e2b10161ffc38c8da72b060b4c68340eb894a12bc25880df01222b6c03e978501d6308c6ee8db71b862e5c3a2860f0c52224c44a883d05a608cc67982ff01962efc1308dcd1922359c2a681ab0e32374a075c4b105a60c9a048c0df00fa12c4bc280eb03ca12bc252809103e600a41f586bb2e4a2c842888c2a812308b411b8a1f07d2024409b8c3e846f1aecb928bb50a2237b2116cb47197a04dc66341f38a820fb413f41e580fa07cc2589785095e12940f2822d044e36f409b8dc8845b328c09b8ca483cb307460d81378a2262e2075c0df00ee08b4231813701d614440f284e7184a0fd438c8354845b037c11684af1b7108b603b807d095e38240f28ba6826f01f412f8bd1026e37820f2c3eb2e4a52cc2888541186503ae258807d092a2ca45e494991731037e06f80ef2f960cf407540df846e01f41c980a90736129425782d303ca037c03b8233045a319c28883a920e508ce258807d06220e8419940df85a6079403e83930152021c3039821096208dc1cd83a5094a037c188822b07420c9c9908d071b4e196471540df81de0b4c0f28393003a072406f823306be05fc288903f213a2dec3d7435f85a60794116835e84670b4c0f2822d04660d7e03e83930152021c3039821046e004c25284b1028a5f2c36e83b3015a255c0d3423385a6079403e83930152021c3039821094a12bc25885110a0e144c7d68df706f60ecc08e8d7483cb08dc03e839301520e6c0f2839f04660d7a1d9c1451f090ea6258807d095e12947f98e88874b1b9c18887490ea638d21d0d0ab07d6326a188c3111bb10d7e03e8fe129660b4c1af8b98873f12c403e8bc9179a2e5c5c482d330562d4a1cdc3f9279908ce03e8393015208cc5e8853b178605147b1423380fa08dc1c980a903ca0e6c1198b4d173a50f43f68b82846701f41198cfd0d7612945a8439b879a4f347f041e5846e12c403e8077166e2d041698233165e079467e4393803a08dc25880ef00fa014428c84af031613dc4aa81450cf213ccab1901503ba40b41a4438d92d202aa1bad78506ea0efa012c02500a23b6a1bac893112a21cc40a96ef28c236da1b8c5e30da50d8e6f589a71b610d7e5a68b9d287a2e0a1aac07d2e1637841fb8dd486670c44193822b07bd0c9e67e8424862332a46ee8cf3287a364217fc46d1b850ba628a879709250b6e3a9858319590b3e630869300f6564a080c06f02010a8609c80a8852f15444a0426f8b7e16f4294954684bf01dc62c83e91bc1096e8c88467230d091e6168edb052e32a4a1b8797185907e62028ce91065065e03e8d1900060daa093c5a71c92049a00dc07d0ee2003c00c801b0102401446d419380fa30d457e8dbb1c0e07e465d418d810206340c98043032e01f413d82d5048e534425a424780fa1dc406e825f1fcd08468c6830b239d08261048bf5162e0dec5f8420984122c741ba8b1884130e041bb8c0683ff5ebc5cd41f3973a2cdc1138b1c83cb0f349e683da83634654b209276830b0304307937d28d9039658d89ff024901363cf884b1142096ca3b804d01c9040611887f90202240a086c7170c4903963a4840f30d25bc403686870b46590c2db865111021d9441287b50d7a) (ReplayFast.packedGroup 6 0x3c0c1b9809109d636bc05d80d106c637d47f340d181a21ec484c40d18c1e36ec6d98d8d238e1a1c24440cb971e2a7c5d387b1173d031e15a801101ea0dcc0489731018e0bac6fa80cb2c52424c10685510952181420340cb8e6a555410784a90f56101a063c26d06d60da42178735041a084c340867f095255545a78fda80230dcc04880f5004e02a405a82d304da5804008977905150046048826d06e6004414892b706e6021205bd4d1315d02d6136829102ba589c11e8735016a00442c592b6816b589c39a826d02ba0aa41488059016e2862054c09104da0dcc783962727e21cd434b802104363a62013c09106e61574221802704da454c0548f0700fa4fc416b8ee50156054c0c980b51fce0a3406397250706085a063d77b1b72306c4f883af28a6363438c8db4816b10d41c18aed1b7227c41268db0815702a40488f0706e6057409c9368815302441b9915304da157416980ab09de55a46d780b5015202ec4d480c70196108c4df98b91b61032e2ae956909de110c98d843f0ad65c946cd886f171e59446d940c787f213aa05dc3cd09d6313205ac09104da0dcc05a83cd13b502d62ae809105a60dcc8a9956904da02ec27583fb016902ee6d7855d2ad2110c277855d0ad65c941df886d10e22bb45c78d8d0f4e1e340ba40ab812209b41b9855d02ba589c15487350166286405580b7854e0bb414540b5ae4a0efc4df80c7135102ae04896270e6a0dcc2ae80b314e60b4c8a9801901561642059c373012209b414896270e6a0b4c8a98089084218542c840278aba110c07a809106e633fc4ee8cf11a0201f41c18ad119ca02d4c229725102202cc35a888f26a204743b68027021a12dc2628bef1d6a33ea05ac3cd11e633c45f783e918c902ce67c8d00815751ac22f85c928f9024605d8a37185e02cc04897e3185e01f44e380b7135a02ac11f87b1094637aa055c091185e01f44e380b501563b8a05bc091298e0c6411f9499186902466dc8c2f00fa271c05d8a37016e024460d80c71b6e36ec77180ab1646128c6d840c7844e328a05dcc2f144619fcc0f40b7816630ba05ac37d016a3b8c1e68a2307d223cc60440b58e9e01f44e3822f14464c84409878f01c601a4bb040b386e6092a055c9f1015e0c6204bc5b30e262cfcaa381cc8123088c1178c1a80e741ac2fe8fda807357ec12b88af0072443a038c6ed082d009e013815a80bb169c6c040499b9235f41bd8bb4807740d483082ab209900ae380871b30263692012d4872a2d0056184814d07560c9418791808017002c8c8807b00f2002c8c89185003e4604143904b231a043c13e9160801746142d2801f0016181430186fd2302430401287110e261c2c03c86ad00e66254892881f10360a8444487650ae6195c181862f0c62462c085802b0b3e00543b8807d029100ae2e884650a5a096c4729160804b430400f800b231e1814301918123060764012806700520ab402e4025811e174403c8345260e28347d7400b807600acaa38fb1001601e42d1801f23021ab4001808b230a463c8c490c122de56842fb8819103e4cd442a961d2c1e57a48c5848f0a3a009425a967f0aba137c28b918c8077002c03c801f23021744024402ba30a463c00580790ba2007c8c08049001601e400f918108c6168c7d890c1007610ec40d876511ca4584411878710324cd4aa3875f0d5a17448c484ad00e2462c085808b22de57a405b851d230659fc369935d05ba501413b81e1028600ac21c80aa8117007c04240718016462403c85a308c6430401d843b10324cd400f852700bb02148b74049a24a0d2436984fc801716cc00f9181230a463c8c490c10b4a00ec00584631f6210ec4918819103e45bc99a88552bd2149c28e918b09a244940ea918d0d6a05e428d9027030d002e0058003096a123c8c290c1007616948c485b3124645bc358960e80174614860803b0b4a46248c785b30ba23bec00f91810aba12b4251892322de551c012843b1032208c40f93350efe2194b0795e90a4e14948c584d1224a07542a48189230e2384248904b001609ec8b0400b885601c43a286a7001500962e8847504b6579c825401d8352080200bd01708e60e5a006d5690a31001e46182468007009400684af000e000c8fb82152b8d000e00380250c06129400f8003001a005c8ef84d309ba16bc00e84af096201f40c5899d05422fe4bc281490776069c00a80e4800f12940128003001a005c8ef84d3095e114410682050426001ca24827d0092133c225875720410126001800d002e007c01284d3003a12bc258807d02ee0854263819730ee13a428c805111a24122012c4af001a0b4c00180170b5e007400f84b101de3ec4aa3875f09ba134c012820d30ae0e341e5889d03ba0ef420583130366094a012c4af001a16bc0778fb1094a000c00b827d01e203b416985d1003a007c258807d135e2594189808b04a6111c0d8921703662df4c5381372d4e0742006c0f101da0074257801f000612c4077807d05a60a2c02e800d2bf2012404581b7018e0194461802481173ec40ce83bd1a962452024c04900c32dcc1ca400d80ba03bc00f828b2dc612bc13a800d0b6602442cf85f900c206dc0af808a80c303bc00f96e3051609d4006805d04e6025c29b801d095e000c25883bd094a087c06d84270a66295c2688044801b)))) (q (q (ReplayFast.packedGroup 6 0x1dc200ec411003900565cd8dc701ae3742000c00109a2000c0698283002a118c5088471142a015c1839709006d00561418303008616cc00a927d24ee47947a18819103614dc4128765132a0b9c93c86a100b62a2c940870d08ca00e491f864117a61114191403990b649ea00ac5b300861ad41838015008200e412891e08073010c04787cb0c822f4c08496d11e86206c3b293c90b6a27cc17a859f00b6070417140158b66169c04792ab23d649249cb87cb0c822f4c440834f0f8a243413592a9008e261465785370305000613d80150086034c001801f0002118c5088471142a015c02d91eb0d6a5c24af180850f9605b43f78039068e4922000cb770b4e1ad49b091eb272e5fac44080010f8a09ac1a78351006f1f2c924401581a6469c8b2801f08e216e48ca86b504cd0016069804f009600dc1418005232a469c01f825104f64592002c04b050618fc06985a7007a005493b86b502f20c7c3d0838b0f721f043df87cd0f321ff41c4834f04f647ac2dc902900ba492408a83010746021487f87ef24324f1ca448004802b034c238827b22be0c0c00a8085056d00de02782830096013c069809101f602cc35a8179016a469c2d2803f04a24594238843b103e21549e1851b2352137c01b40b58b4e158a059d195009649dc0698a151e86208c3e1803d0bb601949874091a55646b400f82b924f9013e846904f009e022c159404f8122034c02787c1104203a481b40ab80060bf2048d08d00f6425c82782850a1e4202036c2b500d7000c16a404f8b4e55d424e9036809b36e40268e0100da5064407879f0166000c055804f1c0e01ac03482d50506092c5d3800d2ade454c6b9406d8166000c055804f039202446dc406b80062bec0268e011b721d540368dfb00d636e405a83cd2f9634f41f18076816b02cc001804f016a01344df40b5809a5aa4aac8ba681670134700806d1bf6382429d8db91f9232e2055c00315f601347008db90eaa01b46fd806b98665a7c0d5825500ed01362588afb016a01346198db92f02128c6f480c11d2201da026c0b3016a381c6dc9833174e08acbcc8eb110261e3c0269365094637a2026c0b51c0e36e4b368e0930662e9cbcc822b1d62204c0368dfb0dbe08e4bc0840f009a05c42518de9018204a410080ab034a05140f58d3d079a195409a404d894660cc5d38a4d149202d47038db92cda3824bcc804d1be6505c392822b1d62204c41e82392f02103c5258de90f6e030409480e7023e052c0a795a51ae610fcc418483293601ac21c8cfe809b08ac0268eb0816b563c0368dfb01ee2e9c6dc80b51c1203b40758de8816b292c338801f01c901b605a80b3094637a406080ef00da38246dc8e7501e101b607a80ef016a07f46f986ed0ada04bc448815300d903d605a81fd1be6292c1e680f51c121bb42b6806d0ce2007c58d812480db2e9c0a88db91c0e5e64bc0850d00da058414a40f5879a02cc07780b5094637a40608db901e31d24182948a81df02cc05a81fd1be659b4c19958f1c12356c1e68e070e862e9c1148a49149a36e4bcc9845009b203c40a804c816b36e405a80ef1c120fac03b40ef816a0f3470086ed1122381c4948ba705ca066a05ace012e4a03bc704965b098a37cc18a8507016a2e9a077c0ef0166380411887552642204c439952b090a30ca077d3b9016503b661982210a7e06ac3a483ed28ea000c4098afb0f1e0304421936502de1fc2075c22b0e921bf473a9321102630cc439952b09463802073c11902de02aa071c4a30b21038600f828a80fb01ec145402780fa0b5415a802681bf016478340db98462adc628822f026d034e88292b1236616b4069849d0f8220848d985ad2b424412041c3451416020a069c01f010a116a04dc09b1ea9034666285131675031e0a2834d06920fe421e40bb811208f408240b580fa1dc457d8e01046202d469e80bb186606440278139046a366468e8e09296614ecbc48dfb1ae6034cad88df2817738040e483e529661504b4f8e090dda1d5c302801f0696180c1ae40b580fa1dc41ce83b3186602d470094b30a82382433980e4816b0fa407340b380062bea055c0e103ce0694100409180b23c1c0ca98331d3202ac16c405980060b54008c059050e0164176809104da0ad40138373002202cc85180bb01a202d40638735062d02ee048826d06e60164176801101660ad401390a301ea0bac275816515be031a05ac2b5004e0dcc048805905da004405990a304da0a9c0689555018e084c73c40b384da0574b138a7305521cd41539554802302441b9805905a6454c15a801900223cfc7fd4059812209b41b9828b06e6024405d80db04da0a4415a802701ea02cc02c90a3018e13ac15380b481670b4c15a9601002202ca06dc26d05220b4c1458057008658a415486150e6a55541538bb9075a580205dc09106e609b414882d30c320a7405d828b00ae010c1548df5128102ee048826d06e60a2c048826d053a0dcc14882b5004e03d402c90a3018e02ec375812e816b0dcc04882b501ea02d406d80c7017619fcb7e40db84da0a44169828b2a52010c919933881a30dcc04882b5002209b4176807b054e0d142d782ee817702441368373018e13ac15a801101ea02d416991531e0636bc06880bb17522e3c54f8ba7170a08bc2e686e10d5a1c02068c11b0812) (q (ReplayFast.packedGroup 6 0x3f40b8800d002e04b491d84dd1a3206844e18139031a1764157840b01a5005e13d8009800a0ad4000801f0da60034216828b076209b400481af05c200bc43e801713b209743dc87cd004e270c68c82b1004a067a013c51920261aac2cb9214802f0c8400b824e8013007c145826100021b4c006804d14460024983930909ba00940288242804b4e8c09c88b280131b4c51189d91a4a0494688822f286e203c3fa957b16be4e8c0cf8139071e22cc5054005800a11fc250801f010e0004369800d07620a2c051940303860024983802d010611040e98034801307340124005803e02142568001003e1b4c006808708f60254046827b032a346428c80511e8a3c5414b40018b66003400f800900ce1c4c013860300f6075402483d900c201a404a827b032e346428c919500020012030c009004e180c384870d08d2061a024c5b30012009c301806b0e121c4c386800d27e60f1c14c82c7037a04140498468804f0024389800d0e121c3403385b3003e180c0f381d500920f64030806b004e20cc23282230c3e087a013c06b01be009c01b406180121c24386801f03ce1c4c033800d00920f640698a15182e021400f87131ca10126301801f27e65b1c1e3820329a205c41d84009951601ec03580610b66248c00f95fd275a01f4006860712e2545c0ce809b08c60294024808d04f6060c4a080b9041e081ca918539072a0d5c5be8009041203cc3a88cd5125a0cb2024c0610b66248caa3809b014a069c231801f275a0034a8b8971033a181cafe807d0c9e11fc250843f243a1e5437a8741072a2df400488c502aa00ac02440a5803e02fa04dc01f275a00342d989232a2e25c40ce80d30c0e17bc03086a100fa05c4bc7809b27460af429c842701e5026e0b8804f003e08845b9927b240e029493b8f251cfe16e440c91e5266a5a44c4140618b66248c00f93ad00fa0034256958f01ee28d44e4897100d60ef402f81f900c101f6006801f151607945194021803e05c4abf828a801b003401097a103de134a010c00d21f6042400681ef09b10036006801f03ca01ac01080a9012a05cc9d1947d02ba42a41978087038e1a5c0538445141d008603581e5003e16cc320807d0aa2023401081a3019a026a054c01f03ca5b440358dad005a029c0548fb108060ee426e814312b2054c0f19503029102a61fe8280814f100420582f70dde181430181750e22191c082400d801a007c0538c6102225344301817501520814105836e8223003400f80a718c25f4c054c01f094604747e640a7803e0b3cae3817700f63f32006c00d02e201ec051c01f03ca0a2a006c01f001a1b4c1b88b1b0b5e09f40e4816f1246028c38182130449028e006801f06e207247d881ef01510036045801f02e2028c053931700d607948a9828b001a55a42749268814f028c03580a70b5e09f4274974505a20be40f440a783de028c0b8801f051608040538d211f6202a6b4284d6814f546417d841b1f621c440f640a38146192c26940a3814e007c0b8806b0152551cabf828b01460794b4240a9803e181408885510ade424a053c01f02e25ab4274828b014e10040f2840b040202a43778711039a0dfa11fd10b1a9a46e211dc0dd00d5060e035827b0a5505c613d813d803e04d404282a2825b296c62a8a8481c748c42c093010d5e4bea05fc173012a04f40968d590516286c23f408f8cc61c240c180be801305c4004838106ee023a001c61f01ba000a025c22f0095000e00180e281b7000c06d40a98006164a01bc0370151025e01b8096817700dc05d40cb8006032a08bc037022d00260018008830300dc0c040a18006028211bc003067d077e01b81de8397000c0e541a3806e068a11ac037052508ce001857482fb00dc0be4231806e0922116c0030ab508a601b84be844f00dc21c422580060b22111c037081908860018ffa843b00dc14f40cd8006033210dc0030b21085e0018224842b000c2d0420d800616ea100c0030b85060e01b818280eb000c03a41fb806e3aa20f9c037043507ae01b84ec83cf00dc1a541e580064962039c03700e504ee001813a83c3000ca9441d980060fc20eac03706b9029e00180a683a300dc50640c580060312018c0030061073601b835a839300dc42f41c1806e16120dbc037076906ae01b8952834f000c27841a5806e15620cdc0370fa5065e01b8fda832b00dc835402d800600b20c9c03721a9064601b8ade8317000c4f841898006419a0c3c037207505ee01b852082f300dc6944175806e1eaa0b8c00314d505be01b847682d3000c4db4165806e19da0b0c03708b903fe00180fe82bf00dc428415b806e22da0a9c0371201054601b88f8829f000cbe2414d80062b920a5c03711d5052601b88dc826b000c25a412f80060902094c003155104960018ad68247000c56e411f80062a5a08dc003157d04560018a94821f000c562410d80062b32085c0031585041e0018a9a820b00dc2cf410380062c0a07dc003154103d60018aee81e3000c55640ef80062bfa076c003153d03ae0018ae281d3000c56340e780062c3a072c00315e5035e0018aa6816b000c55140b380062aaa048c0031625023e0018ae080bb000c55c405b80062a4a02bc0031575012e0018ab6808f000c54e404380062bc2020c00315e900fe0018b0a8073000c55240378006) (ReplayFast.packedGroup 6 0x551c00e800104fa39bc03580c50eba000c2a384f509a6135421b819106720b0c10e80f2803b01ac043801d01160084000814509a9008600580050c0e000436e822700f6060c8d7847f018613d40c0401d811600040028171003a0b341658135043646bc22a81fb276e07b40f280c31436008419b84c9022d0086000801f018d00760b8800b003e00740dc828a803b0004168820f040e036406a822880170074002801f0dde180c30280011162064c035800b0e16310200ec0010c060014302819300d6002c00e8711006e007438880010c060014302819300d6002c458801f005204cc0a3813f028a18540978035098e0414010803f15cd00d60148001028a04fc097806b0266051c30a801d0e221d5c30180050c0a064c00588b1003e00d42c780210a0200fe1a281670995008603582710042001201ac7270002180c0028605032601ac0058105038205ac1798171003e069c38887570002180c002860511620c0c01a81f7036100d606f820d181618d414483dd13dd00a600e801f0e22000430180050c0a064c035800b0699008651c8134803b000430180050c0a064c035800b02f61c54000806b0c0a1544002801d066a5cda00ec0010cda001200dc01b03e9002e38687090c8e08d2003c00700ed0016000806b000a04d40458130800b001400f82ba801346ec96f96e925990016002801f0eba00240058fb12a8e01ec2d985370aa2248c2a3869f04da0a44aaa807f01260262004c009000a551c010400b800a1d7400f8fb12a8e022c00e80290e5a1cd434f82d1052203540054029810e151a00ec0052a8e09ec13e80c5277d002eaa38fb1003e024c14585af315e06e42a382251432250434f820f005a030c69b400580161c2c388800500020fec03580dd0c3e128410d81990afd002e002800b04761814301801f011e074447b97470b82178410d400b800a002c0b8806b0006017cae3801f0155002e2508005800a0004bb78134800b007c301860500020014005800d005a04d200dc14d14420834a9c80b0801b19fc000400b8ce6152c0e840058002002c00f83cd07f60ffc0068c93000a006c03b801d1baa377c0728dd91b9e364c612853d0a0a159200ec00b00c24c844098873003a00fc62b88cd18890076990881310e6002c01f8c50800b03fc002401b879a00041ff801f001a324c00d800b005200d400e80f5183a370429e9454803b002cc5c860f0a9e0074a1c40359bb6308c6e180430e96183c06094fa80530f3400083ff003e0034649801b00161d4ca2f8813101620443d487ff111e00a4a57800107fe0fec1e6801f187636840818e15035202bc9b881db05ae252a014c6bb0002002cb9294b30ed20076bb783788037002c014821705b6006cc09945f0c1e204c65f88471981006e6548ca7194a32b428298b8801b1c4c00083ff079a1814301801f0ba200d4006801b009201dc00e976f2d3901261e6800107fe174400f86030e26181401a800d00d609bc082973100160124025801b00c24c844098873001600fc62b80db00ba1124622403f80ce00fc2b480e680cf02bc74880c11c2e0cec70c40618e9e1d54719404b9baa377c0728dc51bb2373c6b48a65184901261e6800107fe174400d801f0c061c4c3028035001a007409b976f0a9d00763018605000201ac13781052e6217441ff83fb079a189c09b889310e65bbc6118dc31b2237346b380430182055c00e40358e161c4400f81e6803703fc27180da8017002c00d8001006a00de00f976f1b5a00b201ac00b003600d4aa3807b0a6e056ca8181bf01264efca0280e0806b000433f86ed1eae5dbc016401b8036180c302944910ba083c03580c907a2041200dc001003e022c00d982128e610c4035872d0e5e424c063401b8e32101a006c5eb03a1002e01b806b02e2007c1458009a8d60882002c4e3009608b2000c04908c600d40028001001a007c250847d08f209f40428dad00c21374004809d031e006c03c855f0016405c1cb80510f9e0e9c03b80d12d3a458c26f807c80170c8480c800b02fe0c2c0334079803e021423e807919b22f2c650805080f3007c042847d04fa11e4231807900a244bc78a865503d6180c66d407d918a3dd43fd4079864240641c286af00cf11848df4061803e0124002847d000236b401a808504fa11e425089d900c201f402886b300ce048c6a98d430c1e0304a7e8bff2ab2235c0ee848a80cf00040248035003e0214002847d08f209f46d6806100fa276402886af0aaa003403c86b30d5212842e885130ac2019c46b811f16d22d840ee96a7030a183c0608b5916ca104c1a986a480fb4124033c1730037006c6ac814a80c3007c024800508fa00d4042827d08f212842318001001a018463e80770236233c63b4061803e146411f80cf22be002c8e091cf086645a2024c005006a00de13e813c806b001400080278b5e12b413e806b050e009cba282ed016e07c4c1c4027803e27fc58d817d0bfa009629582072b1100260048518802f0aac20a4005800a01aa004c24f04210016000800d003e00140048171002e4c1c26e81cb027215b420540178116000400f86d3000a00240b8855d002e01346928037024a08bc034943710261e3c9b281591a69005e000801f0da6276400b805100ee31cc08d85d9045e444a00bc001000a002400f86d313b2))) (q (ReplayFast.packedGroup 6 0xb6c0748c89194632ec59c83612a7a5bd2006c001060601ac011800d067200fcb2a802b05160024a52842d04b21efc444826d008200ec948928f024e1aac28c4041a0e636b431a403f801a0ce4035802b051609b4011965500560a2c00484f30c6a408a006c06b00560a2c13683b1056a008c00b8041033e00ac145800900ee00fc59c8b37001a39bc23f8635094210fc2358b3a807f0c0ca5282190f721f34015803f017a1f8c944404188c600ac145833100ce620a01fc6791ea1008e021802309b9001e0d3800680570004015813f000a00ac0f080550006002c04580870306181a015c283000a00aa01ec0110c6900b60088035072201dc0c482330c1e03041b0890e8057000c016895d047a4f840f9812b005602b2016c0030bba0c0c034827b002201dc251802d0722016431a81890c1e0304b688361121e08ca016c069005900be14d8660805b5904024402b8e46540a014c5eb04fa0a1c0ee870300c61922012c13f0001005600a8016803b079431a4015b05200e2009c3990001004600a800500d6004c3508001003e004403240158006002c035800901160054002800100c214dc2d998550c0e00bc90f852a802b022c03580091fce0014001800b2a8e004c350957f005216cc303852b041e089c04f8207133e087a009c00300160004aa3800900d6004c01485b302ca248c012401380d60054001800b306608e400295472afe000400f80090056004c1458029266600740b0402b800608e400081b530a600ac2d980288057000c005800912460a3a00ac06b000a000c00595471f62007c0048329007a00a432785370b66248c303974d05e2128c0f9852b00ba00b405c820f040e084c1e4815b2b4a014411b801507de00fc0158e91012100f6001800b008200be0008009012e00761078868801309e40048003094600a403d80053106007413d8a76803b09e4004802900f6000c00585b30c0e01ac2518005310600041658047003a430c86790c7219216dc8658c1f030600ba00ec07b0606011c13c915f1aaa443c88490db0b6e43fc1a090bb007a08fa004c047003a0014001800b000209f413d802906820ce42d982b3046201ac25198830582313472880110012032c0bf8e3c803b0014014807b003a008c0238003001607940f6827b0946067c158804d0316279c1ca80730195007600e8039000209ec0228003001603140bc84a9012d011e162806a80730d0c00040298006002c020401d8692000200bc34d000100360948003094603ec307800d00b6045400580f107ea011c03a9812801b0074078800d0db21b7ca398038801b011c08a801d01e20fac094800d01ae069c35d8e3101f614ec01c81bb0e3214d42508107098a03b44bd850301690036006958f06e6128c07d806b025202cc0a69153016a60ec25680ec801b04a425180fb0c1e011c08a801d01e20fac090400b801a477c26e966d002e15b408c83cd00ae128c256801f005201c400086030c0a1c2c19a814700fe002c035808b12821544b9b807d00a2016410a824480fb2cf403e407f894612b43ac852d020a0f443db8201082d01f603b82db014200c431a8113003501c600f8017095a13a4014c1ab2b25005e02b84ad0eb21c54014801f0002181437786e909ba051c038879b1f8a1814301801f0966005c0cd40718e2a1bbc00f81b704ea310202bc4a3095a1d6402b8715003e000437786e91fe63f1202bc4a3095a1d642698057098e13d4302870b0349015e1e083d300e101060028060807f075c61e87b100ad006601f8e0500fa2eac07b8040801f003c00c808102a101066de80411c160e0c02c8d4080fb01040b6803f1c0a36f478190ad07021a4cbaa8d40808303bc0268dbd0fbe20444478753008200fc2518e04808352bc6f6403d807a1ad4a6c4015802a010203cc1d902d2042c1ea810e80e70dec07587b11ad9018600180270002551c00f86d300c2019c04389232e9a014402c806b00ba09141578a4280cf128c0014061803e1b4c00095470006128c04394871246181cba6805100b2087c03586dd00020164aa3801f00ba0cc41228183041e258c69b820c80bb620cbbb82d08097000c0358027076101260248287007501260329197251e022c904802121e22f1c3dc87cd251201b42cb403b8076420a021c335000100ee045904d007609a201fc55d000500de00f86710eae077c38a403580b23b92013c07b004d00b60a781fe80530d640014023866e0002010c30300010076b3680028037114c087401783e2000a005c01f00e5002607b8002800b12b4001c0030942005c0f280050002000cbb784630016002421886f5006a007c0148e6f003a006a00bc0050006007c014828b08f6058c00580090b665d34491808d0041002600f8001005239bc001800b000a00dc04584dd303e00b419a935d0012551c92094050596008c0c840098116005c000800309ba007c737981f005a0cd400296a708c60a2c23d8008802f000c00296a708c6007400580010606007c07e80e30656590400b865280130074005800106060b740a0800922be45ac8c791d1140e474a01bc003000a5a9c2318035803a002c0008303003e022c0288653003e3bba014c00308f2000403d800b000a058c2d7827d0372248c26e8147004325040354003826a022c09e80050016021c30386f5003e) (q (ReplayFast.packedGroup 4 0xa9416b802307561aac01c80f903fa0f34029857d196900b6143827b00d2011c014804b007a00cc026802c808f0a1c034804b008e00f413d804b002201dc2ec80330466013604582a280970a1c0004047805214642388048800339bc0004045afb20002021c13b00010106131806a806f04ac0004033a2a601aa018c06b12c60002017c4cb00d500ae4928000801b00348cc4029801a468a011c00d218500768b1800d801a009c001400d803e00ac1458003000a008c0158331003e00ac02580050006002c008800d094600746d481ad0061008e2519882803b001400883cd0061006e03b816d00de3d4400d82e902190026004801c801b0004008800d050a008c006807b2caa00a400682d7005600bc31a8033000a00fa019c63508c6571c843402f8052003413e806b00f6008c0158037163617ac017803320e606b418d402f85e600bc0af4033801a01ec58d8023006e1a84014834d0212046418181c5083218bc16f874100660f6c03c81011f3900ce015804f0066570c96187cf256500a6006802300f6595400681dd05d601ac011807b069a04642e880290082001465d8ca31672073c65940418056118c59e82ed0a320624020931b036600b409a806f00160f6a020c02b0c92514402f4029805217ac1678220801b007c006403f80ee) (ReplayFast.packedGroup 3 0x2004c02280010026000c11e800f006209ec04480bb004a08f401b80310056001400b8039002a1904017872f00810016c19800b080e010439393e08003008400f80050006002c00080070012625c01d801100ee0a2c014826103ca00346518b39191232ec11594372b5e55ea006c01b06190026001800b0002001c00498970515000600180270001001e002828704f601a40368011266601dc0168ca301d22ce4115804b006a32ec0148049003a1f7c00385d5101e204c005879f0f1e0064a3b936519665c1465896d1001a1154644803f0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37515 : (runProg 6 (evenMask 217) (s37515,get4 s37515 0) p37515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6181 := (m.poolC false [17, 24] [30] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [40, 43] [30] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h82 h84 h86 h88 h96 h102 h104 h106 h108 h110 h118
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37515 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R (R Z6615 u101 101) u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),Z4474,Z7411,(R u15 Z741 15)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5112 u120 120),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2744 113),(R Z5783 u120 120),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3793,Z6818,(R u84 Z175 84)⟩,⟨(R u84 Z1006 84),(R Z4710 u120 120),(R Z7639 u110 110),(R u84 Z1006 84)⟩,⟨Z1885,(R Z5338 u86 86),Z1885,Z1885⟩,⟨(R u106 Z3011 106),Z6026,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4046,(R (R Z6987 u70 70) u108 108),(R u1 Z424 1)⟩,⟨Z1287,Z4877,(R Z7850 u110 110),Z1287⟩,⟨Z2241,Z5471,Z2241,Z2241⟩,⟨(R Z3199 u54 54),(R Z6186 u82 82),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z586,(R Z4284 u86 86),(R Z7215 u82 82),Z586⟩,⟨Z1406,Z4990,Z1406,Z1406⟩,⟨(R u49 Z2524 49),Z5641,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,(R Z6412 u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z6686 u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),(R Z4524 u96 96),Z7441,(R u15 Z759 15)⟩,⟨Z1629,(R Z5143 u96 96),Z1629,Z1629⟩,⟨(R Z2855 u120 120),Z5855,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3860,(R Z6847 u98 98),(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),Z4743,(R Z7679 u108 108),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5362 u86 86),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z3071,(R Z6058 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R Z482 u42 42),Z4100,(R (R Z7033 u70 70) u110 110),(R Z482 u42 42)⟩,⟨Z1303,Z4913,Z1303,Z1303⟩,⟨Z2301,Z5530,Z2301,Z2301⟩,⟨(R u63 Z3247 63),(R (R Z6220 u82 82) u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z616 u108 108),Z4324,(R (R Z7234 u82 82) u110 110),(R Z616 u108 108)⟩,⟨(R Z1443 u96 96),Z5015,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2541,Z5683,Z2541,Z2541⟩,⟨Z3437,(R Z6464 u101 101),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R Z6728 u70 70),(R u1 Z45 1)⟩,⟨(R Z810 u96 96),Z4568,(R Z7568 u98 98),(R Z810 u96 96)⟩,⟨Z1770,Z5178,Z1770,Z1770⟩,⟨(R u113 Z2947 113),(R Z5914 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R (R Z6904 u70 70) u82 82),(R u15 Z309 15)⟩,⟨(R Z1154 u24 24),(R Z4786 u86 86),(R Z7724 u108 108),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),(R Z5393 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3101,(R Z6090 u70 70),Z3101,Z3101⟩⟩,⟨⟨Z502,Z4136,(R Z7108 u98 98),Z502⟩,⟨Z1333,(R Z4948 u86 86),Z1333,Z1333⟩,⟨Z2364,Z5550,Z2364,Z2364⟩,⟨Z3264,Z6260,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4378 u96 96),(R (R Z7260 u82 82) u108 108),(R u79 Z658 79)⟩,⟨Z1491,Z5047,Z1491,Z1491⟩,⟨(R u113 Z2623 113),(R Z5727 u96 96),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3495,(R Z6514 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,Z6781,(R u65 Z128 65)⟩,⟨Z917,(R Z4640 u120 120),Z7602,Z917⟩,⟨Z1817,(R Z5315 u86 86),Z1817,Z1817⟩,⟨(R Z2991 u42 42),Z5970,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z354,Z4004,(R (R Z6941 u70 70) u108 108),Z354⟩,⟨Z1256,(R Z4827 u96 96),(R (R Z7765 u98 98) u110 110),Z1256⟩,⟨Z2191,(R Z5417 u86 86),Z2191,Z2191⟩,⟨(R u63 Z3128 63),(R Z6131 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4188,(R Z7175 u82 82),(R u79 Z550 79)⟩,⟨Z1370,Z4971,Z1370,Z1370⟩,⟨Z2467,(R Z5598 u96 96),Z2467,Z2467⟩,⟨Z3318,(R Z6312 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z703,(R Z4426 u96 96),Z7321,Z703⟩,⟨Z1510,(R Z5080 u86 86),Z1510,Z1510⟩,⟨Z2681,(R (R Z5751 u96 96) u120 120),Z2681,Z2681⟩,⟨Z3543,(R (R Z6552 u98 98) u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z6628 u101 101),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z4490,(R Z7424 u98 98),(R u79 Z745 79)⟩,⟨(R Z1551 u86 86),Z5117,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2806,(R Z5787 u120 120),Z2806,Z2806⟩⟩,⟨⟨(R u84 Z181 84),Z3823,Z6826,(R u84 Z181 84)⟩,⟨(R u84 Z1016 84),(R Z4722 u120 120),(R (R Z7644 u98 98) u101 101),(R u84 Z1016 84)⟩,⟨(R Z1894 u38 38),(R Z5342 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3025 63),(R Z6032 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4064,(R (R Z6992 u70 70) u98 98),(R u65 Z440 65)⟩,⟨Z1291,Z4894,Z1291,Z1291⟩,⟨Z2250,Z5504,Z2250,Z2250⟩,⟨(R u118 Z3208 118),(R (R Z6194 u82 82) u98 98),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z590,(R Z4296 u86 86),(R (R Z7219 u82 82) u101 101),Z590⟩,⟨(R Z1418 u20 20),Z4998,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2528 113),Z5648,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3392,Z6428,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z6706,(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z4538 u96 96),(R (R Z7448 u98 98) u108 108),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5147 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z5860 u120 120),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R (R Z6858 u101 101) u108 108),(R u65 Z237 65)⟩,⟨Z1081,(R Z4748 u120 120),(R Z7688 u98 98),Z1081⟩,⟨(R u104 Z2063 104),(R (R Z5369 u86 86) u96 96),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z3081,(R (R Z6064 u70 70) u98 98),Z3081,Z3081⟩⟩,⟨⟨Z486,Z4108,(R Z7042 u82 82),Z486⟩,⟨Z1307,(R Z4918 u120 120),Z1307,Z1307⟩,⟨Z2314,(R Z5536 u96 96),Z2314,Z2314⟩,⟨(R u127 Z3251 127),(R Z6231 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4338,(R Z7239 u82 82),(R u15 Z621 15)⟩,⟨Z1464,Z5019,Z1464,Z1464⟩,⟨(R u49 Z2549 49),Z5704,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z6480 u110 110),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R Z6749 u82 82),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4577 u120 120),(R Z7578 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,Z5182,Z1788,Z1788⟩,⟨(R u113 Z2956 113),Z5942,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3959,(R (R Z6908 u70 70) u82 82),(R u15 Z318 15)⟩,⟨(R u88 Z1159 88),(R Z4795 u86 86),Z7731,(R u88 Z1159 88)⟩,⟨(R u106 Z2113 106),(R Z5404 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3112,(R Z6099 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z506,(R Z4146 u96 96),Z7117,Z506⟩,⟨(R Z1338 u82 82),Z4952,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R Z2374 u38 38) u42 42),Z5572,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3268 63),(R Z6276 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,Z4390,(R (R Z7278 u82 82) u108 108),Z671⟩,⟨Z1497,(R Z5051 u120 120),Z1497,Z1497⟩,⟨(R u113 Z2634 113),(R Z5731 u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,Z6524,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z6785 u101 101),Z141⟩,⟨(R Z940 u20 20),Z4676,(R Z7618 u108 108),(R Z940 u20 20)⟩,⟨Z1822,(R Z5323 u86 86),Z1822,Z1822⟩,⟨(R u106 Z2997 106),Z5982,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4012,(R Z6960 u70 70),(R (R Z379 u24 24) u40 40)⟩,⟨Z1261,Z4847,(R (R Z7787 u108 108) u110 110),Z1261⟩,⟨Z2198,Z5429,Z2198,Z2198⟩,⟨(R u127 Z3151 127),(R Z6140 u101 101),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4258 u86 86),(R (R Z7183 u82 82) u108 108),(R u79 Z557 79)⟩,⟨Z1388,(R Z4976 u120 120),Z1388,Z1388⟩,⟨(R Z2478 u40 40),(R (R Z5605 u96 96) u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3323,(R Z6320 u101 101),Z3323,Z3323⟩⟩,⟨⟨(R Z720 u110 110),Z4440,Z7340,(R Z720 u110 110)⟩,⟨Z1514,(R (R Z5085 u86 86) u120 120),Z1514,Z1514⟩,⟨(R u84 Z2688 84),(R Z5765 u120 120),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3559,(R Z6560 u98 98),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z6660 u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),Z4500,(R Z7429 u108 108),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5130,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2815 63),Z5826,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z185,Z3830,(R Z6834 u108 108),Z185⟩,⟨Z1038,Z4732,(R Z7651 u98 98),Z1038⟩,⟨Z1989,(R Z5350 u86 86),Z1989,Z1989⟩,⟨(R u127 Z3050 127),(R Z6040 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4076,(R (R Z7000 u70 70) u98 98),(R u65 Z449 65)⟩,⟨Z1295,Z4899,Z1295,Z1295⟩,⟨Z2260,Z5511,Z2260,Z2260⟩,⟨(R u118 Z3218 118),(R Z6200 u82 82),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z599,(R (R Z4304 u86 86) u120 120),(R Z7224 u82 82),Z599⟩,⟨Z1424,(R Z5004 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2532 113),(R Z5659 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,Z6438,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R Z6716 u70 70),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z4543 u96 96) u120 120),(R Z7456 u108 108),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5153,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2920 49),Z5868,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z268,Z3875,(R Z6877 u108 108),Z268⟩,⟨(R (R Z1098 u24 24) u54 54),Z4754,(R Z7694 u98 98),(R (R Z1098 u24 24) u54 54)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5374 u86 86),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3088,(R Z6078 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u106 Z492 106),Z4116,Z7057,(R u106 Z492 106)⟩,⟨Z1317,(R Z4938 u86 86),Z1317,Z1317⟩,⟨Z2319,(R Z5540 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3255 127),Z6244,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4356,(R (R Z7244 u82 82) u110 110),(R u15 Z634 15)⟩,⟨Z1470,Z5032,Z1470,Z1470⟩,⟨(R u113 Z2569 113),(R Z5709 u96 96),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,Z6492,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R (R Z6754 u82 82) u98 98),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4584,Z7585,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1800,(R Z5187 u120 120),Z1800,Z1800⟩,⟨Z2966,(R Z5956 u70 70),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z334 79),Z3980,(R (R Z6916 u70 70) u82 82),(R u79 Z334 79)⟩,⟨Z1181,Z4803,(R Z7740 u98 98),Z1181⟩,⟨(R u106 Z2172 106),(R (R Z5409 u86 86) u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3120 u108 108),(R Z6104 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z519 15),Z4160,Z7125,(R u15 Z519 15)⟩,⟨Z1343,Z4958,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5579,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z6290,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z684,Z4406,(R (R Z7287 u82 82) u110 110),Z684⟩,⟨Z1502,(R Z5055 u120 120),Z1502,Z1502⟩,⟨Z2647,(R Z5741 u96 96),Z2647,Z2647⟩,⟨Z3521,(R (R Z6539 u98 98) u101 101),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3761,Z6806,(R Z162 u20 20)⟩,⟨(R u84 Z950 84),Z4688,(R Z7627 u110 110),(R u84 Z950 84)⟩,⟨Z1832,(R Z5328 u86 86),Z1832,Z1832⟩,⟨(R u106 Z3003 106),(R Z5990 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4030,(R (R Z6972 u70 70) u98 98),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1267,(R Z4855 u96 96),Z7795,Z1267⟩,⟨Z2212,(R Z5454 u96 96),Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R Z6156 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z574,(R Z4263 u86 86),(R Z7190 u82 82),Z574⟩,⟨Z1393,(R Z4980 u96 96),Z1393,Z1393⟩,⟨(R u49 Z2510 49),Z5613,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R Z6336 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z726 15),Z4454,(R Z7349 u110 110),(R u15 Z726 15)⟩,⟨Z1518,Z5102,Z1518,Z1518⟩,⟨(R u49 Z2712 49),Z5775,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3572,Z6580,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R (R Z6673 u108 108) u110 110),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4512,(R Z7434 u98 98),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5137,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2847 127),(R Z5832 u120 120),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3847,(R Z6839 u98 98),Z194⟩,⟨Z1063,Z4738,(R Z7664 u101 101),Z1063⟩,⟨(R u104 Z2009 104),(R Z5355 u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3061 127),(R Z6052 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4084,(R (R Z7022 u70 70) u108 108),Z459⟩,⟨Z1299,Z4908,Z1299,Z1299⟩,⟨(R Z2264 u42 42),Z5519,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3234 63),(R Z6212 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z612,Z4314,(R Z7229 u82 82),Z612⟩,⟨(R u84 Z1434 84),(R (R Z5009 u96 96) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u113 Z2536 113),(R Z5669 u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z6450,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R (R Z6721 u70 70) u98 98),(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R Z4550 u96 96),(R Z7465 u101 101),(R u79 Z788 79)⟩,⟨(R Z1735 u38 38),Z5166,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2932 49),(R Z5872 u120 120),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z3881,(R Z6890 u70 70),Z300⟩,⟨Z1142,(R Z4765 u120 120),(R (R Z7707 u101 101) u108 108),Z1142⟩,⟨Z2095,(R (R Z5379 u86 86) u120 120),Z2095,Z2095⟩,⟨Z3093,(R (R Z6084 u70 70) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z498 106),(R Z4127 u86 86),Z7096,(R u106 Z498 106)⟩,⟨Z1324,(R Z4942 u86 86),Z1324,Z1324⟩,⟨(R (R Z2345 u101 101) u110 110),Z5546,(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨(R u127 Z3259 127),Z6252,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4366,(R (R (R Z7252 u82 82) u98 98) u108 108),(R u79 Z647 79)⟩,⟨Z1480,Z5043,Z1480,Z1480⟩,⟨(R u49 Z2598 49),(R (R Z5714 u96 96) u120 120),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,Z6498,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z6761 u82 82),(R u65 Z117 65)⟩,⟨(R Z886 u20 20),Z4632,(R (R Z7593 u98 98) u110 110),(R Z886 u20 20)⟩,⟨Z1812,(R Z5191 u120 120),Z1812,Z1812⟩,⟨Z2987,(R Z5963 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z343 79),Z3996,(R Z6934 u70 70),(R u79 Z343 79)⟩,⟨Z1236,Z4820,(R (R (R Z7759 u98 98) u108 108) u110 110),Z1236⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5413 u86 86),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨Z3124,Z6120,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),Z4176,(R Z7158 u108 108),(R u79 Z539 79)⟩,⟨Z1356,Z4966,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5584 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z6302,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z691,Z4414,Z7296,Z691⟩,⟨Z1506,(R Z5075 u86 86),Z1506,Z1506⟩,⟨Z2664,(R (R Z5747 u96 96) u120 120),Z2664,Z2664⟩,⟨Z3536,(R Z6548 u98 98),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3765,(R Z6813 u108 108),(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4698 u120 120),Z7634,(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z1850 104),(R Z5334 u86 86),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u106 Z3007 106),(R Z6012 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4038 u120 120),(R (R Z6978 u70 70) u110 110),(R u1 Z414 1)⟩,⟨Z1282,Z4863,(R Z7836 u108 108),Z1282⟩,⟨(R Z2236 u108 108),Z5467,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6174 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z581,(R (R Z4272 u86 86) u96 96),(R (R Z7194 u82 82) u101 101),Z581⟩,⟨Z1398,Z4986,Z1398,Z1398⟩,⟨(R u49 Z2516 49),Z5627,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3353,Z6404,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z732 15),Z4464,(R Z7361 u98 98),(R u15 Z732 15)⟩,⟨Z1532,Z5107,Z1532,Z1532⟩,⟨(R u118 (R u113 Z2727 113) 118),Z5779,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3579,Z6592,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R (R Z6616 u101 101) u110 110),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z4476,Z7412,(R u79 Z742 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5113,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u118 (R u102 Z2787 102) 118),Z5784,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨Z176,Z3794,(R Z6819 u98 98),Z176⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4712 u120 120),Z7640,(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1886,(R Z5339 u86 86),Z1886,Z1886⟩,⟨Z3013,Z6028,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z426 1),Z4048,(R (R Z6988 u70 70) u110 110),(R u1 Z426 1)⟩,⟨Z1288,Z4879,Z1288,Z1288⟩,⟨Z2247,Z5484,Z2247,Z2247⟩,⟨Z3200,(R Z6188 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z587,(R Z4290 u86 86),(R Z7216 u82 82),Z587⟩,⟨Z1407,(R Z4991 u96 96),Z1407,Z1407⟩,⟨(R u113 Z2525 113),Z5643,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3375,Z6414,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z6688 u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),(R Z4530 u96 96),Z7443,(R u15 Z760 15)⟩,⟨(R Z1630 u24 24),(R Z5144 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2880 u40 40) u54 54),Z5856,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z211 1),Z3861,(R Z6851 u108 108),(R u1 Z211 1)⟩,⟨(R Z1071 u86 86),Z4745,(R Z7681 u108 108),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5363 u86 86) u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z3075,(R Z6059 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R Z483 u42 42),Z4102,(R Z7035 u70 70),(R Z483 u42 42)⟩,⟨Z1304,Z4915,Z1304,Z1304⟩,⟨Z2302,Z5531,Z2302,Z2302⟩,⟨(R u127 Z3248 127),(R Z6222 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4326 u96 96),(R Z7235 u82 82),(R Z617 u108 108)⟩,⟨Z1447,Z5016,Z1447,Z1447⟩,⟨(R u49 Z2543 49),Z5685,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3445,Z6472,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R Z6730 u70 70),(R u65 Z63 65)⟩,⟨Z811,Z4572,(R Z7573 u108 108),Z811⟩,⟨Z1774,Z5179,Z1774,Z1774⟩,⟨(R u113 Z2952 113),(R Z5915 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3903,(R (R Z6905 u70 70) u82 82),(R u15 Z314 15)⟩,⟨Z1155,(R Z4787 u86 86),(R Z7726 u108 108),Z1155⟩,⟨(R Z2108 u42 42),(R (R Z5394 u86 86) u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3106,(R Z6091 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u106 Z503 106),Z4140,(R Z7113 u108 108),(R u106 Z503 106)⟩,⟨(R Z1335 u82 82),(R (R Z4949 u86 86) u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R Z2369 u38 38) u42 42),Z5562,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),Z6270,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4380 u96 96),(R (R Z7261 u82 82) u110 110),(R u79 Z659 79)⟩,⟨Z1494,(R Z5048 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2624 113),(R Z5728 u96 96),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3496,(R Z6516 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3745,Z6782,(R u65 Z129 65)⟩,⟨Z934,Z4644,Z7604,Z934⟩,⟨Z1818,(R (R Z5316 u86 86) u96 96),Z1818,Z1818⟩,⟨Z2992,Z5971,Z2992,Z2992⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4006 u96 96),(R (R Z6942 u70 70) u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1257,Z4828,(R Z7767 u98 98),Z1257⟩,⟨Z2192,(R Z5420 u96 96),Z2192,Z2192⟩,⟨(R u63 Z3137 63),(R Z6132 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4254 u86 86),(R Z7176 u82 82),(R u79 Z551 79)⟩,⟨Z1371,Z4973,Z1371,Z1371⟩,⟨(R Z2475 u40 40),(R Z5600 u96 96),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3319,Z6316,Z3319,Z3319⟩⟩,⟨⟨Z709,(R Z4428 u96 96),Z7331,Z709⟩,⟨Z1511,(R Z5082 u86 86),Z1511,Z1511⟩,⟨(R u84 Z2682 84),(R Z5752 u96 96),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3553,(R (R Z6555 u98 98) u110 110),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z6653 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4492,Z7425,(R u79 Z746 79)⟩,⟨(R (R Z1552 u86 86) u96 96),Z5125,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u63 Z2808 63),Z5788,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z182,Z3826,Z6828,Z182⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4724 u120 120),(R (R Z7647 u98 98) u108 108),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R Z1896 u38 38),(R Z5346 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3037 63),(R (R Z6034 u70 70) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4068,(R (R (R Z6996 u70 70) u98 98) u108 108),(R u65 Z441 65)⟩,⟨Z1292,(R Z4895 u120 120),Z1292,Z1292⟩,⟨Z2251,(R Z5506 u120 120),Z2251,Z2251⟩,⟨(R u118 Z3212 118),(R (R Z6195 u82 82) u98 98),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z591,(R Z4298 u86 86),(R Z7221 u82 82),Z591⟩,⟨(R Z1420 u20 20),Z5000,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2529 113),(R Z5650 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3394,(R Z6430 u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z6708,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R Z4540 u96 96),(R Z7450 u98 98),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5149,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z5863 u120 120),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),Z3868,(R Z6869 u108 108),(R (R Z244 u70 70) u101 101)⟩,⟨Z1082,Z4749,(R Z7691 u98 98),Z1082⟩,⟨(R u104 Z2065 104),(R (R (R Z5370 u86 86) u96 96) u120 120),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z3085,(R Z6068 u70 70),Z3085,Z3085⟩⟩,⟨⟨Z488,(R Z4110 u120 120),(R (R Z7043 u82 82) u98 98),Z488⟩,⟨Z1308,Z4919,Z1308,Z1308⟩,⟨Z2315,(R Z5537 u96 96),Z2315,Z2315⟩,⟨(R u127 Z3252 127),(R Z6232 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4340,(R (R Z7240 u82 82) u101 101),(R u15 Z622 15)⟩,⟨Z1465,Z5020,Z1465,Z1465⟩,⟨(R u49 Z2550 49),(R Z5705 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z6482,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R Z6751 u82 82),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4578 u120 120),(R Z7580 u101 101),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,Z5183,Z1789,Z1789⟩,⟨(R u113 Z2958 113),Z5943,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3974,(R (R (R Z6912 u70 70) u82 82) u108 108),(R u15 Z320 15)⟩,⟨(R u88 Z1161 88),(R (R Z4796 u86 86) u120 120),(R (R Z7736 u98 98) u108 108),(R u88 Z1161 88)⟩,⟨(R u106 Z2115 106),(R (R Z5405 u86 86) u120 120),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3115,(R Z6100 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z512,(R Z4148 u96 96),(R Z7118 u98 98),Z512⟩,⟨(R Z1339 u82 82),Z4953,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2401,Z5573,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z6280 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z678,Z4392,(R (R (R Z7283 u82 82) u108 108) u110 110),Z678⟩,⟨Z1499,Z5052,Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R Z5738 u96 96),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R Z6534 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3758,(R Z6788 u108 108),Z146⟩,⟨(R Z941 u20 20),Z4680,(R (R Z7623 u108 108) u110 110),(R Z941 u20 20)⟩,⟨Z1826,(R (R Z5324 u86 86) u120 120),Z1826,Z1826⟩,⟨Z2998,Z5984,Z2998,Z2998⟩⟩,⟨⟨(R u88 Z385 88),Z4018,(R (R Z6966 u70 70) u108 108),(R u88 Z385 88)⟩,⟨Z1262,Z4848,(R Z7788 u108 108),Z1262⟩,⟨Z2204,(R Z5432 u96 96),Z2204,Z2204⟩,⟨(R u127 Z3152 127),Z6148,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z562,(R Z4259 u86 86),(R (R Z7184 u82 82) u110 110),Z562⟩,⟨Z1389,Z4977,Z1389,Z1389⟩,⟨(R Z2479 u40 40),(R Z5606 u96 96),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3324,Z6328,Z3324,Z3324⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z4446,(R Z7343 u98 98),(R (R Z721 u70 70) u110 110)⟩,⟨Z1515,(R Z5086 u86 86),Z1515,Z1515⟩,⟨(R u84 Z2693 84),Z5766,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3561,(R Z6566 u98 98),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z6664,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z4502 u120 120),(R Z7430 u110 110),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5134,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2820 63),Z5827,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u84 Z186 84),Z3831,(R Z6835 u110 110),(R u84 Z186 84)⟩,⟨Z1044,Z4733,(R Z7655 u108 108),Z1044⟩,⟨Z1990,(R Z5351 u86 86),Z1990,Z1990⟩,⟨(R u127 Z3051 127),(R Z6042 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4078 u96 96),(R (R Z7004 u70 70) u108 108),(R u65 Z450 65)⟩,⟨Z1296,Z4903,Z1296,Z1296⟩,⟨Z2261,Z5515,Z2261,Z2261⟩,⟨(R u118 Z3221 118),(R (R Z6203 u82 82) u101 101),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z602,(R Z4306 u86 86),(R Z7226 u82 82),Z602⟩,⟨(R u84 Z1428 84),(R Z5006 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2533 113),(R (R Z5660 u96 96) u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z6440,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,(R Z6718 u70 70),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R (R Z4544 u96 96) u120 120),Z7458,(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5154 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2921 49),(R Z5869 u120 120),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3878,(R Z6880 u110 110),(R Z269 u38 38)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4757 u96 96),(R Z7696 u98 98),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u104 Z2074 104),(R Z5376 u86 86),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3090,(R Z6079 u70 70),Z3090,Z3090⟩⟩,⟨⟨(R u106 Z495 106),Z4120,Z7070,(R u106 Z495 106)⟩,⟨Z1318,(R Z4939 u86 86),Z1318,Z1318⟩,⟨(R (R Z2342 u101 101) u110 110),(R Z5541 u96 96),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨(R u127 Z3256 127),Z6246,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z643,(R Z4358 u120 120),(R Z7245 u82 82),Z643⟩,⟨Z1471,Z5034,Z1471,Z1471⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z5711 u96 96),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3464,(R Z6494 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R Z6755 u82 82),(R u1 Z104 1)⟩,⟨Z881,Z4588,Z7587,Z881⟩,⟨Z1808,Z5188,Z1808,Z1808⟩,⟨Z2969,Z5958,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z335 79),(R Z3986 u86 86),(R Z6917 u70 70),(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4813,(R (R (R Z7743 u98 98) u101 101) u108 108),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R Z5410 u86 86),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u110 110)⟩,⟨(R Z3121 u108 108),Z6106,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),Z4168,Z7127,(R u15 Z524 15)⟩,⟨Z1344,Z4962,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5581 u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),Z6292,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z688,Z4408,(R (R Z7289 u82 82) u110 110),Z688⟩,⟨Z1503,Z5056,Z1503,Z1503⟩,⟨Z2652,(R Z5743 u96 96),Z2652,Z2652⟩,⟨Z3524,(R (R Z6540 u98 98) u101 101),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z163,Z3762,Z6807,Z163⟩,⟨(R u84 Z951 84),Z4692,(R Z7629 u110 110),(R u84 Z951 84)⟩,⟨Z1833,(R (R Z5329 u86 86) u96 96),Z1833,Z1833⟩,⟨Z3004,(R Z5992 u98 98),Z3004,Z3004⟩⟩,⟨⟨Z406,Z4032,(R (R Z6974 u70 70) u101 101),Z406⟩,⟨Z1268,(R (R Z4856 u96 96) u120 120),(R (R Z7809 u101 101) u108 108),Z1268⟩,⟨Z2214,(R Z5460 u96 96),Z2214,Z2214⟩,⟨(R u127 Z3163 127),Z6160,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z577,(R Z4266 u86 86),(R Z7191 u82 82),Z577⟩,⟨Z1394,Z4981,Z1394,Z1394⟩,⟨(R u49 Z2511 49),(R Z5614 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,Z6338,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z727 15),Z4456,Z7352,(R u15 Z727 15)⟩,⟨Z1519,Z5103,Z1519,Z1519⟩,⟨(R u49 Z2717 49),(R Z5776 u120 120),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3574,(R Z6584 u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R (R Z6676 u108 108) u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z4514 u96 96),Z7435,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5138 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2849 127),Z5833,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R (R Z6843 u98 98) u108 108),(R u1 Z200 1)⟩,⟨Z1064,Z4739,(R Z7666 u101 101),Z1064⟩,⟨(R u104 Z2010 104),(R Z5359 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3062 127),(R Z6054 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,Z4090,(R (R (R Z7027 u70 70) u108 108) u110 110),Z471⟩,⟨Z1300,Z4909,Z1300,Z1300⟩,⟨(R Z2266 u42 42),(R Z5521 u96 96),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3238 63),(R (R Z6214 u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4316,(R (R Z7230 u82 82) u101 101),(R Z613 u108 108)⟩,⟨(R u84 Z1435 84),(R Z5010 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2537 113),Z5670,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,(R Z6454 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R Z6722 u70 70),(R u1 Z42 1)⟩,⟨(R u79 Z789 79),(R Z4552 u96 96),(R Z7480 u108 108),(R u79 Z789 79)⟩,⟨(R Z1736 u42 42),Z5168,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2940 113),Z5875,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3882,(R (R Z6891 u70 70) u98 98),(R u15 Z302 15)⟩,⟨(R Z1150 u24 24),Z4766,(R Z7711 u101 101),(R Z1150 u24 24)⟩,⟨Z2096,(R Z5380 u86 86),Z2096,Z2096⟩,⟨Z3094,(R (R Z6086 u70 70) u110 110),Z3094,Z3094⟩⟩,⟨⟨Z499,(R Z4128 u86 86),(R Z7102 u108 108),Z499⟩,⟨Z1326,(R Z4944 u86 86),Z1326,Z1326⟩,⟨Z2351,Z5547,Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z6254 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4368,(R (R (R Z7253 u82 82) u98 98) u110 110),(R u79 Z648 79)⟩,⟨Z1481,(R Z5044 u120 120),Z1481,Z1481⟩,⟨(R u49 Z2610 49),(R Z5715 u96 96),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,Z6500,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R Z6763 u82 82),(R u65 Z118 65)⟩,⟨(R Z887 u20 20),Z4634,(R Z7596 u98 98),(R Z887 u20 20)⟩,⟨Z1813,Z5192,Z1813,Z1813⟩,⟨(R Z2988 u42 42),(R Z5964 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3998,(R (R Z6936 u70 70) u98 98),(R u79 Z344 79)⟩,⟨Z1238,Z4821,(R (R Z7760 u98 98) u108 108),Z1238⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u110 110),(R Z5414 u86 86),(R (R u106 (R Z2187 u98 98) 106) u110 110),(R (R u106 (R Z2187 u98 98) 106) u110 110)⟩,⟨(R u63 Z3125 63),Z6124,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4178 u120 120),(R (R Z7163 u108 108) u110 110),(R u79 Z543 79)⟩,⟨Z1364,Z4967,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5586,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),Z6306,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z692,Z4416,(R Z7297 u98 98),Z692⟩,⟨Z1507,(R Z5076 u86 86),Z1507,Z1507⟩,⟨(R Z2669 u20 20),(R Z5748 u96 96),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3538,(R (R Z6549 u98 98) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3767,(R Z6814 u110 110),(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4700 u120 120),(R Z7635 u101 101),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z1851 104),(R Z5335 u86 86),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u106 Z3008 106),(R Z6016 u110 110),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4040 u120 120),(R Z6979 u70 70),(R u1 Z415 1)⟩,⟨Z1283,(R Z4865 u120 120),(R (R Z7843 u108 108) u110 110),Z1283⟩,⟨(R Z2237 u108 108),Z5468,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3175,(R Z6181 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z582,(R Z4274 u86 86),(R (R Z7197 u82 82) u108 108),Z582⟩,⟨Z1400,Z4987,Z1400,Z1400⟩,⟨(R u49 Z2517 49),Z5630,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3355,Z6406,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z735 15),Z4468,(R Z7365 u108 108),(R u15 Z735 15)⟩,⟨Z1533,Z5109,Z1533,Z1533⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z5780 u120 120),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3582,Z6598,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R Z6620 u101 101),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z4482,Z7422,(R u79 Z743 79)⟩,⟨(R Z1549 u96 96),Z5114,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u118 (R u102 Z2796 102) 118),Z5785,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u84 Z177 84),Z3797,Z6820,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4716,Z7642,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1891,(R Z5340 u86 86),Z1891,Z1891⟩,⟨Z3018,(R Z6030 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),(R Z4058 u86 86),(R Z6989 u70 70),(R u65 Z434 65)⟩,⟨Z1289,Z4890,Z1289,Z1289⟩,⟨Z2248,Z5495,Z2248,Z2248⟩,⟨(R Z3201 u54 54),(R Z6190 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z588,(R Z4292 u86 86),(R (R Z7217 u82 82) u98 98),Z588⟩,⟨Z1410,Z4992,Z1410,Z1410⟩,⟨(R u113 Z2526 113),Z5645,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3378,Z6416,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z6692 u110 110),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),(R Z4532 u96 96),(R Z7444 u98 98),(R u15 Z761 15)⟩,⟨(R Z1631 u24 24),(R (R Z5145 u96 96) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z5857 u120 120),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,Z6853,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z4746,(R Z7682 u110 110),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5365 u86 86) u96 96),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3079,(R (R Z6062 u70 70) u98 98),Z3079,Z3079⟩⟩,⟨⟨(R Z484 u42 42),Z4104,(R Z7040 u82 82),(R Z484 u42 42)⟩,⟨Z1305,Z4916,Z1305,Z1305⟩,⟨Z2303,(R Z5532 u96 96),Z2303,Z2303⟩,⟨(R u127 Z3249 127),(R Z6224 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,(R Z4328 u96 96),(R Z7237 u82 82),Z618⟩,⟨Z1452,Z5017,Z1452,Z1452⟩,⟨(R u49 Z2544 49),(R Z5699 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,(R Z6474 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z3703,Z6737,(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4574,(R Z7574 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1782,(R Z5180 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2953 113),Z5930,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3918,(R (R Z6906 u70 70) u82 82),(R u15 Z315 15)⟩,⟨(R u88 Z1156 88),(R (R Z4788 u86 86) u96 96),(R Z7727 u110 110),(R u88 Z1156 88)⟩,⟨(R u106 Z2110 106),(R Z5395 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3108,(R Z6092 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u106 Z504 106),Z4142,(R Z7114 u110 110),(R u106 Z504 106)⟩,⟨(R Z1336 u82 82),(R Z4950 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5564,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3266 63),Z6272,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4382,(R Z7262 u82 82),(R u79 Z660 79)⟩,⟨Z1495,Z5049,Z1495,Z1495⟩,⟨(R u113 Z2632 113),(R (R Z5729 u96 96) u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R Z6520 u110 110),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3746,(R Z6783 u98 98),(R u65 Z130 65)⟩,⟨Z935,Z4646,(R (R Z7607 u101 101) u108 108),Z935⟩,⟨Z1820,(R Z5317 u86 86),Z1820,Z1820⟩,⟨(R u106 Z2994 106),Z5978,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4008 u96 96),(R Z6943 u70 70),(R (R Z377 u24 24) u40 40)⟩,⟨Z1259,Z4836,(R (R Z7771 u101 101) u108 108),Z1259⟩,⟨Z2193,Z5421,Z2193,Z2193⟩,⟨(R u63 Z3139 63),Z6136,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4256 u86 86),(R Z7177 u82 82),(R u79 Z555 79)⟩,⟨Z1381,Z4974,Z1381,Z1381⟩,⟨(R Z2476 u40 40),(R Z5602 u96 96),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3320,(R Z6318 u101 101),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u70 70),Z4432,Z7332,(R Z718 u70 70)⟩,⟨Z1512,(R Z5083 u86 86),Z1512,Z1512⟩,⟨(R u84 Z2683 84),Z5762,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3555,(R (R Z6556 u98 98) u110 110),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z6654 u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z747 79),Z4494,(R Z7426 u101 101),(R u79 Z747 79)⟩,⟨Z1553,(R Z5127 u96 96),Z1553,Z1553⟩,⟨(R u63 Z2811 63),Z5823,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3828,(R Z6829 u98 98),(R u84 Z183 84)⟩,⟨Z1023,(R Z4726 u120 120),(R (R Z7648 u98 98) u110 110),Z1023⟩,⟨Z1897,(R Z5348 u86 86),Z1897,Z1897⟩,⟨(R u127 Z3045 127),(R (R Z6035 u70 70) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4070,(R (R (R Z6997 u70 70) u98 98) u110 110),(R u65 Z446 65)⟩,⟨Z1293,Z4896,Z1293,Z1293⟩,⟨Z2252,Z5509,Z2252,Z2252⟩,⟨(R u118 Z3214 118),(R (R Z6196 u82 82) u98 98),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z593,(R Z4300 u86 86),(R (R Z7222 u82 82) u108 108),Z593⟩,⟨(R u84 Z1422 84),Z5001,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u113 Z2530 113),(R Z5653 u96 96),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z6432 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R Z6713 u70 70),Z35⟩,⟨(R u15 Z765 15),(R (R Z4541 u96 96) u120 120),(R Z7452 u98 98),(R u15 Z765 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5151,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z5864,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z249,Z3873,(R (R Z6874 u108 108) u110 110),Z249⟩,⟨Z1084,Z4750,(R (R Z7692 u98 98) u108 108),Z1084⟩,⟨(R u104 (R u102 Z2067 102) 104),(R (R Z5371 u86 86) u96 96),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3086,(R (R Z6070 u70 70) u101 101),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z489 106),(R Z4112 u120 120),(R (R Z7048 u82 82) u108 108),(R u106 Z489 106)⟩,⟨Z1311,Z4920,Z1311,Z1311⟩,⟨Z2317,(R Z5538 u96 96),Z2317,Z2317⟩,⟨(R u127 Z3253 127),Z6236,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4352,(R Z7242 u82 82),(R u15 Z631 15)⟩,⟨Z1467,Z5030,Z1467,Z1467⟩,⟨(R u49 Z2551 49),(R Z5706 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z6484,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3721,(R Z6752 u82 82),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4579 u120 120),(R Z7583 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1796,(R Z5184 u120 120),Z1796,Z1796⟩,⟨Z2961,Z5950,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z3976,(R (R (R Z6913 u70 70) u82 82) u110 110),(R u79 Z328 79)⟩,⟨(R u88 Z1162 88),(R Z4797 u86 86),(R (R Z7737 u98 98) u110 110),(R u88 Z1162 88)⟩,⟨(R u106 Z2116 106),(R Z5406 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3118 u108 108),(R Z6102 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z513 15),Z4152,Z7119,(R u15 Z513 15)⟩,⟨(R Z1340 u82 82),(R Z4955 u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5575,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z6282,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z679,Z4400,(R (R Z7284 u82 82) u108 108),Z679⟩,⟨Z1500,Z5053,Z1500,Z1500⟩,⟨(R u113 Z2636 113),(R Z5739 u96 96),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R Z6536 u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z152,Z3759,Z6790,Z152⟩,⟨(R u84 Z948 84),(R Z4682 u120 120),(R Z7624 u108 108),(R u84 Z948 84)⟩,⟨Z1827,(R Z5325 u86 86),Z1827,Z1827⟩,⟨(R u106 Z3001 106),Z5986,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4020,(R Z6970 u70 70),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1264,(R Z4849 u96 96),(R Z7790 u108 108),Z1264⟩,⟨Z2210,Z5441,Z2210,Z2210⟩,⟨(R u127 Z3153 127),(R Z6150 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z565,(R Z4260 u86 86),(R Z7187 u82 82),Z565⟩,⟨Z1390,Z4978,Z1390,Z1390⟩,⟨(R (R Z2503 u108 108) u110 110),Z5609,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3325,(R Z6330 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4448,Z7344,(R (R Z722 u70 70) u110 110)⟩,⟨Z1516,(R Z5087 u86 86),Z1516,Z1516⟩,⟨(R Z2694 u120 120),Z5767,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3564,(R Z6567 u98 98),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z6670,(R u65 Z22 65)⟩,⟨(R u79 Z752 79),(R Z4504 u120 120),Z7431,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5135 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2826 63),Z5828,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u84 Z187 84),Z3832,Z6836,(R u84 Z187 84)⟩,⟨Z1046,(R Z4735 u86 86),Z7657,Z1046⟩,⟨(R Z2001 u40 40),(R (R Z5352 u86 86) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3056 127),(R Z6043 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4080 u96 96),(R Z7006 u70 70),(R u65 Z452 65)⟩,⟨Z1297,(R Z4905 u86 86),Z1297,Z1297⟩,⟨Z2262,Z5517,Z2262,Z2262⟩,⟨(R Z3226 u110 110),(R (R Z6204 u82 82) u101 101),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z603,(R Z4308 u86 86),(R Z7227 u82 82),Z603⟩,⟨(R u84 Z1429 84),(R Z5007 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2534 113),(R Z5661 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z6446,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z6719 u70 70),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R Z4546 u96 96),(R (R Z7463 u101 101) u108 108),(R u79 Z785 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5155,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2927 49),(R Z5870 u120 120),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3879,Z6882,(R Z270 u38 38)⟩,⟨Z1129,Z4758,(R Z7700 u108 108),Z1129⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5377 u86 86),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3091,(R (R Z6082 u70 70) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z496,(R Z4125 u86 86),Z7071,Z496⟩,⟨Z1320,(R Z4940 u86 86),Z1320,Z1320⟩,⟨(R (R Z2343 u101 101) u110 110),Z5543,(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨(R u127 Z3257 127),Z6248,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4360 u120 120),(R Z7247 u82 82),(R u79 Z645 79)⟩,⟨Z1478,Z5035,Z1478,Z1478⟩,⟨Z2594,(R Z5712 u96 96),Z2594,Z2594⟩,⟨Z3465,(R Z6495 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R (R Z6759 u82 82) u108 108),(R u65 Z115 65)⟩,⟨Z882,Z4628,(R Z7588 u98 98),Z882⟩,⟨Z1809,Z5189,Z1809,Z1809⟩,⟨Z2978,Z5960,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z340 79),(R Z3988 u86 86),(R Z6921 u70 70),(R u79 Z340 79)⟩,⟨(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120),(R Z4815 u96 96),(R (R Z7747 u98 98) u101 101),(R (R (R u88 (R Z1232 u86 86) 88) u96 96) u120 120)⟩,⟨(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R Z5411 u86 86),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u98 98) 106) u108 108) u110 110)⟩,⟨(R Z3122 u108 108),Z6110,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4172,(R Z7134 u98 98),(R u15 Z525 15)⟩,⟨Z1349,(R Z4963 u120 120),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5582,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z6298,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z689,(R Z4410 u120 120),(R Z7291 u82 82),Z689⟩,⟨Z1504,(R Z5073 u86 86),Z1504,Z1504⟩,⟨Z2658,(R (R Z5744 u96 96) u120 120),Z2658,Z2658⟩,⟨Z3525,(R Z6546 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,(R Z6808 u98 98),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),Z4694,Z7631,(R u84 Z952 84)⟩,⟨Z1834,(R Z5330 u86 86),Z1834,Z1834⟩,⟨(R u106 Z3005 106),Z5994,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u1 Z408 1),Z4034,(R Z6976 u70 70),(R u1 Z408 1)⟩,⟨Z1273,(R Z4857 u96 96),(R (R Z7811 u101 101) u108 108),Z1273⟩,⟨Z2229,(R (R Z5461 u96 96) u120 120),Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R Z6170 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,(R Z4267 u86 86),(R (R Z7192 u82 82) u98 98),Z579⟩,⟨Z1395,Z4983,Z1395,Z1395⟩,⟨(R u49 Z2514 49),Z5615,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,Z6340,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),(R Z4460 u120 120),(R (R Z7357 u98 98) u108 108),(R u15 Z728 15)⟩,⟨Z1520,(R Z5104 u96 96),Z1520,Z1520⟩,⟨(R u49 Z2718 49),Z5777,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3575,(R Z6588 u110 110),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z6678 u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z757 79),(R Z4516 u96 96),(R Z7439 u108 108),(R u79 Z757 79)⟩,⟨(R Z1627 u24 24),(R Z5140 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2850 127),Z5853,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3849,(R (R Z6844 u98 98) u110 110),(R u1 Z201 1)⟩,⟨Z1065,(R Z4740 u96 96),(R Z7673 u108 108),Z1065⟩,⟨(R u104 Z2013 104),(R (R Z5360 u86 86) u120 120),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3063 127),(R Z6055 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z480,Z4092,(R (R Z7028 u70 70) u108 108),Z480⟩,⟨Z1301,(R Z4910 u96 96),Z1301,Z1301⟩,⟨Z2295,Z5522,Z2295,Z2295⟩,⟨(R u63 Z3241 63),(R (R Z6216 u82 82) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4320,(R Z7232 u82 82),(R Z614 u108 108)⟩,⟨Z1436,(R Z5011 u96 96),Z1436,Z1436⟩,⟨(R u113 Z2538 113),Z5671,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3432,(R Z6456 u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,(R (R Z6726 u70 70) u108 108),(R u1 Z43 1)⟩,⟨(R u79 Z791 79),Z4558,(R Z7485 u110 110),(R u79 Z791 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5170,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2943 113),(R Z5879 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3883,(R (R Z6896 u70 70) u108 108),(R u15 Z305 15)⟩,⟨(R Z1151 u24 24),Z4767,(R Z7718 u108 108),(R Z1151 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5381 u86 86),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3096,(R (R Z6087 u70 70) u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u106 Z500 106),Z4132,Z7106,(R u106 Z500 106)⟩,⟨Z1327,(R Z4946 u86 86),Z1327,Z1327⟩,⟨Z2352,(R Z5548 u120 120),Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z6256 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4372,(R (R Z7254 u82 82) u98 98),(R u79 Z656 79)⟩,⟨Z1482,Z5045,Z1482,Z1482⟩,⟨(R u113 Z2621 113),(R Z5716 u96 96),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3491,(R Z6504 u101 101),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z6768,(R u65 Z126 65)⟩,⟨(R Z888 u20 20),Z4636,(R Z7600 u108 108),(R Z888 u20 20)⟩,⟨Z1814,(R Z5313 u86 86),Z1814,Z1814⟩,⟨(R Z2989 u42 42),Z5966,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z4000,(R Z6937 u70 70),(R u79 Z346 79)⟩,⟨Z1241,Z4822,(R (R Z7762 u98 98) u108 108),Z1241⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R Z5415 u86 86) u120 120),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u110 110)⟩,⟨(R u63 Z3126 63),Z6128,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4180 u120 120),(R Z7166 u108 108),(R u79 Z544 79)⟩,⟨Z1366,(R Z4968 u96 96),Z1366,Z1366⟩,⟨Z2454,(R Z5587 u96 96),Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6310 u98 98),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z694,Z4420,(R Z7299 u101 101),Z694⟩,⟨Z1508,(R (R Z5077 u86 86) u96 96),Z1508,Z1508⟩,⟨(R Z2670 u20 20),(R Z5749 u96 96),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3540,(R (R Z6550 u98 98) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z172,Z3771,Z6815,Z172⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4704,Z7637,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z1863 104),(R Z5336 u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z3009,Z6018,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z421 1),Z4042,(R Z6981 u70 70),(R u1 Z421 1)⟩,⟨Z1285,Z4866,(R (R Z7845 u108 108) u110 110),Z1285⟩,⟨(R Z2238 u108 108),Z5469,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3177,(R Z6182 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z583,(R Z4276 u86 86),(R (R Z7198 u82 82) u110 110),Z583⟩,⟨Z1401,(R Z4988 u120 120),Z1401,Z1401⟩,⟨(R u49 Z2518 49),Z5631,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,Z6408,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z737 15),(R Z4470 u96 96),(R Z7383 u108 108),(R u15 Z737 15)⟩,⟨Z1536,Z5110,Z1536,Z1536⟩,⟨(R u118 (R u113 Z2733 113) 118),Z5781,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3585,Z6600,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3602,(R Z6627 u101 101),(R u1 Z7 1)⟩,⟨(R u79 Z744 79),Z4484,Z7423,(R u79 Z744 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5116 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),(R Z5786 u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R u84 Z179 84),Z3799,(R Z6824 u108 108),(R u84 Z179 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4720,(R Z7643 u98 98),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1893 u38 38),(R (R Z5341 u86 86) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3024 63),(R Z6031 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4060 u86 86),(R Z6991 u70 70),(R u65 Z437 65)⟩,⟨Z1290,Z4892,Z1290,Z1290⟩,⟨Z2249,(R Z5503 u120 120),Z2249,Z2249⟩,⟨(R Z3203 u54 54),(R Z6192 u82 82),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z589,(R Z4294 u86 86),(R Z7218 u82 82),Z589⟩,⟨Z1413,Z4994,Z1413,Z1413⟩,⟨(R u113 Z2527 113),(R Z5647 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3380,(R Z6418 u101 101),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z6700 u110 110),(R u65 Z31 65)⟩,⟨(R u15 Z762 15),(R Z4536 u96 96),(R (R Z7445 u98 98) u101 101),(R u15 Z762 15)⟩,⟨Z1659,(R Z5146 u96 96),Z1659,Z1659⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z5858,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,Z6855,(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),Z4747,(R Z7684 u110 110),(R Z1074 u86 86)⟩,⟨(R u104 Z2061 104),(R (R Z5367 u86 86) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3080,(R (R Z6063 u70 70) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R Z485 u42 42),Z4106,(R Z7041 u82 82),(R Z485 u42 42)⟩,⟨Z1306,Z4917,Z1306,Z1306⟩,⟨Z2304,(R Z5534 u96 96),Z2304,Z2304⟩,⟨(R u127 Z3250 127),(R Z6230 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4332,(R (R Z7238 u82 82) u98 98),(R u15 Z620 15)⟩,⟨Z1456,(R Z5018 u120 120),Z1456,Z1456⟩,⟨(R u49 Z2545 49),(R Z5702 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R Z6476 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3706,(R Z6744 u110 110),Z88⟩,⟨(R u49 (R u1 Z827 1) 49),Z4576,Z7577,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1783,Z5181,Z1783,Z1783⟩,⟨(R u113 Z2955 113),(R Z5934 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3934,(R (R (R Z6907 u70 70) u82 82) u98 98),(R u15 Z317 15)⟩,⟨(R u88 Z1158 88),(R Z4789 u86 86),(R Z7729 u110 110),(R u88 Z1158 88)⟩,⟨(R u106 Z2112 106),(R Z5396 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3110,(R Z6098 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u106 Z505 106),Z4144,Z7115,(R u106 Z505 106)⟩,⟨Z1337,(R Z4951 u86 86),Z1337,Z1337⟩,⟨(R (R Z2373 u38 38) u42 42),Z5565,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R Z6274 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,Z4384,(R (R (R Z7267 u82 82) u101 101) u108 108),Z669⟩,⟨Z1496,Z5050,Z1496,Z1496⟩,⟨(R u113 Z2633 113),(R Z5730 u96 96),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,Z6522,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3747,Z6784,Z139⟩,⟨(R Z939 u20 20),Z4648,(R Z7611 u101 101),(R Z939 u20 20)⟩,⟨Z1821,(R Z5319 u86 86),Z1821,Z1821⟩,⟨Z2995,Z5980,Z2995,Z2995⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4010,(R Z6959 u70 70),(R (R Z378 u24 24) u40 40)⟩,⟨Z1260,(R Z4838 u96 96),(R Z7782 u108 108),Z1260⟩,⟨Z2197,Z5427,Z2197,Z2197⟩,⟨(R u63 Z3140 63),(R Z6139 u101 101),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4257 u86 86),(R (R Z7178 u82 82) u98 98),(R u79 Z556 79)⟩,⟨Z1387,Z4975,Z1387,Z1387⟩,⟨Z2477,(R Z5604 u96 96),Z2477,Z2477⟩,⟨Z3321,(R Z6319 u101 101),Z3321,Z3321⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z4438,(R Z7338 u108 108),(R (R Z719 u70 70) u110 110)⟩,⟨Z1513,(R Z5084 u86 86),Z1513,Z1513⟩,⟨Z2687,Z5764,Z2687,Z2687⟩,⟨Z3557,(R Z6558 u98 98),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z6656 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z748 79),Z4498,Z7428,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5128,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2814 63),(R Z5825 u120 120),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z184 84),Z3829,Z6830,(R u84 Z184 84)⟩,⟨Z1025,(R Z4728 u120 120),(R Z7649 u98 98),Z1025⟩,⟨Z1977,(R (R Z5349 u86 86) u120 120),Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R (R Z6036 u70 70) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4072,(R (R Z6998 u70 70) u98 98),(R u65 Z447 65)⟩,⟨Z1294,(R Z4898 u120 120),Z1294,Z1294⟩,⟨Z2259,(R Z5510 u96 96),Z2259,Z2259⟩,⟨Z3216,(R Z6198 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z594,(R (R Z4302 u86 86) u120 120),(R (R Z7223 u82 82) u110 110),Z594⟩,⟨Z1423,(R Z5002 u96 96),Z1423,Z1423⟩,⟨(R u113 Z2531 113),(R Z5655 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z6436 u110 110),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R (R Z6714 u70 70) u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R (R Z4542 u96 96) u120 120),(R Z7453 u101 101),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5152,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2912,(R Z5867 u120 120),Z2912,Z2912⟩⟩,⟨⟨Z261,Z3874,(R Z6875 u108 108),Z261⟩,⟨Z1093,(R Z4752 u86 86),(R (R Z7693 u98 98) u110 110),Z1093⟩,⟨(R u104 (R u102 Z2069 102) 104),(R (R Z5372 u86 86) u96 96),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z3087,(R (R Z6071 u70 70) u101 101),Z3087,Z3087⟩⟩,⟨⟨Z491,Z4114,(R Z7052 u82 82),Z491⟩,⟨Z1315,(R Z4937 u86 86),Z1315,Z1315⟩,⟨Z2318,(R (R Z5539 u96 96) u120 120),Z2318,Z2318⟩,⟨(R u127 Z3254 127),Z6242,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4354,(R (R Z7243 u82 82) u108 108),(R u15 Z633 15)⟩,⟨Z1468,Z5031,Z1468,Z1468⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5707,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3462,Z6490,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R Z6753 u82 82),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4580 u120 120),(R Z7584 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1799,Z5185,Z1799,Z1799⟩,⟨Z2965,(R Z5954 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z3978,(R (R Z6914 u70 70) u82 82),(R u79 Z331 79)⟩,⟨Z1168,(R Z4798 u86 86),(R Z7738 u98 98),Z1168⟩,⟨Z2135,(R Z5408 u86 86),Z2135,Z2135⟩,⟨Z3119,(R Z6103 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z518 15),Z4158,(R Z7123 u108 108),(R u15 Z518 15)⟩,⟨Z1341,Z4956,Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5577,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z6284,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z682,Z4404,(R (R Z7286 u82 82) u108 108),Z682⟩,⟨Z1501,(R Z5054 u120 120),Z1501,Z1501⟩,⟨Z2645,(R (R Z5740 u96 96) u120 120),Z2645,Z2645⟩,⟨Z3519,(R (R Z6538 u98 98) u101 101),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3760,Z6792,Z159⟩,⟨(R u84 Z949 84),(R Z4684 u120 120),(R Z7626 u108 108),(R u84 Z949 84)⟩,⟨Z1828,(R Z5327 u86 86),Z1828,Z1828⟩,⟨Z3002,Z5988,Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4028,(R Z6971 u70 70),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1265,(R Z4851 u96 96),(R Z7793 u110 110),Z1265⟩,⟨Z2211,(R Z5443 u96 96),Z2211,Z2211⟩,⟨(R u127 Z3154 127),(R Z6152 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,(R Z4262 u86 86),(R Z7189 u82 82),Z567⟩,⟨Z1392,Z4979,Z1392,Z1392⟩,⟨(R u49 Z2509 49),Z5611,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z6332 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z4452,(R Z7348 u108 108),(R (R Z723 u70 70) u110 110)⟩,⟨Z1517,Z5092,Z1517,Z1517⟩,⟨Z2700,Z5774,Z2700,Z2700⟩,⟨Z3566,(R Z6568 u98 98),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z6672,(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4508,Z7433,(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5136,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2846 127),(R Z5829 u120 120),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z189,Z3842,Z6838,Z189⟩,⟨Z1048,Z4737,(R (R Z7662 u101 101) u108 108),Z1048⟩,⟨(R Z2002 u40 40),(R Z5353 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3057 127),(R Z6050 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4081,(R (R (R Z7011 u70 70) u101 101) u108 108),Z455⟩,⟨Z1298,Z4907,Z1298,Z1298⟩,⟨(R Z2263 u42 42),(R Z5518 u120 120),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3232 63),(R Z6210 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z605,(R Z4312 u86 86),(R (R Z7228 u82 82) u98 98),Z605⟩,⟨Z1430,(R Z5008 u96 96),Z1430,Z1430⟩,⟨(R u113 Z2535 113),(R Z5662 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z6448,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,(R Z6720 u70 70),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R Z4548 u96 96),(R (R Z7464 u101 101) u110 110),(R u79 Z786 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5156,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2930 49),Z5871,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3880,(R Z6889 u70 70),(R Z272 u38 38)⟩,⟨Z1141,Z4764,Z7702,Z1141⟩,⟨Z2083,(R Z5378 u86 86),Z2083,Z2083⟩,⟨Z3092,(R (R Z6083 u70 70) u108 108),Z3092,Z3092⟩⟩,⟨⟨Z497,(R Z4126 u86 86),(R Z7072 u98 98),Z497⟩,⟨Z1321,(R (R Z4941 u86 86) u96 96),Z1321,Z1321⟩,⟨(R Z2344 u110 110),Z5545,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3258 127),Z6250,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4364,(R (R Z7248 u82 82) u98 98),(R u79 Z646 79)⟩,⟨Z1479,Z5042,Z1479,Z1479⟩,⟨(R u49 Z2597 49),(R Z5713 u96 96),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,(R Z6496 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R (R Z6760 u82 82) u110 110),(R u65 Z116 65)⟩,⟨(R Z885 u20 20),Z4630,(R (R Z7592 u98 98) u108 108),(R Z885 u20 20)⟩,⟨Z1810,(R Z5190 u120 120),Z1810,Z1810⟩,⟨(R Z2986 u42 42),(R Z5962 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),Z3992,(R (R Z6922 u70 70) u98 98),(R u79 Z341 79)⟩,⟨Z1235,Z4816,(R (R Z7754 u98 98) u108 108),Z1235⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R Z5412 u86 86) u120 120),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R Z3123 u108 108),Z6112,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4174,(R (R Z7147 u101 101) u108 108),(R u15 Z531 15)⟩,⟨Z1355,Z4964,Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5583,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z6300,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z690,(R Z4412 u120 120),Z7295,Z690⟩,⟨Z1505,(R Z5074 u86 86),Z1505,Z1505⟩,⟨Z2659,(R Z5746 u96 96),Z2659,Z2659⟩,⟨Z3528,(R Z6547 u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3764,Z6809,(R Z165 u20 20)⟩,⟨Z969,Z4696,(R Z7633 u98 98),Z969⟩,⟨Z1838,(R Z5332 u86 86),Z1838,Z1838⟩,⟨Z3006,Z5996,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z411 1),Z4036,(R (R Z6977 u70 70) u108 108),(R u1 Z411 1)⟩,⟨Z1274,(R Z4858 u96 96),(R (R Z7833 u108 108) u110 110),Z1274⟩,⟨Z2230,(R Z5462 u96 96),Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R Z6172 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,(R (R Z4270 u86 86) u96 96),(R Z7193 u82 82),Z580⟩,⟨Z1397,Z4985,Z1397,Z1397⟩,⟨(R u49 Z2515 49),Z5616,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,Z6402,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),Z4462,(R Z7359 u98 98),(R u15 Z730 15)⟩,⟨Z1522,Z5105,Z1522,Z1522⟩,⟨(R u49 Z2719 49),Z5778,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3578,Z6590,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R Z6680 u108 108),(R u65 Z27 65)⟩,⟨Z758,(R Z4522 u96 96),(R Z7440 u110 110),Z758⟩,⟨(R Z1628 u24 24),(R Z5142 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z2852 127),(R Z5854 u120 120),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,(R Z6845 u98 98),(R u1 Z206 1)⟩,⟨Z1069,Z4741,(R (R Z7678 u108 108) u110 110),Z1069⟩,⟨(R Z2029 u101 101),(R Z5361 u86 86),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z3068,(R Z6056 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R Z481 u42 42),Z4098,(R (R Z7030 u70 70) u108 108),(R Z481 u42 42)⟩,⟨Z1302,Z4911,Z1302,Z1302⟩,⟨Z2300,Z5528,Z2300,Z2300⟩,⟨(R u63 Z3244 63),(R (R Z6219 u82 82) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4322,(R (R Z7233 u82 82) u108 108),(R Z615 u108 108)⟩,⟨(R u84 Z1440 84),Z5013,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2540 113),Z5681,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3434,Z6460,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R (R Z6727 u70 70) u110 110),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),Z4560,Z7567,(R u79 Z793 79)⟩,⟨Z1765,Z5171,Z1765,Z1765⟩,⟨(R u113 Z2946 113),(R Z5887 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R (R Z6901 u70 70) u82 82),(R u15 Z308 15)⟩,⟨(R Z1153 u24 24),(R Z4785 u86 86),(R (R Z7723 u108 108) u110 110),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),(R Z5392 u86 86),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3099,(R (R Z6088 u70 70) u110 110),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z501 106),Z4134,Z7107,(R u106 Z501 106)⟩,⟨Z1330,(R Z4947 u86 86),Z1330,Z1330⟩,⟨Z2358,Z5549,Z2358,Z2358⟩,⟨(R u127 Z3263 127),Z6258,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4376,(R (R Z7256 u82 82) u98 98),(R u79 Z657 79)⟩,⟨Z1490,Z5046,Z1490,Z1490⟩,⟨(R u113 Z2622 113),(R Z5726 u96 96),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3493,Z6512,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z6774 u108 108),(R u65 Z127 65)⟩,⟨Z889,(R Z4638 u120 120),(R Z7601 u110 110),Z889⟩,⟨Z1815,(R Z5314 u86 86),Z1815,Z1815⟩,⟨(R Z2990 u42 42),Z5968,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z353,Z4002,(R (R Z6938 u70 70) u101 101),Z353⟩,⟨Z1247,Z4824,(R (R Z7763 u98 98) u110 110),Z1247⟩,⟨Z2189,(R (R Z5416 u86 86) u120 120),Z2189,Z2189⟩,⟨(R u63 Z3127 63),(R Z6130 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4184,(R Z7173 u82 82),(R u79 Z545 79)⟩,⟨Z1369,Z4969,Z1369,Z1369⟩,⟨Z2466,Z5596,Z2466,Z2466⟩,⟨Z3317,(R Z6311 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z695,Z4422,(R Z7302 u108 108),Z695⟩,⟨Z1509,(R Z5078 u86 86),Z1509,Z1509⟩,⟨(R Z2671 u20 20),(R (R Z5750 u96 96) u120 120),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3542,(R (R Z6551 u98 98) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3773,Z6817,(R u84 Z173 84)⟩,⟨(R u84 Z1004 84),Z4708,(R Z7638 u108 108),(R u84 Z1004 84)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5337 u86 86) u120 120),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u106 Z3010 106),Z6020,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4044,(R (R Z6982 u70 70) u98 98),(R u1 Z423 1)⟩,⟨Z1286,Z4867,(R Z7847 u108 108),Z1286⟩,⟨(R Z2240 u108 108),(R Z5470 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3196,(R Z6184 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z585,(R Z4282 u86 86),(R Z7199 u82 82),Z585⟩,⟨Z1404,Z4989,Z1404,Z1404⟩,⟨(R u49 Z2520 49),Z5639,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3359,(R Z6410 u98 98),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z739 15),(R Z4472 u96 96),(R Z7389 u108 108),(R u15 Z739 15)⟩,⟨Z1545,Z5111,Z1545,Z1545⟩,⟨(R u113 Z2739 113),Z5782,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3589,(R (R Z6612 u101 101) u108 108),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37515 ok37515)
