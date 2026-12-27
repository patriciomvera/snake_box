import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s34241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 8707908145663846449220) (lf 57349)) (node (lf 1319069) (lf 7084333429808762830864) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 8855401025763917086774) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860028488) (lf 7748515293456293724172) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 963856087936040988) (lf 130303739125901) (lf 130303739125901)) (node (lf 131955422773448) (lf 9150566961834990714964) (lf 131955422773448) (lf 131955422773448)) (node (lf 16040911055) (lf 107763280150566) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3309941) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 837764093791649836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 14967079004) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130743) (lf 13154058308) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 107214866579514) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 1080959575597350958) (lf 1564847) (lf 1564847)) (node (lf 193520221224992) (lf 13288128520) (lf 193520221224992) (lf 193520221224992)) (node (lf 1153058959399813308) (lf 1098976173398622258) (lf 1153058959399813308) (lf 1153058959399813308)))) (node (node (node (lf 1204363) (lf 3309863) (lf 945866978328461386) (lf 1204363)) (node (lf 10847144912192639614982) (lf 9150404794865009737744) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233316286277107722) (lf 900825483691229248) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712016073) (lf 1062963870664851468) (lf 16712016073) (lf 16712016073))) (node (node (lf 86321394720901) (lf 3195219) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 7822284264148849655836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361361107) (lf 990896930777956364) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507057856721) (lf 13960036394) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981059645083369476) (lf 109964249595939) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711688377) (lf 8855337969871575646252) (lf 16711688377) (lf 16711688377)) (node (lf 5973401685) (lf 1099000916571226162) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445950943288) (lf 127556905664586) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230805) (lf 1116999922857476160) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 1116992771199516724) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1098976173398310920) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 8707746009480191049784) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1613957) (lf 3227955) (lf 9003002015344788996178) (lf 1613957)) (node (lf 58827831877675) (lf 8855391997673941401616) (lf 58827831877675) (lf 58827831877675)) (node (lf 59929625468997) (lf 9150566950839874437184) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 107762072190996) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239495) (lf 3440993) (lf 3154239495) (lf 3154239495)) (node (lf 133053122240658) (lf 9150512887853136592924) (lf 133053122240658) (lf 133053122240658)) (node (lf 48933972369429) (lf 12819152934) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 13960101938) (lf 16443662547) (lf 16443662547))) (node (node (lf 1499287) (lf 864785690951942188) (lf 1499287) (lf 1499287)) (node (lf 7010609527555859234970) (lf 9150566939844758159404) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12765696388745191309338) (lf 122609506795594) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056315) (lf 15838576728) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 1080977173353726030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026930679425286276) (lf 109956263641140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 127550328864776) (lf 16443580645) (lf 16443580645)) (node (lf 1056833) (lf 1044949475376562236) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1188989884648439812) (lf 3440961) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1053944579064430763) (lf 783712100559470620) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912858300615) (lf 1117005965339246668) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057823917) (lf 7231970434992514236436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1224996691971784716) (lf 3178861) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11363716799950966136852) (lf 837764092583641132) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135043605) (lf 1062972119015325738) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 129754720993336) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1946378259) (lf 1116999921649516590) (lf 1946378259) (lf 1946378259)) (node (lf 11658617006051033448476) (lf 7822257252446690033710) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241820749) (lf 129757338239064) (lf 6241820749) (lf 6241820749)) (node (lf 16846266589) (lf 9002902918560800620594) (lf 16846266589) (lf 16846266589))) (node (node (lf 1269903) (lf 7379400270195359711248) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 1117010363385823284) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 9395961868) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 8560199085085080240196) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548869) (lf 3326229) (lf 8117477228414757322822) (lf 548869)) (node (lf 1581217) (lf 9150368766067990708240) (lf 1581217) (lf 1581217)) (node (lf 128107132035271) (lf 7379562422871689527354) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915977) (lf 8707745985290935238668) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 15944059559941) (lf 3293515) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877763674252) (lf 7084369465202851627036) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1080978823360086160) (lf 122608700391487) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1974385) (lf 115459861659686) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 7379562415175108132908) (lf 66524279136309) (lf 66524279136309)) (node (lf 48934106587207) (lf 15838576703) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 134153572876356) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537050976269) (lf 1116999922454822970) (lf 33537050976269) (lf 33537050976269)) (node (lf 96718788228421268288241696) (lf 8043735274921919152174) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 720904) (lf 843877) (lf 843877)) (node (lf 1056887) (lf 7305757431078695960632) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3244331) (lf 8560280153176907939914) (lf 1089541)) (node (lf 12282290311) (lf 7822284257551779889168) (lf 12282290311) (lf 12282290311)) (node (lf 129206509461643) (lf 927847081589702720) (lf 129206509461643) (lf 129206509461643)) (node (lf 7315742795) (lf 990868890010189836) (lf 7315742795) (lf 7315742795))) (node (node (lf 6346382602072256233604) (lf 3408215) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 30240126951443) (lf 9150449837458353291292) (lf 30240126951443) (lf 30240126951443)) (node (lf 120410953375891) (lf 14966489108) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 129753781469226) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108525670547) (lf 1080971122617221136) (lf 117108525670547) (lf 117108525670547)) (node (lf 67624059232307) (lf 963864884029259820) (lf 67624059232307) (lf 67624059232307)) (node (lf 66526426882121) (lf 1004413780731969604) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955257345633878072) (lf 1704024) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88521223348365) (lf 1117002671837872200) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 954865381221548084) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 891816085010481160) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 7305793462074738245692) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 1098999263142838360) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 774704901304713244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285601153092) (lf 981894675969966152) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9224444023324234301610) (lf 115458653700116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3539297) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 9150539909450900865052) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135158341) (lf 1004423674323501094) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 127555295051826) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 963877534184423468) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 864786790262145070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003407855819) (lf 1004423676739420234) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056435) (lf 134155183489116) (lf 2056435) (lf 2056435))) (node (node (lf 270351) (lf 1080980471888609364) (lf 270351) (lf 270351)) (node (lf 47834058006599) (lf 113254932774964) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 8559955859918876213260) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 1098981670956761148) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 1417261) (lf 783712102170083356) (lf 1417261) (lf 1417261)) (node (lf 114912858267791) (lf 1117009263874179148) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 882786896731209748) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817677) (lf 3309933) (lf 114909770817677) (lf 114909770817677)) (node (lf 65424767508519) (lf 927836086473228332) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330785989) (lf 12819333180) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641205973) (lf 111063291478076) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 6107389979) (lf 5100699683) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 7379562416274619760686) (lf 12685107357) (lf 12685107357)) (node (lf 12839352759550854397980) (lf 1099008066416705644) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17248985309) (lf 8560199075189475590194) (lf 17248985309) (lf 17248985309))) (node (node (lf 1564823) (lf 6420241635954756255760) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 864791189114060854) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 134149814779916) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 1062963874422947908) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 1044943972181147718) (lf 77978150488493595035746308)) (node (lf 417827) (lf 900799095143563280) (lf 417827) (lf 417827)) (node (lf 127556839325892) (lf 9150449853951027707962) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789388489) (lf 8707754992490189996044) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217805837) (lf 3490125) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 7084387479601361141788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 122608700391432) (lf 63228026216531) (lf 63228026216531)) (node (lf 1657386792662171752) (lf 129753513033766) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 12618104419557713690646) (lf 16376389748) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528440295513) (lf 13288276038) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85835946946058649289785356) (lf 107215269232704) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151800) (lf 8855419035764380090414) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843811) (lf 16375513096) (lf 843811) (lf 843811)) (node (lf 974959) (lf 846777890921480248) (lf 974959) (lf 974959)))) (node (node (node (lf 1409392645) (lf 3391789) (lf 127557308317784) (lf 1409392645)) (node (lf 1035927981531652230) (lf 9150485859658302554128) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173196812426) (lf 1080969471202000960) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255266891) (lf 8707854071681992327180) (lf 8255266891) (lf 8255266891))) (node (node (lf 774704907278172292) (lf 3359067) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 92487031301390908245950482) (lf 9150485866255372320796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8043744303020015894674) (lf 1004413777510744084) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011597586640) (lf 8560172049193664806954) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 954848892909928580) (lf 107212853313564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949035) (lf 8855364991469339918380) (lf 67623924949035) (lf 67623924949035)) (node (lf 12691900403601495457864) (lf 1062972120760156228) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303956283577) (lf 16376266868) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121508719763613) (lf 116561319460940) (lf 121508719763613) (lf 121508719763613)) (node (lf 97926090784102505085681668) (lf 900825483422728244) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 990899676335603720) (lf 1876069) (lf 1876069)) (node (lf 1827007) (lf 8117450201319434911804) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 9003074085033454960744) (lf 13355835527)) (node (lf 96218878664843) (lf 7379472334386467536924) (lf 96218878664843) (lf 96218878664843)) (node (lf 12249124504285601103884) (lf 8043735289215570313288) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129722662989) (lf 129752305074196) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745222791) (lf 3260771) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 783720896652492844) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672078421) (lf 14966669354) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 107764488110136) (lf 2007157) (lf 2007157))) (node (node (lf 12416458901) (lf 864786790262095907) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026781) (lf 963865983540690990) (lf 35738222026781) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 14966980696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 6936804531906789441586) (lf 16846315739) (lf 16846315739))) (node (node (lf 516111) (lf 1117010368419266646) (lf 516111) (lf 516111)) (node (lf 98531217785703672605851654) (lf 131948912148532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876165) (lf 97865930522636) (lf 1876165) (lf 1876165)) (node (lf 3187075) (lf 7453376426261984362564) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 3260741) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 8855220867485170778140) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 1117012562409111628) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 945837291514511380) (lf 7584210991) (lf 7584210991))) (node (node (lf 936836693155233932) (lf 3441009) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 1080958476085526572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 13557555274) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147507) (lf 120958896275516) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698127515) (lf 116561319460916) (lf 14698127515) (lf 14698127515)) (node (lf 864795044787617948) (lf 8855301942174068244526) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 14832803997) (lf 1044916484389896200) (lf 14832803997) (lf 14832803997)) (node (lf 17248788669) (lf 990906279176929330) (lf 17248788669) (lf 17248788669))) (node (node (lf 8191210140627507527822) (lf 7379472327789397770256) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933166964805) (lf 9150449851752004452406) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 8117396131735627300876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 9002956971651933814852) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 114362766000202) (lf 1597573)) (node (lf 1368103) (lf 981863889644191760) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 963872580610654266) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241481) (lf 8117477196528920117260) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017453136398098436) (lf 3457359) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403384971407) (lf 8855274910680699322396) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 134155384815624) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192107241) (lf 103365502009386) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190509587) (lf 3408255) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622839) (lf 7600959372857044434988) (lf 16711622839) (lf 16711622839)) (node (lf 999917328870719638) (lf 1004418177570586674) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305946681) (lf 134153707094086) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663780156267462668) (lf 954870336271843392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1597507) (lf 900819985864507444) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 945853783786012680) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 9002857885863061717048) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1155205) (lf 3506479) (lf 990907372917162066) (lf 1155205)) (node (lf 1908921) (lf 1116971880478769168) (lf 1908921) (lf 1908921)) (node (lf 42336231399437) (lf 8043735284817523802176) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 93468420816916) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973575) (lf 3277149) (lf 1140973575) (lf 1140973575)) (node (lf 133602945163411) (lf 981870486714155036) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 1004423673115541524) (lf 1744981) (lf 1744981)) (node (lf 8255332435) (lf 103366038880306) (lf 8255332435) (lf 8255332435))) (node (node (lf 5838659591) (lf 963877533110681628) (lf 5838659591) (lf 5838659591)) (node (lf 103916399648939) (lf 9150539918246993887276) (lf 103916399648939) (lf 103916399648939)) (node (lf 51133398212635) (lf 122608834773062) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284664) (lf 129756465823826) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730829) (lf 136347495530531) (lf 121508719730829) (lf 121508719730829)) (node (lf 125908377215173) (lf 963875879145439284) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 13959364616) (lf 7852630117) (lf 7852630117)) (node (lf 1056889) (lf 8560181066288524214332) (lf 1056889) (lf 1056889)))) (node (node (node (lf 891803995751956615) (lf 3277117) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 129204227498123) (lf 7895981168451274506268) (lf 129204227498123) (lf 129204227498123)) (node (lf 1504262753983479878) (lf 9150548940839411433544) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16175177963) (lf 801722103438393364) (lf 16175177963) (lf 16175177963))) (node (node (lf 1187857) (lf 3211625) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 783720898263105580) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327403610133) (lf 1004413778987139114) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434528969722038816768052) (lf 115461069619256) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12349259924) (lf 954870335063883822) (lf 12349259924) (lf 12349259924)) (node (lf 35738221977645) (lf 7822239238048180518958) (lf 35738221977645) (lf 35738221977645)) (node (lf 6241869909) (lf 1062972121699680338) (lf 6241869909) (lf 6241869909)) (node (lf 16846119099) (lf 7453376416366379712562) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319055) (lf 6346382602065745772560) (lf 1319055) (lf 1319055)) (node (lf 113812943986823) (lf 981901273039798324) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 108861046964236) (lf 7047274567) (lf 7047274567)) (node (lf 3293443) (lf 936859786321412164) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13624270987) (lf 3211591) (lf 13624270987) (lf 13624270987)) (node (lf 1351139265865949196) (lf 864776894657495068) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 132505178595529) (lf 8043744303011894837332) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194319) (lf 8560280123490093989908) (lf 16175194319) (lf 16175194319))) (node (node (lf 1543675923) (lf 3539313) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 819749695282135084) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206549) (lf 14966997074) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986667575) (lf 108864805060676) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 900827140072210486) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 927837185985052718) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 11945787400) (lf 1827023) (lf 1827023)) (node (lf 15906611389) (lf 8560235103986494619698) (lf 15906611389) (lf 15906611389))) (node (node (lf 270365) (lf 8855211853688846254096) (lf 270365) (lf 270365)) (node (lf 48933166964745) (lf 1116992771199696950) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 7748479264659274694668) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 1098986069003272260) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 90117) (lf 3227925) (lf 9003056050843736145988) (lf 90117)) (node (lf 10805813393) (lf 783705505100316688) (lf 10805813393) (lf 10805813393)) (node (lf 57730333745161) (lf 9150548930943806783542) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 882782498684698636) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 12684992653) (lf 981870486713958428) (lf 12684992653) (lf 12684992653)) (node (lf 114912791167120) (lf 9150666041026793046100) (lf 114912791167120) (lf 114912791167120)) (node (lf 16040911023) (lf 108862791794726) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 3342709) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 7822257251347178405932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 15570108479) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880279) (lf 120959433146436) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537051025429) (lf 954870335869190202) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581121) (lf 1116988373153185838) (lf 1581121) (lf 1581121)) (node (lf 1585337443753328672) (lf 13556596744) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1126034063100707004) (lf 8560280139982768406578) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 1597579) (lf 3326247) (lf 8117513259410799607882) (lf 1597579)) (node (lf 12282355879) (lf 7084387473004291375120) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 7822320312737077985344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063176) (lf 8560235083095773691916) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95117487743109) (lf 3277139) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 7896071240443822080028) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 1004393986301149204) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303419347153) (lf 11409227818) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 83418980840616371454885892) (lf 878307490117713936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 2039993) (lf 9150485875051465343020) (lf 2039993) (lf 2039993)) (node (lf 66526426882133) (lf 1099000916973879352) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445950812216) (lf 129755928952906) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914386186381) (lf 109964249628744) (lf 103914386186381) (lf 103914386186381)) (node (lf 1614019) (lf 864793387331960884) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 882806686598234120) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 8707773031077955321912) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1105927) (lf 3424565) (lf 9003074072938827055186) (lf 1105927)) (node (lf 32438747488267) (lf 9150539902853831098384) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132458639373) (lf 9150666030031676768320) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 108861583835156) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3473761) (lf 5301985295) (lf 5301985295)) (node (lf 133053390676114) (lf 7896161312436369653788) (lf 133053390676114) (lf 133053390676114)) (node (lf 51132995625029) (lf 1004410480183771174) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 115460666966066) (lf 16443662515) (lf 16443662515))) (node (node (lf 1761431) (lf 878307491996762156) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 9150666019036560490540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439179) (lf 1004418179181199434) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 16375513176) (lf 8255332411) (lf 8255332411))) (node (node (lf 8117414155484147122316) (lf 1117005970372755534) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670170696942895236) (lf 954873077803057204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1044956066809085960) (lf 15638241477) (lf 15638241477)) (node (lf 2105593) (lf 1098992670905106492) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1188989885118226438) (lf 3473729) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1053937981860438154) (lf 6862972507520915324956) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 131405666967755) (lf 963886874261880908) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177901) (lf 846758099712180244) (lf 16175177901) (lf 16175177901))) (node (node (lf 1224996691971784712) (lf 3195245) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 864785690750517292) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1099000916034355242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 134152767569976) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959660571) (lf 107214866432052) (lf 3959660571) (lf 3959660571)) (node (lf 12953559227) (lf 8043618181331607306286) (lf 12953559227) (lf 12953559227)) (node (lf 6241820701) (lf 134155384815704) (lf 6241820701) (lf 6241820701)) (node (lf 16846266557) (lf 936859785113452594) (lf 16846266557) (lf 16846266557))) (node (node (lf 1564827) (lf 702640711807500304) (lf 1564827) (lf 1564827)) (node (lf 127007486173319) (lf 1117012562409111604) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257863) (lf 120955675049996) (lf 15638257863) (lf 15638257863)) (node (lf 3383707) (lf 8707773037675025088580) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 90119) (lf 3375389) (lf 8707773038774536716358) (lf 90119)) (node (lf 12953329809) (lf 819734300642934800) (lf 12953329809) (lf 12953329809)) (node (lf 128107132035269) (lf 864793388137316410) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016103) (lf 7453376395475658784780) (lf 16712016103) (lf 16712016103))) (node (node (lf 24740957921293) (lf 3375437) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 819740899189112860) (lf 1433647) (lf 1433647)) (node (lf 131955422724240) (lf 134155384815679) (lf 131955422724240) (lf 131955422724240)) (node (lf 62129856946281) (lf 11140792358) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 864785691555921964) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426915254343) (lf 15839256684) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 111063962566726) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237020685) (lf 900827140743299136) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664705601568) (lf 8855392014166615818286) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 14764703752) (lf 876645) (lf 876645)) (node (lf 1056879) (lf 7453331383668640809016) (lf 1056879) (lf 1056879)))) (node (node (node (lf 872488965) (lf 3260715) (lf 8707854105766852788298) (lf 872488965)) (node (lf 15503646887) (lf 9150449830861283524624) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173398212802) (lf 954868679756578880) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742763) (lf 1044912086343942156) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3424599) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 32439150206995) (lf 900805692481929244) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605092909203) (lf 1004400583371014164) (lf 133605092909203) (lf 133605092909203)) (node (lf 1085498367919587536) (lf 134151828045866) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10537312389) (lf 1116999919636250640) (lf 10537312389) (lf 10537312389)) (node (lf 33539064422427) (lf 981879282807177260) (lf 33539064422427) (lf 33539064422427)) (node (lf 5973385289) (lf 1004418178778546244) (lf 5973385289) (lf 5973385289)) (node (lf 136905775554793) (lf 14765654108) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 103914654638229) (lf 113262784528460) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 963872580610506804) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 103359999082504) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 7453367414664683094076) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3309881) (lf 1099005860212703320) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 6715389547731715719196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249052438445024641036) (lf 1117002666804346952) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1941613) (lf 9932832788) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3162467) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 8043744272225569259548) (lf 64325255864371) (lf 64325255864371)) (node (lf 46734814781461) (lf 1062972118746890278) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 129754318340146) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 1080971124496269356) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 900815587817979950) (lf 1548349) (lf 1548349)) (node (lf 120410684874907) (lf 1062972121162809418) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056427) (lf 129757942218856) (lf 2056427) (lf 2056427))) (node (node (lf 221207) (lf 1117009268907638868) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 116553870311476) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941733) (lf 91268860657676) (lf 1941733) (lf 1941733)) (node (lf 17249018049) (lf 8560280145480326545468) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 5033271307) (lf 3178821) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898317) (lf 7600842270470639566876) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405532717255) (lf 981902372551442508) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211051) (lf 8117450179329202356244) (lf 7584211051) (lf 7584211051))) (node (node (lf 87970662170764) (lf 3342701) (lf 87970662170764) (lf 87970662170764)) (node (lf 65424767508503) (lf 954857684640104492) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206611) (lf 14966816828) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443547861) (lf 13960183868) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537361555) (lf 5100822580) (lf 10537361555) (lf 10537361555)) (node (lf 12953559213) (lf 864786791067549742) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 9395339272) (lf 14832853205) (lf 14832853205)) (node (lf 17248985277) (lf 9002920932959310135346) (lf 17248985277) (lf 17248985277))) (node (node (lf 1826967) (lf 774698304234946576) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 7822284278442500816950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 6789203536828359393292) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 945863679793578052) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 8560280150977884684358) (lf 1106053)) (node (lf 1417349) (lf 79169937899536) (lf 1417349) (lf 1417349)) (node (lf 127557309112518) (lf 900822185156345914) (lf 127557309112518) (lf 127557309112518)) (node (lf 16175145189) (lf 936859782563315724) (lf 16175145189) (lf 16175145189))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567594819598) (lf 7379535384781250838556) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 122609103093768) (lf 50033618214931) (lf 50033618214931)) (node (lf 1657395039200723052) (lf 134151559610406) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 8855301941074556616748) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 860290894866645042) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 120959567364166) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 85837127537679366701088780) (lf 927848738507571264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9445602264933595545760) (lf 9150666020136072118318) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942187) (lf 891810587452260360) (lf 942187) (lf 942187)) (node (lf 14093889000144529899582) (lf 8117414170323392626744) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 1044956073788506204) (lf 4630618117)) (node (lf 1515687) (lf 954842291477512208) (lf 1515687) (lf 1515687)) (node (lf 8634058124478159274122) (lf 1116998268757835840) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266859) (lf 9003001976861882023948) (lf 8255266859) (lf 8255266859))) (node (node (lf 774704907479523460) (lf 3391835) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 92487031319405306755432466) (lf 927827290380402716) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929188018558074372242) (lf 122609506353172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1990771) (lf 8117477213021594533930) (lf 1990771) (lf 1990771))) (node (node (lf 1237015) (lf 954848888546943004) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 9150512896649229615148) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1794139) (lf 1099000917779185732) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 14093582418) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 103914386137229) (lf 117660831105100) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681079912863791333380) (lf 105558217064500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 108857557303304) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 8560172059089269456956) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 11208417415) (lf 11208417415)) (node (lf 129204361732267) (lf 774704902915325980) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 8855392028460266979400) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 134150351650836) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13892706439) (lf 3309923) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286613) (lf 6862972516317008347180) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133264076821) (lf 1004400584847409194) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528305913909) (lf 108863999754296) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101165808402580) (lf 864786790463569966) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064504365) (lf 1080959575597154350) (lf 33539064504365) (lf 33539064504365)) (node (lf 9224371956933029609626) (lf 120960239263836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 936849889508655154) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551816850932691550222) (lf 1080983770423492698) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 98531217821732469624815622) (lf 136347495530548) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 101164465455116) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 891820484265033796) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 1351112876580225036) (lf 9150368772665060474908) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8781650092566125297806) (lf 1117024657037197388) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 8117513229723985657876) (lf 7449731119) (lf 7449731119))) (node (node (lf 114359947894926) (lf 3457393) (lf 114359947894926) (lf 114359947894926)) (node (lf 93696104730989123407757334) (lf 1116987273641361452) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470319253) (lf 14966931530) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147479) (lf 127555966140476) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 117660831105076) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 9150449847353957941294) (lf 532543) (lf 532543)) (node (lf 121510666338460) (lf 11140382728) (lf 121510666338460) (lf 121510666338460)) (node (lf 16443613405) (lf 1044949474705473586) (lf 16443613405) (lf 16443613405))) (node (node (lf 1318945) (lf 774698305845559312) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 7822320307239519846454) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 8707691942095406694412) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 990899676335767620) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 990906280787542090) (lf 1138823)) (node (lf 30239724199943) (lf 1080943082922737680) (lf 30239724199943) (lf 30239724199943)) (node (lf 50032947060747) (lf 981886979388571706) (lf 50032947060747) (lf 50032947060747)) (node (lf 136905372803273) (lf 8707773006888699510796) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 86321394720907) (lf 3490127) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384938639) (lf 9150422815860589019164) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 9395757068) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107217) (lf 107763548586026) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139004465157) (lf 3506559) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711622839) (lf 7822320301741961707564) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568553951382) (lf 122607492595762) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926621024345) (lf 13960298570) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 85837127663781805736230924) (lf 963877535526600768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 100060658843700) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 97862440861704) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 7305793459875714990136) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221601413) (lf 3522863) (lf 1062964968028831826) (lf 13221601413)) (node (lf 15570763942) (lf 7822347307946563190800) (lf 15570763942) (lf 15570763942)) (node (lf 59929625469003) (lf 8855392024062220468288) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726091) (lf 97866467393556) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154255887) (lf 3318163) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 1080949679992700956) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133264076883) (lf 1062972117538930708) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 107764085456946) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838921751) (lf 1080971123422527516) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 8855401020266358947884) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191374922) (lf 1004423676470984774) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1121531563521933496) (lf 134154512400466) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6936696433977169445004) (lf 136347495530563) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 117111478853765) (lf 981890277923356724) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 127557308317704) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 7748542341442337062972) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 40133315338245) (lf 3350935) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816082649227) (lf 8043555121041219354652) (lf 102816082649227) (lf 102816082649227)) (node (lf 1504245711217672206) (lf 9150566955237920948296) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 132507057873069) (lf 8117369114535909539860) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 3228009) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363464596172608782356) (lf 7822203208151649861676) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 64327672045637) (lf 1004418177033715754) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724904574675183108148) (lf 12348751928) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12349341846) (lf 963865983540641827) (lf 12349341846) (lf 12349341846)) (node (lf 35738221977629) (lf 7084387489496965791790) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241869901) (lf 1099000918718709842) (lf 6241869901) (lf 6241869901)) (node (lf 16846332141) (lf 891810588660383794) (lf 16846332141) (lf 16846332141))) (node (node (lf 1564833) (lf 6420169578360718196752) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 1080980466318344244) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 111060070252556) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 7748542345840383574084) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11476885643) (lf 3260743) (lf 11476885643) (lf 11476885643)) (node (lf 12684992683) (lf 900805692213329948) (lf 12684992683) (lf 12684992683)) (node (lf 114912858284177) (lf 8855401042256591503444) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194287) (lf 97867675353126) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3178869) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 8855256905078282829868) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 1564760) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130803) (lf 111063828348996) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698373275) (lf 954870335600754742) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 954858784151928878) (lf 1581247) (lf 1581247)) (node (lf 8657805401) (lf 12348489736) (lf 8657805401) (lf 8657805401)) (node (lf 1153058959936815324) (lf 9002956961756329164850) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 4362346513) (lf 9150359758868735950864) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 8043735279319965663286) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 7305793435686459179020) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490065) (lf 8560280149878373056580) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 9003074065242245660740) (lf 155653)) (node (lf 12953329821) (lf 7822203192758487072784) (lf 12953329821) (lf 12953329821)) (node (lf 114912455614661) (lf 9150566945342316298294) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 8117450174931155845132) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 15944059559947) (lf 3244363) (lf 15944059559947) (lf 15944059559947)) (node (lf 15906349229) (lf 1080949679992504348) (lf 15906349229) (lf 15906349229)) (node (lf 1080978823360086160) (lf 9150566962934502342742) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16040714415) (lf 111061815083046) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 8855274919476792344620) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 15570821224) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880247) (lf 127556503011396) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237069845) (lf 963877535123947578) (lf 51129237069845) (lf 51129237069845)) (node (lf 11806208975238779568160) (lf 7822347324439237607470) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 193522637176864) (lf 1703944) (lf 193522637176864) (lf 193522637176864)) (node (lf 1153055660864929980) (lf 9003001997752602951730) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 1597587) (lf 3162411) (lf 8707809069770579001418) (lf 1597587)) (node (lf 11745419399) (lf 7822257235954015617040) (lf 11745419399) (lf 11745419399)) (node (lf 129207314800843) (lf 7896107289032050409536) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 8707809035685718540300) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 3342675) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466419) (lf 8043645193033766928412) (lf 1466419) (lf 1466419)) (node (lf 133604958691475) (lf 1004396185324437524) (lf 133604958691475) (lf 133604958691475)) (node (lf 141303419314385) (lf 120957688315946) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10537312403) (lf 107212048007184) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 927836086473424940) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 122608163684412) (lf 5973401673) (lf 5973401673)) (node (lf 113643491687329514818043960) (lf 134153975529546) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506572230797) (lf 954873085252239432) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 900822184887795764) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 891813885987192840) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 1098992670636671032) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1044956066809086040) (lf 1006706695)) (node (lf 90067113590792198824411146) (lf 9150548910053085855760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928551661581) (lf 954873077803089992) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 111060607123476) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3490145) (lf 9731956875) (lf 9731956875)) (node (lf 1089973376620322962) (lf 8043735265026314502172) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045651) (lf 1004411579695415334) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 11946098738) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 107213927055404) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 819750793317351470) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139091) (lf 122609103208522) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255266907) (lf 127558113624156) (lf 8255266907) (lf 8255266907))) (node (node (lf 8117414157133615890572) (lf 963886881576763476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276495052932) (lf 963880277192015924) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908965) (lf 1099005860212703240) (lf 1908965) (lf 1908965)) (node (lf 2105585) (lf 990895278289256508) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1188989885118226436) (lf 3506497) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1053944578930204810) (lf 7084333436405832597532) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858300559) (lf 981901273039798348) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676909) (lf 9002857866071852417044) (lf 15906676909) (lf 15906676909))) (node (node (lf 1224996691971768328) (lf 3244397) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772796967) (lf 900814488306352172) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 12819251250) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114405) (lf 107764756545596) (lf 16712114405) (lf 16712114405))) (node (node (lf 6107144219) (lf 107215269134388) (lf 6107144219) (lf 6107144219)) (node (lf 103916399599773) (lf 8855274920576303972398) (lf 103916399599773) (lf 103916399599773)) (node (lf 6241755165) (lf 1062972122370768988) (lf 6241755165) (lf 6241755165)) (node (lf 16846135485) (lf 909824987169898546) (lf 16846135485) (lf 16846135485))) (node (node (lf 1826971) (lf 7822122127965194256400) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 1117024657037197364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257831) (lf 127552744914956) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 114362363347012) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155655) (lf 3391773) (lf 114362497564742) (lf 155655)) (node (lf 319523) (lf 837748699420852240) (lf 319523) (lf 319523)) (node (lf 114362699792580) (lf 7822284280641524072506) (lf 114362699792580) (lf 114362699792580)) (node (lf 15638257865) (lf 936857583540027404) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143965709) (lf 3391821) (lf 42333143965709) (lf 42333143965709)) (node (lf 25841409253391) (lf 7822239228152575868956) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728595) (lf 122605478772744) (lf 1728595) (lf 1728595)) (node (lf 70926084186217) (lf 120957419880486) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023605) (lf 7600923344060025405484) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106488855) (lf 15839518828) (lf 48934106488855) (lf 48934106488855)) (node (lf 9150697582724241866934) (lf 13960265798) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569877) (lf 105558217064483) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705568800) (lf 9150539919346505515054) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876647) (lf 15570108424) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 936852088934596664) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 8707908148962381332554) (lf 1409359877)) (node (lf 15503515783) (lf 900799095412162576) (lf 15503515783) (lf 15503515783)) (node (lf 981897982089117834) (lf 963875879145537600) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449960523) (lf 1062926485121859596) (lf 7449960523) (lf 7449960523))) (node (node (lf 774698310208405636) (lf 3178841) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 63225878454323) (lf 7822320292945868685340) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361344659) (lf 1004410478975811604) (lf 133605361344659) (lf 133605361344659)) (node (lf 1153054011731837136) (lf 801734198066298922) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14295474325) (lf 878307490923020316) (lf 14295474325) (lf 14295474325)) (node (lf 67624059232299) (lf 1080958476085723180) (lf 67624059232299) (lf 67624059232299)) (node (lf 8120901717) (lf 122608700555332) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554745) (lf 15570960488) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506840682645) (lf 116553870311459) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734412161093) (lf 1080966172666970164) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1044938474622779400) (lf 1990851) (lf 1990851)) (node (lf 1958111) (lf 7748515319844572790844) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3326265) (lf 1099008059235991640) (lf 4765048839)) (node (lf 90068884532267569981440010) (lf 6862963500321660567580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124496039062568972) (lf 9150512912042392404040) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722712109) (lf 120956211920916) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11745222795) (lf 3195235) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 9150548916650155622428) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158293) (lf 1099000915765919782) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 134152364916786) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 95661001654307) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 95662612316206) (lf 35738222026805) (lf 35738222026805)) (node (lf 9224371956933029675210) (lf 1099000918181838922) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 134155988795496) (lf 2056411) (lf 2056411))) (node (node (lf 221199) (lf 981902379597906006) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848834) (lf 117653516156980) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 93467883945996) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 8707854098070271393852) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 5033517067) (lf 3195205) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723179) (lf 7822203199355556839452) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532684431) (lf 1080981565829988428) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211047) (lf 9002893894868871446548) (lf 7584211047) (lf 7584211047))) (node (node (lf 936836693155233932) (lf 3285391) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 30239992635415) (lf 963864884029063212) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785941) (lf 13154902084) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117027414004498644) (lf 115461338054716) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10537361547) (lf 116553870114851) (lf 10537361547) (lf 10537361547)) (node (lf 12953559197) (lf 7822284274044454305838) (lf 12953559197) (lf 12953559197)) (node (lf 121510733455517) (lf 1044912086343319560) (lf 121510733455517) (lf 121510733455517)) (node (lf 17248919773) (lf 945870282903142450) (lf 17248919773) (lf 17248919773))) (node (node (lf 1564815) (lf 6715389541134645952528) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 7896071254737473241142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 7231952416195958210572) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 8117513256112264724548) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 9003056051943247773766) (lf 1138821)) (node (lf 1876141) (lf 954842291477315600) (lf 1876141) (lf 1876141)) (node (lf 127557309112516) (lf 7822320309438543102010) (lf 127557309112516) (lf 127557309112516)) (node (lf 136904835899593) (lf 7748542315054057996300) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017453136398098442) (lf 3408207) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 96218744414351) (lf 837755297698627612) (lf 96218744414351) (lf 96218744414351)) (node (lf 102157552558725185994768402) (lf 14965997576) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200723048) (lf 936856485773213734) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1220629) (lf 3359103) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 9150449846254446313516) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 1004410480989077554) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077785) (lf 127556637229126) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127663781805736280084) (lf 954868679756480547) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 837769590141796404) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 942147) (lf 909824986230177800) (lf 942147) (lf 942147)) (node (lf 2105595) (lf 8560136028093227171896) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630683653) (lf 3359023) (lf 1062970472298020956) (lf 4630683653)) (node (lf 1908903) (lf 963849490866470928) (lf 1908903) (lf 1908903)) (node (lf 51132458688581) (lf 7822347334334842257472) (lf 51132458688581) (lf 51132458688581)) (node (lf 7181262891) (lf 8707908114877520871436) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 102816619585683) (lf 954848888547278876) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 1004418175557320724) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679251) (lf 990885382684606506) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691175955) (lf 954848888547205148) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 7896161321232462676012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 1004413780866187334) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284712) (lf 120960372670546) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572181645) (lf 119859854393420) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 927847081589604404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1044943972181000200) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 9002893916859104002108) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 13355901063) (lf 13355901063)) (node (lf 102815948431499) (lf 7600833263271384809500) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556295) (lf 9150539933640156676168) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016382146554406048989228) (lf 936846588960456724) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892968591) (lf 3342691) (lf 13892968591) (lf 13892968591)) (node (lf 64325524332597) (lf 7084333445201925619756) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327403610181) (lf 1004410480452206634) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724918087124272316500) (lf 111063023042616) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10738647188) (lf 878307492130979886) (lf 10738647188) (lf 10738647188)) (node (lf 33539064504349) (lf 1116988373152989230) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956382669815962) (lf 122609640079442) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 936852088531943474) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319067) (lf 1117012567442522202) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 1117005965339246644) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449944167) (lf 103363488743436) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 8117459212916736180292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 1351139265865949226) (lf 819740897712701468) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 8781650092566125265038) (lf 8855392031758801862734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 9002956945263654748180) (lf 16175194347) (lf 16175194347))) (node (node (lf 114359947894924) (lf 3482023) (lf 114359947894924) (lf 114359947894924)) (node (lf 93696104730988573316399126) (lf 7084369473998944649260) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 1703999) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 129754989428796) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 136352529055796) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 900815588086579246) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 11408850952) (lf 1827035) (lf 1827035)) (node (lf 16443613373) (lf 1098992670234017842) (lf 16443613373) (lf 16443613373))) (node (node (lf 2214830097) (lf 7600833256674315042832) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 9150485880549023481910) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 7305757406889440149516) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326221) (lf 1044942872669519940) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 1044949476316086346) (lf 1204359)) (node (lf 10846928735012479320070) (lf 1116971880478572560) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979639883) (lf 1116994970222952506) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712081641) (lf 990906276626792460) (lf 16712081641) (lf 16712081641))) (node (node (lf 95117487743115) (lf 3539279) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780147877691534) (lf 7379562406379015110684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092925651) (lf 12818939916) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192074449) (lf 108863060230186) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 46732801187861) (lf 3539327) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581241) (lf 7896107278036934131756) (lf 1581241) (lf 1581241)) (node (lf 1108007568553853078) (lf 1004423675128807474) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66527500640313) (lf 13556711498) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 86322065875085) (lf 981891934036115520) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 954863182198259764) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 990889780730806280) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 7453367412465659838520) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1220741) (lf 3162419) (lf 1098993765584666706) (lf 1220741)) (node (lf 1400875) (lf 7896161305839299887120) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 9150539929242110165056) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726059) (lf 101165002326036) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 3375457) (lf 5301739535) (lf 5301739535)) (node (lf 102266796662930) (lf 1116978477548535836) (lf 102266796662930) (lf 102266796662930)) (node (lf 48933972369477) (lf 1099000914557960212) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 108863597101106) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237139) (lf 1116999920441557020) (lf 1237139) (lf 1237139)) (node (lf 138001394393267) (lf 9150548925446248644652) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765561280206010400794) (lf 1062972120894373958) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1153058410315186360) (lf 14764703832) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117288054694580748428) (lf 136352529055820) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276696404162) (lf 1080969471201902644) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 1044950569250865160) (lf 7852564549) (lf 7852564549)) (node (lf 1056881) (lf 8117477222917199183932) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9740205138888510980100) (lf 3375425) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167055019) (lf 8855211860285916020764) (lf 129205167055019) (lf 129205167055019)) (node (lf 1504262753983479822) (lf 9150666034429723279432) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 15906726061) (lf 8560090972305744085012) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143082815497) (lf 3309929) (lf 18143082815497) (lf 18143082815497)) (node (lf 11363716799950966136882) (lf 9150368781461153497132) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51132995510293) (lf 122606955724842) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087123332661300) (lf 120958627840056) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 12349341844) (lf 963865983540813870) (lf 12349341844) (lf 12349341844)) (node (lf 35738221912093) (lf 7379535394676855488558) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241869853) (lf 122610311200856) (lf 6241869853) (lf 6241869853)) (node (lf 16846332125) (lf 8117459203021131530290) (lf 16846332125) (lf 16846332125))) (node (node (lf 1826977) (lf 702640710196887568) (lf 1826977) (lf 1826977)) (node (lf 118210990497927) (lf 1117009263874179124) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 13959790604) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 909834882774548548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624369291) (lf 3293511) (lf 13624369291) (lf 13624369291)) (node (lf 11611234445) (lf 85767007666204) (lf 11611234445) (lf 11611234445)) (node (lf 132505178595473) (lf 9150548947436481200212) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040943823) (lf 101166210285606) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3195253) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 9150404810258172526636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 1826904) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130791) (lf 13960249412) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 963877534855512118) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 963865983540887598) (lf 1564859) (lf 1564859)) (node (lf 6241853473) (lf 12616957960) (lf 6241853473) (lf 6241853473)) (node (lf 1153058959936815292) (lf 990889780731117618) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 270353) (lf 783705503489703952) (lf 270353) (lf 270353)) (node (lf 57730333745221) (lf 8855392018564662329398) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196222757368004680) (lf 7453367388276404027404) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522833) (lf 8707854102468317904964) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 909835982286176326) (lf 286725)) (node (lf 1319057) (lf 8855220860888101011472) (lf 1319057) (lf 1319057)) (node (lf 128106595147973) (lf 9150666024534118629430) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145191) (lf 8560172032700990390284) (lf 16175145191) (lf 16175145191))) (node (node (lf 24740152582155) (lf 3260747) (lf 24740152582155) (lf 24740152582155)) (node (lf 15906218125) (lf 1116978477548339228) (lf 15906218125) (lf 15906218125)) (node (lf 131955422773392) (lf 9150666042126304673878) (lf 131955422773392) (lf 131955422773392)) (node (lf 8855513644349823500462) (lf 13960003622) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 9150422824656682041388) (lf 35737953558581) (lf 35737953558581)) (node (lf 1761367) (lf 15571083368) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 129755526299716) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888187405) (lf 1080971125435793466) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601592) (lf 7896161322331974303790) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 193522637144096) (lf 14093533192) (lf 193522637144096) (lf 193522637144096)) (node (lf 1056891) (lf 7231970454783723536440) (lf 1056891) (lf 1056891)))) (node (node (node (lf 873778601320824964) (lf 3195179) (lf 990902974870650954) (lf 873778601320824964)) (node (lf 15503581351) (lf 864770298393133072) (lf 15503581351) (lf 15503581351)) (node (lf 120410416439435) (lf 9150485886046581620800) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255283307) (lf 9002956940865608237068) (lf 8255283307) (lf 8255283307))) (node (node (lf 95118293049477) (lf 3424597) (lf 95118293049477) (lf 95118293049477)) (node (lf 32439284441139) (lf 8855301932278463594524) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 12819005460) (lf 133605361377491) (lf 133605361377491)) (node (lf 9445818464107210014928) (lf 127554758180906) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295408787) (lf 954870333050617872) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 954857684640301100) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901719) (lf 1004411581708681284) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 14094565458) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730843) (lf 963880284506996808) (lf 121508719730843) (lf 121508719730843)) (node (lf 1663171) (lf 102259682132020) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 882808885621522440) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 8707854095871248138296) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1543577607) (lf 3522871) (lf 1062970465587003480) (lf 1543577607)) (node (lf 90068884532267570048622626) (lf 6420241642551826022428) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59929625468941) (lf 963880277192048712) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 13959856148) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3514795) (lf 9731956871) (lf 9731956871)) (node (lf 33538930286643) (lf 8855392004271011168284) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995624981) (lf 122606687289382) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 120958225186866) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 954870334929666092) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 837765192095268910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 990902981514461258) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 129757136912476) (lf 8255135803) (lf 8255135803))) (node (node (lf 270363) (lf 981901280086278228) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1117002666804314164) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 81373255860236) (lf 16443613413) (lf 16443613413)) (node (lf 2105537) (lf 1044938474623008828) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1138699) (lf 3522881) (lf 1138699) (lf 1138699)) (node (lf 1053944579064422538) (lf 7379481341585722294300) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405666967751) (lf 1080980466318344268) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080994218402152620) (lf 7748515297854340235284) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114908697059469) (lf 3260781) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339772698647) (lf 94563100688428) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400518164) (lf 12819300408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712114389) (lf 108864268189756) (lf 16712114389) (lf 16712114389))) (node (node (lf 3959644179) (lf 109964249595956) (lf 3959644179) (lf 3959644179)) (node (lf 12685107373) (lf 9150422825756193669166) (lf 12685107373) (lf 12685107373)) (node (lf 51132995575837) (lf 1099000919389798492) (lf 51132995575837) (lf 51132995575837)) (node (lf 17248985325) (lf 8117477217419641045042) (lf 17248985325) (lf 17248985325))) (node (node (lf 1237135) (lf 9150287701274697891856) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 7379562420672666271798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 990906280384888900) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3473693) (lf 8560235114981610897478) (lf 155659)) (node (lf 352291) (lf 864770297587728400) (lf 352291) (lf 352291)) (node (lf 1044949476249747652) (lf 8855301948771138011194) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803301) (lf 8560181039900245147660) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42334217707533) (lf 3457357) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567594852390) (lf 9150404801462079504412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618231379) (lf 1564680) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 127554489745446) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262908980) (lf 7822284272944942678060) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 12618104419557713788950) (lf 16376127604) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2039929) (lf 115462009143366) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 105558217089088) (lf 51131384569869) (lf 51131384569869)) (node (lf 869299194305118368) (lf 8855401021365870575662) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942183) (lf 15838576648) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 7748479288848530505784) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630585349) (lf 3326251) (lf 1044950576230367314) (lf 4630585349)) (node (lf 127005338427527) (lf 7822320286348798918672) (lf 127005338427527) (lf 127005338427527)) (node (lf 1053955576127045770) (lf 981890277923455040) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7449960491) (lf 8560280119092047478796) (lf 7449960491) (lf 7449960491))) (node (node (lf 774704907479523466) (lf 3277145) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 63225878437907) (lf 7896107269240841109532) (lf 63225878437907) (lf 63225878437907)) (node (lf 8929206034056162730178) (lf 1004411578487455764) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731804368) (lf 7453367404769078444074) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14295408773) (lf 900827138327379996) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 1116987273641558060) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901705) (lf 1004423676336767044) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283625) (lf 15839395948) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506840682637) (lf 116553870311491) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943860034904130) (lf 1116994970222805044) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1089999768121016514) (lf 107758045659144) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1958079) (lf 882808886963765308) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9003056064037875679324) (lf 11208351879)) (node (lf 102816082665643) (lf 7084324429206577840156) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285601153036) (lf 7896161336625625464904) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 59930564993069) (lf 127553281785876) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13892706443) (lf 3228003) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 9150566931048665137180) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076869) (lf 12819185706) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 103366441533496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12416376981) (lf 95662008336430) (lf 12416376981) (lf 12416376981)) (node (lf 35738222026797) (lf 954858784151732270) (lf 35738222026797) (lf 35738222026797)) (node (lf 8191345281055680184474) (lf 122609641062482) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056379) (lf 134156257230956) (lf 2056379) (lf 2056379))) (node (node (lf 188431) (lf 1080981571400237142) (lf 188431) (lf 188431)) (node (lf 98530627489893313900199942) (lf 119852807847988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007269) (lf 7231889365801174908940) (lf 2007269) (lf 2007269)) (node (lf 3162371) (lf 9003056046445689634876) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964941) (lf 7895990175650529263644) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 1117010363385823308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 1044949472692207636) (lf 7584211023) (lf 7584211023))) (node (node (lf 114358941237388) (lf 3375473) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104730989123407855654) (lf 981879282806980652) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 14966882372) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 12617187388) (lf 2023543) (lf 2023543))) (node (node (lf 12550643867) (lf 116553870237748) (lf 12550643867) (lf 12550643867)) (node (lf 12684992669) (lf 7896071250339426730030) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 9932275720) (lf 14832853149) (lf 14832853149)) (node (lf 17248919741) (lf 114361155387442) (lf 17248919741) (lf 17248919741))) (node (node (lf 1826959) (lf 7084324422609508073488) (lf 1826959) (lf 1826959)) (node (lf 1646665) (lf 8855301946572114755638) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 7453313345080875483148) (lf 15503777959) (lf 15503777959)) (node (lf 3178765) (lf 8707809066472044118084) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 945870284513755210) (lf 1204357)) (node (lf 15302230148) (lf 963849490866274320) (lf 15302230148) (lf 15302230148)) (node (lf 1663051) (lf 954865381221695546) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 909804096448970764) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017453136196747268) (lf 3440975) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971431) (lf 7822257242551085383708) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 122610311200776) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657395039200706664) (lf 101166478721066) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 29139004465171) (lf 3383707) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515703) (lf 900814488574951468) (lf 1515703) (lf 1515703)) (node (lf 1108007568553951430) (lf 1004413779524010034) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306077753) (lf 129755660517446) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280076) (lf 954868679756505152) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 864791188308672564) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942115) (lf 114361155076104) (lf 942115) (lf 942115)) (node (lf 2105591) (lf 8707709980683172020280) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3408175) (lf 1099005866386817128) (lf 10000375941)) (node (lf 15637880999) (lf 981863889644388368) (lf 15637880999) (lf 15637880999)) (node (lf 59928551710789) (lf 7896161332227578953792) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 91269397528596) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973579) (lf 3490139) (lf 1140973579) (lf 1140973579)) (node (lf 133603213631667) (lf 963856087936237596) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 122605479329812) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 101167015591986) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838659603) (lf 954870333855924252) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550600218) (lf 8855392013067104190508) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626206978123) (lf 122609506762822) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360888) (lf 127557442535506) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121508719730837) (lf 131954482479180) (lf 121508719730837) (lf 121508719730837)) (node (lf 97926681115943859833552900) (lf 954868679756480564) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 111056580591624) (lf 7047258181) (lf 7047258181)) (node (lf 8658034801) (lf 7453376421863937851452) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 7822194192156302082076) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 8043744296414825070664) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429720636300764741676) (lf 7748434233061047418900) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864341) (lf 7379481350381815316524) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 1004411579963850794) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724918087124272316468) (lf 13960151096) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101165808402580) (lf 107214061273134) (lf 101165808402580) (lf 101165808402580)) (node (lf 33539064438813) (lf 7084369475098456277038) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 1004423677276291154) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 936856486578520114) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319063) (lf 1117024662070427760) (lf 1319063) (lf 1319063)) (node (lf 127007486189767) (lf 963886874261880884) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986815079) (lf 107761535320076) (lf 7986815079) (lf 7986815079)) (node (lf 3285391) (lf 8707755023276515573828) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476787339) (lf 3162439) (lf 11476787339) (lf 11476787339)) (node (lf 1351139264859291660) (lf 837755296490618908) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8781650092016033906830) (lf 9150548944137946316878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 990873288056700948) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3506545) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 7379517379178834346028) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 1704127) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896951) (lf 134153036005436) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627467) (lf 878307492667850806) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 7822320302841473335342) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 801734195516096520) (lf 1827031) (lf 1827031)) (node (lf 16443482301) (lf 8117513246216660074546) (lf 16443482301) (lf 16443482301))) (node (node (lf 4362346525) (lf 7822194185559232315408) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745223) (lf 954863182198439990) (lf 57730333745223) (lf 57730333745223)) (node (lf 66528037642341) (lf 7453331359479384997900) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375377) (lf 1062957271447437380) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1062963874825601098) (lf 1597575)) (node (lf 10847144907794593103878) (lf 7084369458605781860368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 8855392020763685584954) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145161) (lf 1044949472155336716) (lf 16175145161) (lf 16175145161))) (node (node (lf 95118293049483) (lf 3162451) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 864776895462899740) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 118211795902611) (lf 14966423564) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419347177) (lf 111062083518506) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182981046450943836164) (lf 107215269134371) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 8043681230626878980140) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 1062972119552196658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943320) (lf 120959835799626) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 103914386186389) (lf 1080971125838446656) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 1080963973643681844) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1044932977064558600) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 8117450199120411656248) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3195187) (lf 8560280157574954451026) (lf 13221666949)) (node (lf 32438747504683) (lf 8043735258429244735504) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710733) (lf 9150548936441364922432) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 103364025614356) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3408225) (lf 3154239499) (lf 3154239499)) (node (lf 133053390700723) (lf 7822347314543632957468) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327403610195) (lf 1004396186532397094) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 111062620389426) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237127) (lf 864785690750451747) (lf 1237127) (lf 1237127)) (node (lf 103916399583387) (lf 8855419034664868462636) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388745191374874) (lf 1099000917913403462) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153058410180968632) (lf 15570108504) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8117414157133615939732) (lf 954876383787122766) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 954873085387358340) (lf 1116998268757737524) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906709733) (lf 1062964968028782600) (lf 15906709733) (lf 15906709733)) (node (lf 8657969217) (lf 8560199080687033729084) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740205138888510980100) (lf 3408193) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199746654346) (lf 9150359765465805717532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1504262753983447054) (lf 954876376337989708) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16175177957) (lf 9002812830075578630164) (lf 16175177957) (lf 16175177957))) (node (node (lf 1224988445433233416) (lf 3342697) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593337364) (lf 819749693805723692) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327672045589) (lf 1004423674591936554) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114419) (lf 127555697705016) (lf 16712114419) (lf 16712114419))) (node (node (lf 1269787) (lf 1080971124630487086) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 837765193303277614) (lf 33538661785629) (lf 33538661785629)) (node (lf 51133398294605) (lf 127558314950744) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846332093) (lf 8560181060790966075442) (lf 16846332093) (lf 16846332093))) (node (node (lf 1269911) (lf 7084252365015470014480) (lf 1269911) (lf 1269911)) (node (lf 127007083520135) (lf 1080981565829988404) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040927463) (lf 115458116829196) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 8117477227315245695044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624500363) (lf 3342663) (lf 13624500363) (lf 13624500363)) (node (lf 15906218155) (lf 954848888547082268) (lf 15906218155) (lf 15906218155)) (node (lf 132505178546321) (lf 8855419056655101018196) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040943791) (lf 103365233573926) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3277173) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 7379535393577343860780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 14765514844) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712130775) (lf 115461874925636) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 878307492936286266) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 981880382318805038) (lf 1564855) (lf 1564855)) (node (lf 193522637176920) (lf 13153894408) (lf 193522637176920) (lf 193522637176920)) (node (lf 1153058959936684220) (lf 1044932977064869938) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 532513) (lf 6862972500923845558288) (lf 532513) (lf 532513)) (node (lf 48933166948361) (lf 9150539923744552026166) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860044872) (lf 936856484028383244) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3178773) (lf 9003002007648207601732) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p34241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18bc2e890b904d2371c6ee8dcb0de2373413f827b1bce37542e883a3005208cc6e990bf0fc637a285fc5b3074600a416a8717078a002400284b909ee13c436e8de31bbe23ec35a87d1113e157424c46f1874600a4004800500021bc42c6859307820f1420284b909e237646f08ddf07a2142443d849711471f5c45146f1874600a400380030492209c3e98879217a1bc46ec50bd8012000485dc5d907a142e62e88029042d42de2fe88d98fa6236285ac5fd0b1e1b52857c1d10176036405a90aea167170c70650b18a12125a857c17f005e00b401490a1214e0a1c141909721562dfc856cf2d20eb08d47434b7f8746383405583c51c9e341c7a5807100ea13dc27884fb1e423d1479b854f087614d45bf90750f0942ae0178f05046a3a02854c3270d6e0aca853c17f211d428601590a0a14b102c2028e0ea143379411a8dca848b1f4c43c41d18176016c05e80d903a205fc12285db00120004003821f10421f6c43e83d1005e00a4850908f04fa3a6c7508e9d0746174437850a18bb600240008007043e20843ed887d07a2206c3e888d7005e00ac01680292142375c1d185d11b8e37746e68dd904fe10146f383c30b6613ec2fe8de121471c546f450a1805218bc84ec5d1042d18be017802b1bad09160178029048202cc13e8e9b212e3a9c7068ea0848300bc0158029210e37946eb8e0d1bb9074605d805b03a2072400380030002090412285db043e206c40e87d10fa6235c413862f0491426e4708656a1330ab44164b4b91021f8648788e0848b1f84120823d02fe02ec02d80b5005e00a40038003213609141438283212e162c5a5881d0fa6209c124862b1e0e42367a58e0d1e5d2d2e0179097043200b401480070002087410f82e30bba20fc7038e0d1d82391c67b8f0d020a416427d829d080e3cc45a5823905aa3b5a703cebb1dfa33b477c8e41053a10245a5907121320b54784483f9e0a3c5441f8f2c8b173b947758e0d1de5091605e80bb0482016c017802b005a00a4004800700060004843909d211a0924122858b0b1a164c1aa821f103620843e887db11f621f41e88e071bae0e8c12683c309721b6c84fcdc709f637a2846c02b005e421c01480070002209c3e9881d043e17747038dd707464232703c02b005e421c0148e0f1c3e20fc703509d805600bc84380bb0482426c0148007000600046f28dd70746424c3158249104e1f4c40e821f0bba423612683c08fc309040bf80bb000e000c00087e1043e20743e98827049209143158327211a427414182871de9427601590939baa0a146f347e1800e000c000858d0b1e1774124882710521f4c3ea881d1082087417287e1213538361d1840b0781203e2e687e389f60f123f0c02f005600b40148007000a1f8419382b3059e425c84c83a3101e08e476b8e3d1da63b8c20487e2901f0e8c7278f151e5a3d3420287e389f60f0a3f0c7e105063b3c11c8ef28fc3424c6f2463387020a72126c40b080e3832120c0bb00b607440e480070002090484e85db043e206c40e87d10fa6235c41388cd049a18be2c5862b0c5e18cc2fd85fd0f6e1a4c47788f30fc61f8448a88c30f261c442c3424d817607440e681c9005600b40048007000609341ab81911016203c3f187e1109e20cc19a82790e8616cc2cc509d84d2426e01780292135423e01480b2907f0e8c378c40507810ab63ed8888848309a405d805b03a207340e4802b005a00240038001055a423c2ed821f103620743e887d311ae233441f8327066209040c8880b101e1f8c3f08915106609e42d985990bf617f4378868b0d1a1e4a84dd097042d20fe41f8827000e001400182b30b26093284ccf0504723b4284bc5c50ba23c1284ac90f1035424e11c8dd2a117206c48788489fc317142e88fe0a11321044828828855b02ec0e681c9005600b4003800300020d7c0c8880f0fc220cc13c862b2112087440e87d3104e093415680010176001c10e881d0fa6233484550918bb617f2845c02b06be00b40e681c90322203c3f0883304f209a40bf80d9005e00a40048007212216642d9908aa12305fc017802b0052176c845508980560d7c01681cd0392064440787e1106609e4315826902fe02ec06c8029000e000c00082a7049a209c3e9881d043e176c059802f005600a4844508f82fe423606c802f005600a4845c0b32113085c843c5c50ba2381a842c0e52107230c840c8f50ff1052e0a3814b004d05160a48145004d41fe09f813d004d0e561bd8394a0fb1d340b88550a0f702ec071438b86e60e2a83cc6710f7a02ec0fe8585117a230c3f187e111621fe4479854101c210fc3495077820a0b0283ac79d0f320944150507386a6303251eca430a4e28f2838c10520df1b0c160506d83ae077c0e04fc3840205040ad4fa582da05c42184fa38f361e641d283a708ed3e767d28fa3088a3e727d2c43f08723e827c6c5b50e2e1b527aac79d0f3606840d681f09ea73d547c68f53059e3e927c6c2d5058e3dd27aacf551f1a0b2c7e1506b83b207840e04db387e610041fe8db2a0d3169415b8230a0cf1e743ca8255068d419608280270b5a0b0a831c79d0f364186027905f80a607c282ec3170282056282dc03b0789416601b81309ce712f42678e72a0af0e6c26b83b0a0ab09c41368dcca0a7414c7168443208d414e22284411c51) (ReplayFast.packedGroup 6 0x38847f490d31fb1388680f8439086e388280fd01f088a384a86cc64308561d442d7439786f60e5a86bc74d0ade1e0286ac1650a81434e21f84371bfd4346338869488e715e406a8472a19f01d421850cd8ea212842a850cb8ade0dbc36e50c9a1923fa42218e20a19311042238dfea06b387481a84451fcd43060ff90af217b161485cc865118b231c46250b186d61df2857c1ff071942b601b8029004d42ae0a082090626056a854c74702d20cd2852c6750f65428601f83c0a13f1b9c3bf509b8d9a044416050978192082c07541c58d7a16bc37e86ec8387070c0ea81c49d4b16647528656a11f0b4427080fb024542362ee804d07a52446103815a8fcf24443f3505f8cf61ab239fc74f0f651cee39f87970e753f863e2877a9d63111c32b4eaf8b323a96470890f11953a7631486549c1b18ac1378654900b08040ab47d790e21f5c402811e9c0f0cfc0f848e58766223e32b888990de21e648288e4904b21e441248838fae23fc36d487d8e1605341804879921e21aa34fc69f0d321eca43bc6cb0eb20b0a420c4cd01fa048a413c70b029a146a411c1f903a6160c40a89171179207647688048e5f1cac39787b2903700ec1e047d38cf21ab2358c1d903ae0a8c3d383028d5719ec151462f8e9a1542003c3a7000d0ac60a8821d829e07c20e8c6ab0f321ac202dc6290876195a003c64700fe10ba002c007000a0ac2014c103020207c2004c0bd00b602ec0e88009005a08742e883a300520f041e284b90c5e42e41438f2f1ca210143ed8f411e2e3d3c84d90bc8c5f174401490b9050e423210ec02f00520874783824d8b96085a120c88f103508761438f06801300ac6ee862f074600a42e883c1043a00ac01684051bb242f443c87d31142371c01485d107460f1425c87db09e200240028de91bbe378435a90b0843b18bc2e883a3005600a48508841049a0f020e8c1d10176016c05e80d9016a087412044738d0a11ca3e8c3a3080a11841e0859d085d0a861c082a08f0b06d40d986dc8f0715e434284768b1706740d4809f03e204042c546dd8f061e543c2458b8156009c0ce81a920bd08760168029043a162c1d185d1103a1b74134827d1c8e38e484783c1104e10143e98e4310f242f236ec0290ba20e8c2d983c1015a01cc03a8e451c8e38e431484050dba390c7258e370bb242f411988771c7a1f4438e88d70bf9207685c85d104d209f41d1864b00521f6c1e083c509722074752819d0352027c094802710461f4443e8e931a1e344482f487d8b664322411c82510ee423c85e8ea1080a3a7240ec5b30bb642bc40d881d0fa21f4c46b88270bfa423c75587151d45162e017802d0b163902158c6b705611b762d980090006176c857881b103a1f443e988d7104e220c2fd908f0ca6107a2c5c02f0052162c134827d19da33bc74d908f104e1f4c40e8879215e42f474086dd1df206740d4809f074a015c0f88101004d162e2d9802f005202cc05681b5036601cc03a8f031dca3abc74d88891df50a762bc8472843b00b4014821d053a174443e821d0b160a76017802d1c8200bc014882304fa3c1477e8ced19de42ac10c8841053a3be41d2840914ce08040ce809f16ff41fc0f84823842e17142e79002843b00b4014821d0ba2208c43ece4f1c1a391a411c58b04391f7e3ef88228b1717441d1864b005e00b4014909d07820f14141858b108242b41d18e0d16fe34146838e8f033a06a404f812903e2014c01348418012001c00085dd043e0f4441fc8210fab22ec43e458b907e38342038f0c843b00bc016821d1d62390210ec02f005a00a4003800104d20a0c13e90971e0a162c74d90ab211e086441388290fa61f5440e8841043e087485485dd05c6381a758c02f005202cc05681b5036601cc03a82171d5e16e42e28fe11ff63ecc758888988764302120c0bb017a09023f0c7e11049220648b88ee8fc7243c4404241805600b401482410c5e0e8c2e8909f0789090602d80290c5e0e8c2e883c1078a090425c85b90056002400090a51bba22242028dd90fc617641e890bf8fa221da852c02b0bb642bc40d87d111ae17f438a8de0849b42941268e1ea15f001c00085db043d42a60038005059e42a2853c877111f243c46b480f91ea223a3edc3a3101d1bc6487882483a342bc0e8817f0176016c05e80d9005a00a400480010de21b741d185d1214e09a4143827d1d4a391c7288e39211e0f0441384050fa61f6c7214ea58ba20e8c014800900023a9479783c1078a101425c84fb1e2e3d047a785d907a2426e38a85b5217e21da752c5d10b66432c1d1802901560f1403a84f709f63d247528eab1e4a1f44315843b2135432e2d985d1074600a405583c500ea12e427b8ea50fa2432644487e29d4b002400188251102423c74f8ea50c5210ec20f508f800e000c315824891131c5438b8edb04663a2a3edc87921751b76017802d0052001c0018e411d02423c134828704fa3c1c74d862b0492209441687d10fb623ec44486dd1e1202ac01480090006008403a81311df613e420f90c788763c0a36ec2871e0e16cc1418ee50156008411981311da212e438b82d50db943163cc87a10ef9430e0a181f0909b1f7c42650c1800e000c1368249104a1f4484d4eaf8c5618a475750bf8fa21f8e46b88fb21691bc685781d10176016c05e802b005a)) (q (ReplayFast.packedGroup 6 0x204646388109123231c448489b918e226a42dc8c7116d1fee46387fa8023216c00847f590b61fd23f6c85b0fd91f6645d87d88fe722ec3f948f391ea23ca44cc8f5113120ce47a8832914f242445348439212210a455c909115522ce48988b2911b244c446485192262142418c9131061234648b88d08fbb245c3ee48b1922e22c2449c9171125213e48b884e91db23b447f48b991da22e2457c8ed115d21664768858910b241444247f1920a1fc2465c90f11951f3e48787ce913f243c44f4793923a1e4a46ac9190f25234e48d879291a324543c9459991a21662467c8cf0b31233646685989197232c2cc481991aa166240bc8d30b31074e40c81d2902b205c0e947dd902a074a008c7dd00211f663ec80108f9f1f3c00851a5807e13dc1e2433386ea0cca19ac37506690cde1ba833688430e7c210449987421262739c4d71ce546161d19184a30315d48c0506783fe419a8b7c37d22dd18be2ba862ea0b70e8c82d514f8746453a88ec577223945061be9140a2930ea48a451a383fa4412857c7c1215d445631a9114a1ef1b3487b50cf874e433a854c3752151407e1d3901ea11b0e7484650a18746428240dc3a3103543362ba90cc8d570e04355507d8ade41f214fc381053d11de2bc847687870e8c1e143c187460f022a6c5750a990efe1d183be878b0e8c1e243bd87460ef2219c3a7086510b61d3842c88570e9c21544718af211c2237c57908dd11d62bc847485ff0dfc17f430386fe0c0a257c3a9095d0d261be834886870df41a1434186fa0d0225bc3a9096d12c61d484b087d70e941f5451f8aee147a28ec5770a39146e2bb851a85fb0dfc17e430186fe0c021f6c3a507d90fa61d283e887cb0e941f243e7874a0f9a217c3a7085d10c61d38430896b0ea425a45178aee145a28cc5770a310e461bd839087270dec1c9438f86f60e3a2aac5750aa915462ba85508a9f15d42a745538aea154a7d2c3a71f4945f61d2917ca2f30c6c8bc51478752451a884c2052211209e2bb882690fb0dfc43e47db807e1f6a8d0c08d17a5467e33d86aea33b041c09848079176201c090519b82860552422c9091089466633d86a8a32f093c1a05195840205528c9c20701e546460b781baa31f1b641da918d90e624028c5c0fb22c546261048394a30f443448051858b920f128c1c6590cbe16ba8c0c1790c5d45fe02b841085371ecc14d81f0a2fb015c2f783eca2f703440668026876b0e6c1da517986fe1c040a08300a0cf1f042c14e719c9a3bc40c48de29cd305dc8334e679cd212fc26c84d51ccd39a673884cd099239a2738ce7109c23faa8bbc74d0ade1dfa259c3a9096545d61c080c90d5545ce0a1915aa2e307dc1a881630329204e0fc88c9032a21a4409453f82d21d1c247853ea2df1d3c1a1516d8cee19d42d7516b86fe050417e51699182241e4848906a2cf07e42b185829cdb39b47fc84c11fe145963cb879f0ef5458e1cd80350242207c1da44b38d9a12ca8b0c3a90746140a8afc16d013e06ea8aec7c50cc61df28adc5770e0e0f6c28e51599e12394c2658f3a8967044425951578822105423083eca2ab0e9c32385ae868b0df41a2515383aa45460ef8152905f216c417514f80820f128a6c805229708040ef81bea293041c25a51478aea15dc25745e98bda17a43d95145849e0d0a8a1c3a9020e12ca8a0c74f068944fe6198abd06a23072852c7c5214944f61d484b2a277176402591398bfa44de030913591ba1fae45d87ea910305041814835910220d2899c0bb05250d1e1be8346a2630df43a78346a25f05bc0e0512d8c8e01fc13242a387020a8a895c5cf042d37366e68dd504da379a894c5b70bf9449e14f91258d0619fc2d74ff58a1214c21d8c39b076138c610780690495386620a841108ce0fb2704ca2d1556022c58b4e059c0a3fd41fd8fd2904b09bc4124e0588020fd48084dfd9bfa382470284371c6138266fe8e19086a3822891c4010b6e0ed2890c233060208c270cc43b1bfb386c70c84411bf9447e3cf87950e7944760a1851a9ffb10f421c8ffca23700cc888511983aa077c0aa511786fa1afc3618342a22b083c036824aa2270a0c41451118b760eda412c4450b7618ac1cd820f00d200cc1258825076d21ce45d8872a21f07540ef815aa21b22ec40348298072085a40fc8751013216c40447f9823a065237bc1fd0f7a19c41bc80bb064a22f4461891711ea205441a89150ff223cc885829301c2038c3498695047a176c0248069005618ac2d9824b105a20a445d89050fb2233c40f80110b32088409a86f703a61e4c0af8741068d442e338837901760a42884c36d220f1f1c1ca51058f7a1612881c20b07294406052809f0b16013c01350ff9bae0a0c77250fda1ba1f0c3d950fb874a15e42bb83eca1f31364090483d80da09220aec25104a610c207ac90f107903be07a81d901dd05660ac81d702b943de08884b685e30ddc17850f5805e0ecc879c05d21e31f9c43650ef805e00ac6ff50af86e642ba876c02f076543ae1d2805101aa0fb215cc027028a0ae418050e990ba439e48b8834832716140c990e5917e2036489880ca1c70824870c14302b5437e3de866f08be1a544408892a1bb1d2c3a485aea1b7157459550d3819203ca059c63f0d0d02be05780150165407e03a842e9fd33cbc21b8f1a9c43) (q (ReplayFast.packedGroup 6 0x49fe43288c50b0d47660b791d8a4fb00cc04b5277a4ee2d5293dd27b088610f477d527b9e0610e478f52798eae0d1a93bcbe50ce2287405d92650f7a44245df927101c21fdc84087fb21ce218c47b8913215e1a5410c830524eb17cc11d5271a2122efc3de8671010649c457992750d2623bc47c90e710ce442c13591eca4eb09c413791ed21d2442a938c7bd04e649c48d1855703862f4c939c561025a2f728d3d1a7038149c633888bd1186439c479910b0d2608f43258288a4df02ec3389156a4db093c90981e1226149ae0b18351032d49965e98a870aca287404681f524ca49ac932827323131f348c4526b977e1f042c288c3210249a45aa867b03ea1f042c288c3210249a45aa91e101c20d741a880b515e6484c5d7526981760382932cbd3150e159450e808d03ea2f9424391a31186420492b8bbf23c203841ae8351016a02ec5798baf16aa1a14909525784e647f63e39188a3b3093c90991b18f420d1a139cbd324ae2efc8fe91d92362080c1a5926515e60da45d790d316aa08fc13952678c7a0982932d1fd23b246c405280eea4c717341e151fda3fa46c48ec834b08fe2f4c5e3925710662efa861c577218549860fd808f2431497e83f8152a36346c450e525d82560494013525ba2a606f292cc2230606079c3555231836e05628d8d257177e1f040fe834b23b20dbc57991b117aa02f48889218a36347648fe87c523620d2c92b8bbf0cf22f4c4199230a3630d2c0fe9257177e1f048fe91d917a60dbc4198af3178e023c23c91b12431495e1b691d8a4ab02949265253915614428fecbe523b20d2c3de836d06d20dbc5df8af303fe47bc8f088630aae23cc5e986530ab61a4c5f186690cde19c43a6817123fa154a928c1ff23c1493e5aa924d8192488a8e6d1cd0d25491624d911c91c723644715237811649128ecca8703f248dc579834b23b22efc3e08bd30aca02442c288bf11922034433819b070e0454925c30502b147668ec923517c9492631982a30cfe09928ecc7bd23b22a1a923d0830b0d491605d823f01c2442c921d0e70fed48a61039229244549063a384190a8148fe05180eea47b0514181523b816a488a91bc36b150e475c91b52398186117a91bcbbf03ee0d2c8f051d9a3b22f4a91ac7cd241d48ce3ac8554a4632f1c917c61f0d5d483e104920ea3d707e404591a323d6230c0e6908101c1198633085aea45b028c04e8026a4570764914c1e702a5489e29283c9244b1be409d8510a447081c075522182820c028eec66f23b9487e2cf82c0a43b02ec90c521b806e02aa90cc38b04ea038290bc75302e60aec1a452118ce2484290ac0c92427093c1505211a3e2473c349520f863a0e5a906c17b0aa5482e0b48540a4130764903c1e702a92f8629f8be0a40b17241de520384ea0e2a900c1710aa547fe2f783eaa3fb44b45ea8b5501aa0a828fdc7750a0947ae0fc91eaa3f3080409681bca3ef02f4337869311ee226c22f83c7081947d60bd87590aa51a5e3d3851c8d231a5c3c58690a3e707e42c251f183ee47ba8ecc34b03f215942c291e1117e2efc40691d8a3df1efc1c542758ff62192139c1ff0f820e2c42f883104e609d422391e0906707fc3e0838b10ca23142c391e10a5614942ad8bdd17c22f8c2bb849b20f909e61c582791066218a8f6c7c1071547ae8d191e9a1ca065a8f3c585118a20e28f2c11502a9478e06491bea3c31f0485e838aa3bf05040ab51dd817a11728edc8f30d2947661b5836315e62ebc0488163032d475e2b28bd2a3ab065c8728584a3a71d342a951d18cde0f2422f51cf90ce23e28e6d1c50b0d472e5aa91c9819203aa8e3c585238b231447b51c391261fda8e0c0c9049e46fe33d82a0a37b1a1415051bb8ce60a4a8acce6722b146e62e183bca36f04b40aa51b5a34646ce84180e2a36302f45ea51af90e6205a8d6c82f103146ae7708e971da220946e951a991a222f28d3c17117c5465e3ee88bc8fb31f6440b5085a10a468a8c7c1d311a5455e0708693228b1ff447c513b8cf211d2899c5bd231d449e1ea851ca24702f4071511b8cf21aba888c08f17a544066b58d8f04de35d287ccde51e9609bc75350f5819a18ca876c1110d9a0b0a86ccd8f0b7635fa860c013003a04c237bc37d0ded42ee01b910085370e0414d50b5874e455a15cc37f057123961cd88e4a14b16d485a50798ab641e2440c37f1101427e1c09126a11f0fec89d419383f2064a83dc39b21e939b67338e6ca0af00b487c4eb18b723ac281ac37321813ff68649034923b0df48cb491b887e3ff248cc4452235245e0179122922b1d2c852491386f244ca487c381228924261cd9110920b0e6c876483d8c6a20f20aec3a702b91ac60ed86b091ff0e7485d48f5874e4362463c035211d22ee3e1909e871b0dcc1c6429186f20a42123c20f048d092e107824a8493083c1244423873e108a45bc1fb20f50f361ce83cc87a70e741e942f386ee0bca110c20d0441087e106821e85270de4149441f873e107a17ac37705e90bbe1bb82ee851f0de414742b384220aca1c4c37307110e1e1b98386870b0dcc1c243b387360eca434c03520ad0ebe1cd83ae876f0e6c1db44978742125a1e7c39d079d0f461ce83d0892b0e8424a486790d2219a42bc86910ad211e4348846907721a441d47fd90d21ff20e9c8c703a5) (ReplayFast.packedGroup 6 0x49c45f287c50cc61ab414486690f4208f43c082910aae479a47cc201037520ce3e2866320bd19fe543826924ae2efc50e81fd02ba09cc7758351175e20cc04188f916aa093c750913103c205ec0bb82a117c619a433d867f0d0a2f942198bd50f7e3c6c05e841d222a106407091570de21fec47088f70cae16cc34a48f9943a2a1c92b8bbf1066020c0fe92692102230c3e091d70b0920ce0ae8a87234237720aec15d11f209cc90a8bbf03fe20ca8e0c2b5004d20ce47c815d04e648545df91c1243a0324355867b08fa2bcc5e9924f150e20cc1a78baf02de44c4003874f22820df43e2820317aa089c111909b0aaa2f8c20c8cf303e21ecc0a186c70e1948761398af302ba23e45e9924f150e20cc1a78baf02de44c411e87c50f8211f45ea8b550ce6030c941809b04c60a4432c8839243a2f1e46285849067057447c847f178e20cc5e9528382ba080c3e08bd3234e161445e88932505493e2b2835d23c147060ae88f904e648545df87c117a6470454380a52522161445e8893249e4a0e0ae820311f211f45ea8bd301864a24941856f17c547060ae88f904e648545df87c108fa2f545e985650b0a478445e835121ce224c5d791c116aa030c944827717c608f494ac17b226148563e69102a3970c1483f8910a2a7029491148f991f207fc5df81f9252d23e60ae8be517a6454c5438203252a2efc3de827312ea472c579865311f21a4c334866f0ce22f545aa8579019611ec1c082a105462f1c419834f044a2ebc0b7874f04b607c41a28109004e028407548f982ba080c139897511ee23e446288670b0a47b42ad91a7069e2f8c04d80a101ce2ebc2ba817120fa1d341be81f1068a051484d51cb82ba2f945e99153150e080c94a8bbf014a469c90a91caa47705ac0b68026a42b0574052923b2429469e13991a6a42b19c43de8585206a22f446190e711e64a6434a5153a52a2efc3de85650b0a478445e88c306a20d7487388f3175e2bcc5df87bd206a0574139929b16aa4854127866922621a4c0af864b22a60a2294dcbbf0f7a40d40ae82730ce21a5494c80b5039a488c8a9c3050106064c08a827d22a644c294cc5f3060a0a4c10c823aa34f155c2ad91a6a52b4a540ae5297a2122a1a94ac273220d4a360a1851ca20f082c8834815a1022052941c273225e07045d7815f02e22f8c9449241250322cc44a527391de1a4a932c16f22614876139855b21ae2f8a8a6c6710176227444987fd107623bc8a651d98ce202ec45e88c321ce4204479914da2164a040704ba18f2e1e7c3c0491d8cae23ae3fa88ea85eb47640ec82f48b17378c6eb84351bb50bd60b7891d23b206ec082803d22f5057650e81fd24ca09cc4ba815d10622efc3e092830b162bcc17a8bd317421f148a68381243a15842ad8bdd17c615d483e81710e9a435c2a984a10cb2407c8c180d50bd21aaa90ec3810f8a09cc4188bbf0f8207f44ba8d011de216141a788c3175e42040b7874f228203843c0877f016a1b0c35585e9230545363e28af304e62d5490e834f175e05bc3a791310f0201cc32c82629743287457982f504e620c45df87c103fa155c0d2858523c2230c1a79081175e0384934837d0e9e45043e29131016a02f45aa80730d562f5433d80ad0af21ecc00b82fb0d8e0b0217ac27310622efc3e081fd193e32746ea834f175e1f140b7874f22820a945e992730aae161446088c3108a42040709269016a073c5aa86ab0cf608643d986ef05f60bd45d0458ba50609cc932815d10622efc3e08a1d03fa25d494680a7013e2f4c5bf929119fe34042c2903511860c1484080e124d202d45aa86ab0b164532948c2730ab62f8c3e2866321ad2dfe5df87c112ea155c0d281af0b0a230c84080e124d202d405e8b5517aa0e042bc8b7ea51b4a0c139926502ba20c45df87c1143a07f45e992730aae4a342c28b551186420407087c50cc602d48cc82350d554a0e50e9283010609cc932815d143a07f49488b550cf64a5483586ab0f8a198c11a86a8a52b19ec5e9808304e620c45df87c10aae161445e88b10f8a15c42b7866317c60a24354824f0b8a2ebc8a7874702d2150421f929388723c1a948c15d04e625d494687c50cc61b743c085cf0f42437430386a8a51f0804897528d943a02ec5e9827324ca05744188bbf0f8207f42ab8585117a224c3e285710ade198c5ee8be325122f5433c84790d522f1c2e2852b075a453c780528b8e061eca944c419250f19cc22e52778ea60d145f0c6c70f6520c610287cd072909de339829082bb28740fe926504e62f9493b8be102ba2bcc5e984870d0a0354150823d250e01cc056803704ee155c2ad8be302e208040df42778ca6468c45f883104ed4a1e5f28af317a6194c6f392858c7a172c333415d97c228740fe927707022f94932827312ea44245df8bd3090e122c2bc868501aa0a8c8ec82a1175e09440ae9273014e0a042c586dd250a15842ad8bdd17c61bac371907d02e21d342a99155094608bc01352858f7a09cc81a8305229949ce1398de324e6070a5f0ca1d17c24a0e8888af2a50309bc3495213807a085a5f0c083143a07f493b8be524ca09cc5e9848709161a1406a82a124262ebc0ae81c324e62f8413f8f4697c3192c22286dd0fb63c0a0aec0d50d0a155c2b8856f23462f745f1815d117a11dc45883d517c1)))) (q (q (ReplayFast.packedGroup 6 0x44349d7c9010db54eb631d842ea7571c5436a53a98c8e10c29cdc06b0c524e6a9d3c5d907f6012c1e8484185b24dc40c48901221a21029d2c62b04de38c29d1c74f0ef94ade2ed92b6a74317641fd85fca73f0194046811ea73b4d0c24a539b887e107a17bc2f705814e660a18518a72f11141d952cf8e164b3a9cac59d0b3611841f4801b085d4e4e01b813127230084058538f8a8645229c6c7c10b094e2e01080ac97ab07dc5ea538981fe1aec24c5387886e18a432b538580ce099a9c1c2e5061d4e0600782b2a6ff0e34486c8671219239e47688e6a6f71eec1c647df8fbe21d29a3c37d06fe0afc2cf9347222632729a3d34726f6192c3d2879d0ef94dee9bd8d0aa6fb09f4990537ba63a32729bcc40122c54dde3158654a6eb005c01080aaa6e70edc4448654a6e3133435a86daa6df0df41bf92a2a6db01240304eb18c563ac29b5c53508414da61fd9350a6cf017c9b2d1350bf54d8e2ec85faa6c31b0489e535f836602c29aed35126b743c41da50f3805e43cc1da4cc1998208cc9804883910621ea8d6c635235a44529acc02f26994d5e0098216a31713848c553558e2e05729a9c6c1020e13cc89e5351809601829a7d34d07654cee025933aa69b21d43f68060a43b48742fe534b8fd601829a4c635083d4c9e2d1842ea30f03ec168932720af461c82b534786fa0dfc98f53278b6a0b449935345892e4d0e451887aa0f305a43a39078a68316d438a908ea64f1adc993533f81f64cf63e7933b8fca018299cc37f07024cde2f7805704614cd630d8734a66706cc3bf5331803602aa997c5c323494cb62308006a65701b431a8420a65301ac04b53278e2a136436c53258b9a13d482d532388fa03ca990c37d07024c3a933c37d0702499a98fc6c3057d4c762e5828710514c6e0348096a6330c8c39e53178d824c562e086eca62706d482c53118e2a0572987c07304bd4c361fd85d92617012c1e9530987e6176489453078bc60faa982c71902b94c0e35d80ff092d4c060f481db02b54bfe3609148a5fb07a40ed8154a5f719c4349513b88fa44ea97cc7bf243307ec90c52f78956147a97ac7c90c3a1aa25f0c6cb17c10bbe37a82a706120bba92bc02722f6495a979c5cd10354bc637186eb22494bbe15082a304a6089c2d7528781864a1a976c8a30b314bae3cb87a70d514ba6104838ea5cf0ff489452e5809200bc03090f107614b8e0bd87590aa14b863e186e70e714b7e06280c7004d09d613a838ca5bb0d9c89852db8ab6106480d52d98f824b52831c79920c60a8a96bc1fd05e94b560fe858685e71be409d82f291ab0c7c96a485190a2235296ac7cb072d4b4e46088c3120e23cc39387910d1d4b460a5851ca15b01cc85651e9a3d2160a967c14d0a3d4b363798722a05737f448d8fdf088a40aa085c10f021607c2829d0531fe54b2e009801b01614a661be816f03e147b60b78346a31b463436a485f82764a6219bc23f069e1d1c0b491ed066e214442f52c980e64b1a82fd05f07654b1e31e8262a4cb0da493252c583fe47b2905c74724154b0e0b7914094430c1c51052c18d861bb295fc1fb22161efc873885d071920de3a38836a4e7234493952bda106038295dc127025e009a40ac81501c14ae624d851aa55f4abc0ba82bca56f0124110529b8d0a4a6a957d09b255e0afa95ac59f22254ace09681bea56317448d24877858621dc3668550a55f1b2c2a852ad9132230a955c365225d4aa617e870505854a9e15390a8a54b0a9c19a52a3820a0af2950c14d0a394a7e8bd82a2a53b0ea41d3854ea53703541514837847e442c41b8336a5331be4178529782f2154a948c15b02b204bc83f5253a4a6225a8e1d1c301c54a0e188839724ef1e5c3cc920ca4eb204442a483790a220da938c0490bb61f62054c0370151495e12882a0a49f050c893485b90b6215290ec8d91199472e111829f0c661e9c8e5520d84460a8c8e5c1e7060546f624d882682cf059c19a51a1849e444606a91bc8127024c869c7f510e9417e2fe8e6391b221b25e9c21924e92efe0b58125037d2ebe3d2878095e71d5c12b8346950f0df493b49759f92398c2708fae8cff0784079427386ba2f52117c5eb07d505761178975040605741398eeb150e2bcc92b8bbf069e2ebc0b7913101de026c33f90d304c52a1e4ba822f014a417a4bad1a1045e444404e80a3150e09cc8838bbf17a625d42b287c1239640d28f3d07f02b5475e7f48efca343468457951c18b3a16a437651a784c6097c323920ca3432a1c117815d04e6441c775835d177d455e12a91c0a22308bc82fc15d01dd2f9645588c097c708040e04bdd916622fa5eac38b16ff065c50ec81110c90bd605e80e0845f05741178af324ae2efc50e82731dd60d74543834f175e05bc89882f516ab01cc01c80ac8cff167441442f582ba2bcc8888ddc845f495c50e867f05ea2f4c04f80a701062efc0fe815d04e625d43e08b7f1e564a442b0855b17ca2f745f181710c5e4334251802717aa3cbc93786650cba0a045aa85af045e427a5eacf2b0c96110436e84ef1df90bd60ae8ddd04e625d482f8b5505ea2ebc4198be517a62f542ab85610ab6469c22181c317ba2f8c0ea8efd09e218ba5eac15d1e56468c2b788bd17c622c43a38169248215045ea841708e5417e5df87c102ba37740fe82730176) (ReplayFast.packedGroup 6 0x1434285918e8c6334b42018d3309271c542da85db19a510763d4841f0f361cd41e58d070926107438a8cfc883b2b0420e462d8aee15e4663917d1a71124e683862d0bb61764249462d9a0e358c1fe80330b6e33249fa886b0fc6353463b886d11b221d43f690bf07361ea43cd8735083a1c6c388871d1a46345c64b85a50c5a18c41198ccc8c63149c846462d9916425468384931a7e083446586350c5a18c43c9883b21f6010c64c85fb00be442c10f4d179ac615dc2ba84fd1ab631e629a852718f1332626d84cf1ac52b0601985b70b1e176c2ec849309b646349fa44938aee15e4666917d1a7d107622180330b6e0e6c2bb8575092635346b184cf27ea21ac3f18c7719920ea487b93db1a4208444658c710af210742ae812d158133262ba84fd1ab614d46404c978aee15d49ee4c778aee15d42c986b326d64f746ad4493806616dc3d1879b0aea136c9fa887111da124c27e8c810aba1b5456486b30d6e1ad43bf836919b23462249c4db0b6e15dc2ba8107096e1acc36a43cb883e341c6a48d670b6a12441e584b9092631dc6978439076e21b446c8d5d0e2a4b9a63bcd071ace16d43cd87a92816355c39a8d5d0e2a31dc2018c9698ef12442bb857918ee142469d917d1992325c669c049227131de2bb85750af2321463b841918dd0f2e1e584938056325a1e5cd6727b6355c35a8d070b6a35240358d1719a6347469784c9087215dc2ba857918c6319462f83b7092610741e5886a9a3b00fc8c24d17a7b6355c6b2843f1ace341c3cd87a90e6a357425f871518d1334e1078cdf110f172c13f9212892315dc2bc85db0bb233248be8d3a883f341c4438cd30fb6347468b84911a5d0f2e3f1839f0796107a248c4390066341c2db91471aae01ac1cf85770aea15e49f38c6318ca317c4d683b70922124c20e886b07971f3c4658043079650aa9f3d1471aae12f46ae4d179a3a1e8c9f385b7283e345c8a384cf1aa9345e21e91470106508c68b8d58a83f130c9da53e7887a451c04187a303ba07942ba8d2b0a6a4ed42b18ab903820dbc9f94d4ba38a1a4a68ed1470106350c6a48d290886130c68e8d4b1a2f07740f2857518ca157468b8ab49a3b451c6a18d491a52130c22187a30f3615d4325942118ca2c9c2ae93e71569345e3ba81c099a7451c04181dd03ca15d465c8cb1037a32d429a8cd3158a12ec65b4cd3996232e48a38cb50f46158c9da4887995212e40418d0703de079427d84f3284a02046698d1d283e09bc315888728520c947188825105a34ac6948d2f055a4daa443c62b0b6601a410784f309f612e46808447110e350c6948d170d7600cc1db886b10ea227ca184887a84634ac29a936b110e228c9c48d14a847111c01983b710de21e4a114d1d9a0e12e427d84f3284a334c034820f284e35746ab8d491a5e0e8431a85b7006610e41db886b10ea227ca1694291a3a03fc35d84970022232c28480432857174c87d8d3aa84f341c25c84fb09e650946698069041e020c0f281ef01021e8ca158d431a8a34a42db803308860edc4358875113e50bc2c99431284e345aa18c4f31a860e846a284b901fe125c0088509008634d41d292baa85f227c1d08069041e50b4a148d1701fe1aec24b80111196142402185d321f634d2a16c7a303ca50b2a15c7a303ca18d4a158d2b0a6a4dac44388a32712509c68a542da7aa0d1aa15c635087a16dc01983b710d61f8c9b58cf8a8531b0c66cc1050585334e3d181e519aa336466d8cdf0b6e00cc29a940d10d621bc44f88792712508c6698ce1284f1b0c08282c30eea0d1aa12c4f309f612e43cd85770f5215d4a0e941f284a34b46958d291a5e14d448d862918d64dac293888718e2228c39e831b271241c468a54259a020e6c48c886f10f2341c2d98cf32847016ca10c26927e5507e683879b0aee1ea42ba8d4b1aca35846ac8d31087214d42db803318d60edc293886b18e2227c39e831b271241c468f541d84fe4fcaa0dd31b21a62422a0cd0bf113e125c24a858f08320f32a0bc04d0bba0f42a0ad1690e4d504e14193f8a82329f42ae8bcea81f17248d2540d88720edaa05c4f127b53ac61378eb0a81315dc2ba8579085a10ac01085a9096d501e14493f2a80b15d42bc807f0c8e10caa01c6c3058550062ba8579085a10ac00a859d07894ffe3c58584a7fb23b436a53fba7aa4c740de53f98b9e20a29fbc5770aea15e41f283e70b46006c21953f588860eda13bc0c304ed4fce01e912aa7e307ac0ee815aa7df4f7c2c253ed81fa1ad43ec53eb83d607740aa53e98fe21fa29f3c36f0f014f963df866f03f64f8e6af838ca7c31ef48d193dfa38a1a52428c74710a24a9a8edc04920f5357e8ed8862992b14bc1f785770af2357c64a840107f634b469c83e707ca004c2cd83c0a7bb041c25b53db8aee15d425851478d82451a9ecc1bb0ae512c608384b0a7af0ea487b53d5850a4f4e2e59212a7a315d42bc93cf8c7610aa9b9c62924f716ec9b9458ba4f6162a9e6cdc71c8a10e472053cb84120c841cb51ff80ae47fa9e4d1690e454f1e3e4873c8e7f1f1439f53c5862e0c0a9e1c3af2783398c2fd53bf8e3a17f29d7c807275d4ef6026821ea6d701ac21e936aa7770c9416153b98f4e1a9a9dac48d0aae4ed29dbc74d0a994ed62a68535087a31929d9c53518c94ec631e8666a21b)) (q (ReplayFast.packedGroup 6 0x12e42bb8575195a140c1cd891921ee21ac29c8caa883f501465285b3280232b4019841f0b2a13541da41e5879650140f78ca51a0e24742d981e509d632d422a9401195a00cc20f84bd0b2a0ed222ad405194a18ac13785b309ea32b4019844508a913ae275914683cb07bc48e83cb280a329468381e5196a451c2778cad083e32520f2c91d03de32e4223808303ba07940de85cf091a164c27f8041196615dc2ba83c1080a32bc284862d98d6157455b4593923a111c0f783cb280a3294315826f1a0e16cca008cad0066115620f88e483df341c48e85b3079650142ba8579191607bc626862d0b2618c466a84551a56083c31583a1119a0914216842b0036168c87d8d2707ee14241e9804b192118c668383cb123a322c0f785930c5a3134a02888f0c6212f466d4631a80a18c467185b3006611141fe83b310e223b49d5488f9a0e24742d98033088a0f2c64581ef0c5a0ff4137862b11c9164e3168c4d0b6650142c986b3111e00cc22283fd076621ac3788c790d6a1aec3188d2119c604149dd93a498f316cc0198445280a336c13788e48c5b31343168d55280a1ad43188d62911f31343d181e51a561ad435d8d331a2a1ddc1a394288c5b34b4a028cdd073631342d99405041e18ac6aa86311ac6132448c886b1196176c2ec862c8c63020c64645958c5609bc222888e8923398c89441ef9916341ca028c7903de337466a803319be111c2d985770af20ff41d9886d11b21ec498485db19ae45f465f41ef98f2322c68385b3041e07bc2ca858f0d66325c2488d11192634b4695863111ae17f41f783f727ee349a649c6b3192e163c2d98033088a1ec46aa86bb1a3650a46ae84c3064a20923d8c3fd25ce398c1d941ef98f2322c68387a30f361dec315820f0b6607bc64b87b11a56115465883a10c624fdc46b83ef0bf91ec6315826f0b6600cc2228c990bb61764649862c83df18ac10785b3280a1ec43d681ef03d61ea42ba85790b4a16a436086c30866006c87d8cb11932176c2ec8ca2993316cc64c4cb19a5611546968d27074223341fb90b6994733141509120993311141cd862b04de083c75244918c56083c2d98ca3073632642488d5709921ad48d78918994718ac137820f0b6634ac22a8ca31a5d31e66458c7899470e8422386b51d493256315826f088a00cc64a4c79a80a341c63c871519ba34b46ae8c998736136c7588889123131e6a028d0718f23374696826f0066111464c83ef07e64fdc69c4c998c5632562d988e498f3341c2d9940518f2337c697826f0c5600cc2228c9387fa239263cd4051a22334464a93f304d2173c2238d070e1e16cc107862b18f2325c37684b90cae23844748873075e34ac22a83a10c6131e63598cef00660ff4315820f0b660e6c1d9886b10de232c43c85f50ca92b06015908e923b0f2c6838cbb123a16dc6458d30923b341c1e58cbb28123564a028ce1123a31e404185750af210ac312859d191634c40198ac110d60ecc1da8443099235946b48c8d8eee501a560c20f158209a49094c8b8aea15e4215859d0f461e6c3ed91a50ef53226010813098f315dc2bc85db0bb231e2560c3a10de2232c71886bb0d6a0c9468f94291ad124761f793f71a7a0fdc6b046318c561bc446593a50d761ad41928d15285234ca1e5c3cb27d618c4958803319dd1fd62e8914e8c6318c468693eb0fea09a49e947f587964faca07891d19de313468385b519e633e403584390d6a13249ea83b719d621ac43a88710de21fd4476809727a609fc668911506aa1b6a48ec631079634343b98d108c634fac1e58d070c62247427c8d10923b16cc6798d1127e600f41348c8d191633bc5608cfc8c630f2c3188c89123a33ca646c5d10789247668385b30c5210fc48e843f00d615d404b817f0ae5322e21f8629111d322631893eb079615d41388ceb036e15ca318c6d11a0e16cc1e593eb189a12e427b8cef19e633f467c86310e2a1ad48c64c8588022412640c5db0092087a63ccd3d22fa332a63bc40126b1290e564808b1485316e31e8264989b13b49ed46318c622b0621c83fd07651c460ff87c1071a42e483346319a5a35146b18d55099250322bdd0d3076514e610888cb0d761adc65a84eb1979143629b84f5197a32dc35a87152439107e2008c8c8797020c0ee81e5083e0f2c65c8cb1037a143229bc5770af2176c2ec8ca322fa32ba286c43d197a341c3cd87a9196e1cd438a857d0af510762018c8c8797107c1e5841d0a1a14dc21e940b0f361ea42ba87350a7218c4388853509763202388cd5b09a231a2318c57b025a15f62ae8abc8af715d46384539887a15d46aa853518e114de1e5841f083a143421e940b1a0e14dc29c87151aaa14d42ba87a30f3604b455c818f1a4a4f543bd45399ac6356c29a85770aea149c63545378aee15d429b8d631ab612ec63c45379a0e1e8c38a8d55098a4ed2286cd071a9a14dc28687151a8914de3cd87a90e6914366a6940b1a8613146838d452816350c6a0850d0a6e100c64945378aea316c62a855d025a2ac2286c5770aea101469a8509190a156c637450b817a07f492380e288ab15dc2bc85db0bb2330c8be8d26883b0f2c20f841d1a52341c6998d2d0e2a32243d4879b0e6a15dc2ba8579192200ac2018631198645f46938411189a316c62c845708aa15f42bd85390a6e) (q (ReplayFast.packedGroup 6 0x4ef62d285a90d0d43362b590cca777129c67753b5a76a29241a88ae0a76b0d6c1a68a4ca767079c07953ab8c3e0742078c1e701e14e1e2b28b2ca6f3484c9145373846208ea9b8c13f12214d8e2f987348ff3058c1aa87f8a6b31b8c3bd53558aca2b9a9a6c64109d54c6687688268bbf177c31152ff8c6e199a64ac68119294bde00c802301614bbe1128058a2530c1c89452ed8d624b3a950c32325414b9e9568458a59316bc941c3a9074a145a358c3a90d9a16ba188c3112506088c35852a18f321e9c310873c834b0694058528986160252940c52f0a4a2cf23c4c6c10dd91ca624e911c8e4b1ca43c48724a4d7127428b52478f321e9c98c50f1828643c290ec7b90da6158490e50bd83fe0d6c85e4197832e16025a0d2471681497e1b4877ca4a7111c701518b8a3a462c28b524980ee098a923c8931a35490668c92811a35463609d83c90df2463290fc84505e148769e4857ea42343b428151e1875a11428dbc56f2401214637a8850a35f1ee42c351ad811a29428d4c8cb0fc9143e09d850e99033204924485186ee2142409c8130b09065e8728196a31b494c22f518b828e12d28c2c5530a9a05d489e514f86b2357285ec5652179451e3e090bda17a0e1a89dc7bd0b0d44e63de857ea2530d6c6ae4e05839e117a6d7ce051b5d44861af8aa69f7b3ef40f84d5b8096356c9b151078f7a35242c350fb819611ec8c94f9d87aa1a1a6f7cf9d1be637b421b8deea1ef29741ad8af0a01b0d6c6b04fe5a01a0fd47f250f582f605cc25a414d829a0c0a816c5dd277938d60dc8c78838f40b471a84392001066e4588d18833306640e3819aa1e30f1c28e50e989da4c4a869d17d21d618ca842c3e901a218ca50fca1f0612283a83ec0750159353e3dc8d4e98db31cc2938c6ca0cf05ec1a44d67a1e20192640c0cd1acd09062ed8c81048217ea6d7cdc11b6636ba7dec1e11f7a18ca831c7990f4e1cf27d5c0cb08f603ca410cfab15fa0c1c58a47d590421f548465035887e11726aec1ff1ab9068e03881a30161407e43590bf07a53ef619f807b24913ec619f82649f570c241868af49d4b01249a64e6383fe353a6b4c1f91a9d359e03986329a7f118c0038d3e9acb15c40574d6383ce03aa6b0d06721720e1a6aec7c124fe0e1a6add13500bd356610583969aaf1a142434d558e8e46a26a8c04921e5353e29794150b0d02661118d0c812b1bd439340038132000c04a4d4da2d2161a6a4c8c311e61a3a6a2c2d526a9350e064820301e535060ea81e101d534fe34390f5085d34f61a391ed02ee02c269dc203037534e6231901e9a6f0b448c54d35821a0b02699d3c1076534c631488e48f6316dc3d84d2f8b6e4de2696c39f235934ae89292ee857316b415c48e58b762392668c70319a132be0fd8cae9a5316e436a4d2785b24dc2420c5b91081349621b93729a471efc9084cdd89aa337265bc5df196d160e0fc8582992707f4649488f8aba223a39fc37d0e7d34862dd93869a3f03448314d1b81864a2268cc1692481345e0fd92689a2b07f48f04ce184de3382658c7cd072d05260a48cb09a230d748f84d0d82824f12683c70325ed24661cd8918922f0e6c48b483d841e20f21c3c7c1070d33f614092c899f313cc97f4cf3819644ea677c57520f932162db8c8499c717448894ce180d218ac1244cdf87fe135c1da4cdd8b7a0ffc1da4cdb8a8610c266bd24904bd335601e8cd3836e04c2668c5ad0296009c1ee851c999b00a40984ccb8e164a82664c5df0bc21eca65ec56d1979331e37a82f0998b171411d4cc380e601bc1504cbf8b0a4ab422f4cbd893605c42a84cbb840246da65cc7a70f421b3c8b64cb78c6e16fc2d74cb58bce0fa2659c05103e132c6114830288b702f422d4caf870a43a4489421f8bb6087a656cbe1058532ae2bc80cb03e132a61d285ef21b9160e2ae85828f53149c3d44ca5994a110421b8fbc994b3ec421d8faa99470d341a88a8085bf0a9c16f4c9f8c8e01fc2b78430993308e498e81d0992f0dac8834c958cfa16ba649c0bb257a468a139c1f90f8209ca648c7c12069323605e866f08bd151e03e85470861322e039826498f31e643d0877a98d71f0c39a4c578f964f2a626c55b234524761028392919b080491480a10136497a447c165032d20060fc8194832f07e40cb47e783ee49aa3d4c7b925991e8e4648867215d1e6e73192e68c631b0425b4595a5da125a2c9c24f25b907ae1b4877e83cb041409841dd83d607748f281e48a731f9c4004537822a0792286c4b90da913ae039826288ab1fb443f441f898610d49d941ef8b92206a0f2cca9083e4c740f7841f036a15d42b981ef189a107c22a850d1a9e07bc20f845503ca13aa22ac4f9036a00e43d1879b08aa1df414191130162166c00d90fa89d713e43cd87a30aee15e42868d3707ca166c889877c83cb1ea40f784f90f361cd427b841f036a155c68383c708aa13ac0f285091aa214363d6879b0af21aa424041e583ca15dc2ba8c59155e315c3dc8165032513ae1fb83f31a59115627b8410883f079464f441d83fa42120f7c1e50f461e6c0f7877b0f02173c8898c9e8797041490f921283df079498e8c9e83cb0f2c9e881ef196e07bc48e83cb1a0e1e8c3cd81e50ef632f4a028ca50c56083c29b85b3074e107c22a84e9083a32d41d0850c88ab) (ReplayFast.packedGroup 6 0x537e2f587b2a9bb332431154dba7e64f4c3bd54d99e86535e1678ec4a9ab44640de48f187ea3c22294c52911e10f968ff82a30d0a0f92a69c12b024a0e048bd81f102da4972318c5050c6213faa68c3171f85526e0fd838a906b19c434988350525520e3db94829c0b19cc94394c3052523c633787b70bf21a5447888f711563812a4cc27501c1381644d8e04a0e741cca4c8aeb069a2c0aa4cc359069e2ea2839cb0f20e62eda73ace7529365262901d20301c950562d29414a95352a47818f4909c239328eac13d02824752a5ec03f077d322e64594bd04c9072e430885d108a213c0e582f0a99f15c436e54cd86d647f2a65c7a10f2a1aa2308c7a10f2a530435446058c0a184486e5319a63221f2a42c7b7290953263ca879f0e6949fe3dd81ff215e14bc93f54c78c1e180c86e54c584ee4a1ca61c89b10715306303861321b952fe30e87c90d5d52f603d81c0a7df1ef40fc93eea977062c0c78e3ea96f0e94a5b52c38ac61564552526b9e0a379421c8f2099bf00b466f4d278b72349a420c03110810cde0ff83368bbf1a642ef52398e0649aa8dbc673247133760178cdc9c331d348db47298e061ca20a6c70b029934e631f8d389a0f051c6834c5986d24b0a403c0fd100d3156a368e18989f313c62a852118b15226a44913aa9733b8476884451ba552de2f385aea96b22241d750279fe638a421c90268afb15f463854b3a8ee1c6438e8f4c98ab14b4627cc550a4e313a73ad49909aa135c7294e6d8c7e10aa60ecb2f183a0d5c55e4e679cda399c26b84bd1ce952c6550855d187152be0ef85509c2710d4709454b80fa152c0be54ad98560d7455a54ab88863bf2a54d4a91ca6136c72054a989be137478454a78d3603ba6a5c7bd1a9644e28e3c7bd238e1a4aa52c4e90fe94d269a494809a931ef46a48584a947358c48854a18bce119c3435207840e481a8f7d1ef2693473ca3e406d80da4d22a4fd1812759527607e84cb22c5526e7a184e11c9552667848f0109b23902a4bce451c9a390420f8e48a723005c9c854939e223c041fa8d889b73524c6dc54959e52524e6c283ff1df930966128c26a923361479684011df92f561a88bd4a09b1ef49f74e9f8c523a7a821c46b0165359e482802f1acd40ee81d8ff7200a12fc7f7503ba07612f426a9042a0774134264903aa91f012c0248e8294431b34510548d9a8215526d9cdaf1b66521e6c683ff1e0936ce2018db31afd3026a438a9d16120d5c604548b9d3209bc77a505584d6415475454898f7a4f7a6afc7bf1abe47c2632c55d18c9521ea43835d06a22bfaa43ca51069e2a4a5eac16317a947363de86532399521689d85f927bd520e2fc8694900305942ae8800a9031efc1c6547f8aca378aa3ec7bf0d2551ee79e8f011e3a107c7995479a27247168e28690a8ef3b6c79f87171e8551d63de91cca8e707fc3e0858721724b12a38d1cf23dd51be547885f159951b61d283a3082151ae1d283a3081951a60888502a8cf093c0b78365068d5196141891aa8c7041c3675461911a22fa7cec5e71f3934d61a38d3506850b7e42182dea8bf0dbc86b52c98e524b226a6c7b90a4e35343d451d5858216b483f4cc783be079c040907e90af18fc231842a908f0dd437a8309054e1e4c4238857198e072e0e58334a05715ac3bd4fe3822a05626fec1fd23a9246e6fe902b1236111c2218fe2a3ab02342b291d4a8bb0134110545b9f0e3e5c21b8f8a9b57369c6d5490d921a4b32a2cc1ff0b0d515e2b1900ca8ab1e843cc828705061df2a29c6650b5d51463e090bca89f4ab42c2544d87aa332a976c67d07aa4bb2510c1110969287e5108a1f14552886510830d0616282a510ca2102b9398e3dd8e629ad31ee46b450b18f421e64858544b820e13f2a24c4870819511e1ec8058a88b18ac3ec533180264cc29acc7a10f324d620cbc163032d510e1aa8c10a8830d54604543f86ca0a22a01c25501013f96a0192109f6715746174c0f8bce0fb2553c0cb08e12a6654c8bbd181e0d545534faf818e0162600c6f30dea30026d3cfaf07fa100c6d34faf9f660ffc6d64dab9f8e3ebc2008daa9b733f946dc4c518aba158c628543d80420b0a1f2c5e707c9358e0eb8d62a877006c0098229028a0162a1cc7a10f321b8c3be42b982920ae2968d28325a14ece0eb93b2935326a42978527134d2fd61868bf49c3338642f384109353274429289a8a86f0a241a28266a8570414a154c258a5e149c61245df8b7e177aa1ac11d1cd550aea1592dea8671bac63c543187ea10dca17c5bb20f550b650e819096ff07dc1ad8b7f27892a6e1ad834d153550ae2d682c095332a64542835117592a661ad834d1531509e31f842ea84b032c24053f5931624bc1ad89669f7b01c403781f08f5b1ebc3d6829705323ef2703c7af0f5a4fd49248e06a847004c00a80d6a83f043419d82bca82b01441f44e058de60f247028510834b01c40d2540d8c82098aa05c07b03e150268e29138a43b14b490e5407833a02c2a02c47f275519fe0ea867ea8030ea41d184fc81e3075c07853f78c3e10426aacd550b054fd63208260939f4a0c4e753e78aca064a45dc57111754f763cc87a726694f6e44d8864a7a30f242c392ad24714f2e061918ca40f481c91153c982820c5c48853c583ee0d6c1c453c1894e1b3a806c30d2019))))) (q (q (q (ReplayFast.packedGroup 6 0x13bc7b38f711f0a3df43e883cf1eb91f4620288a10fa1165e7608ec30b2a091431287f5006210fc22383a101fa165c43f804b2a8612647be8f650b66176427a86471f023ab435a820f00d21f6243fc5971aee3d6a2cbc595048a16742d187f5097210fc2238d9300ba0f0400980111b2a0fa42308f6709ea3daa008c0fd074200c402583f90021017607e83a1097200c41f784051b2a012c008c509114a165c2c783d310fe20243f68011023e021402e4d959eba13d47b04d938b2a1fd425c86b51aee550c1f78ebd114b03f4018804b0a12125c7b488a49aef1014aa148a1802611841f445959b2e1fd422382450b3a367427484f50c4a12e421f8d991b2a36846cd83a101fa010432385b90d6a0f043e88d770816364c1078d9f0a1217642ca42458fea111c12288a11b3a13a46cc48a1848a1fd445084e91d852286223843f048a3d7c3fa8f671eee10bc2778f7f08c23df47ae8031079f550c20583cda6823e0a122c7f5097210fc22380fd048a3d9c7b88431085e14cc22984611b3a3d747be804b07f214241e7424581fa1fd425c843f09ea550c1f783cd1b2e102c2028da11b3636546cf8d930d6a10bc2ec850908a6091424b43cdaa860fbc3fa84f501fa12e4018843f079a3d8c9cf8f74879b550c1f787f509ea03f425c843f088e3d6402588a10d6a0f347b28499086210bc2ec853308a60f449a19566879b03f428483cd092e4d0c9864f59aa8610143fa84b909ea0fbc07e8031087e3d647b0939f886214ccab388a510121fb49cf48a180963dac7c08431085e14241fc853308a60f3e1e78494848b09144504f7f9ed6336c7c24f6990121fb408f808d00b93d7e7b88f6319b63db224ccf6f08163dfa1e6c3ef081610147c18f691ebe336c217843100963de4229853301fa14241e78498848b09141e655a78a8612d2ad2c041077d568e11182a2ab43158c79e55018e025402901c1fb06ba022c901526f83ea0234937559f86a247c23f0c26d0cae1f8488a55618f9655826d3cda71b5d567627a87f4ab3701ac0c7843d012d06f61be81db03c60dec14281bd06e156662a18cf8872b0dac1ca528b8aee4a2a2b3c5670ff1072620c874702d234645ee88b50392226422e433382c60cca645c4f50b9a0f1214ac5c70c7a08043b99599191613ac0398c59258241c48ea87012a020a5494c5599a0da41ac1009299191551f6329947c81cb080c0df40df81be07240725597817a4be2acac55b08322f728e1c0bd238632325eec58517ba1502863c437218d564e3c68334ab230dac9744c99993203baac7c7cd1ab156362db840121e547168e291a2923b1f2c48e4bc78f7a2f1aac5c7b90b09502e12f80772815562633895878f7a4f7c9bf55858f7a47649bf523783ea48daac1c991004d560631d8430aaff18740e8557d8c16185c2d7557ba506146c0f8810725bd41462dd85b70b7a4142713c4bd09aa389aabcc61d0f920c6439e5577a2da1aa2abac0310312025aab9c5db0bf555c63158656a97752ec6e3818d1ba955be475931aaa870104aa1556d841e01a43e7556b81262412ab4c50926194d7e01b935e899b03f426695678d6a1262429c7cd0d510b7e16f8852aacb4dfc85c948091531bfc28b46e9916622a2370c6e90dc216ba341c3810d061ecaab1c203014a0702aaad16d0d5d47a60fc91e882f305e4aaa420b84160e3a48ec315123955861908390aabf1bfc893555d8d824472aa4c3a70b8e5522aadd5150d821af40f4851aaab3186c3575557807e0f12aaac175004d287639485ae871328741c455538e9a1552919c17b24651d563a887550b5d0f0e01f83c2879f4d0c1e7555180fa10c2aa7c5e10e0616baaa6c7c50d59552e01d80750155552631d85aeaa8f168c333554589da4e3a456c89f1159550e2e883c0aa8300b49b6553f8dfe4472a9ec71d08061802a9dc01d04520af2a9cc27f258d1086314842098ef012463b553780824272a9ac5c524262f9611c81588a2344ec5f285109c0b030c702514783fe451aa99c6df0dca3252330c37f0e021eca32dc65b0cc154c633d94bea75301fc9d4552d80ae54b2307c60f0c0616ba9c5c017271541868308230aa5f54bc4f5809113b954be046808f149146b604791acaa5b17bc1f4552b8e0e1472a8cc67b0d56546414f552997c20afaa93c3f11b01549611b86aaaa473d1c78f843f1bc5548636486c50f65547e38187b30d92147aa8ec5c90781546e06682a0aa330334132551786422af2a8ac6bf0d7a1eca486c1fb0f7624341c655138e9e0d22a88c1fb069e0e2a8ddc0c3237516fe2df8622aa1f198c0e8550d8dfa1bec2d7550b8cc64bd2a29c65d28a5542637f92e0aa0f1f248c186fb0dbe1cdaa82c66f0d2509d60fd8274aa070c0c8b5870519b1540618d8880a9ff1bfc39a54fd8c364f1a13ac27501c553ee3808098a9f30aa417854f18c1253c2a7bc74d0e921e7c63586e70dca462c1ed90dca9eb1b9c635537f8f7a4b523d4c7b9061a4dfc3d454f3884e11daa78c61521b953be3e1877aa9db1edc96a88c11186241c479871f0f221a520dec779037953ae6768cfb19fe33a42679072a9d31b7c63554e78dfe1472032c4ad0aa9018e032800100c553962de88c70d6e4432a0dc4452835538ea438d891e7e100478054e19e863d242678f08a90f521c20183fd1afd) (ReplayFast.packedGroup 6 0xe9c1d493b68c071f1c907419b833619ec4a24575874a20c20cdc3a9074e066c4ce923312fe0dd42ba86030aae248c0fe8281132626444a280bd07021f14677874d0ad624b43d98555133202340b181d503be203c4d087b923ca064a407c6610dfe25dc4cd85210276465c2c0419b8c06155c49181fd0502264c4c88945017a10640cd864b08ba113c047866312851176445880f1126230c9ff845c83370a044c989910832180c2ab892303fa251405e83a3074e066c7108483138e161445e88c3112622c44df908108ba34644a1878f12fe023c86a8e1b125a260c1b48df6938f1ed43dc91990c3626824dfc2811326106444988b108ba34643c7897f21aa093ca1f892c8337180c49181fd132225140118019015a02ac0da81af033646640aa815903ce5492301c281132626440118019074e26c40558603133a156c20c8f1e936b149c14a899a8337156c14089930f6a1e542c29467117a066c4bf49b187460e9c2c5498384e24b5a4c0c3a90a5e14944d0953f133525ee28c899a92e31884a3649459322248c1408993133e0e8c1d384870f7a25148fb864b23ad251649181fd0cde262c4a289599342251e2979484928b248c4c58d9b124a266a49bc4192b05249e3739400883b023420e48318dde1bcc946899a85031a141404783a4662672140c3a5074e035423b41cb83961e0c418852b0501249637f9282923b0e941d3867908ed132e81c8ff30992412214ac3a507524e62140c9370cc6249c14086630f8a340400c874f24ca1dfc14a84ca8503180c1d1891d075a3f9c3508280923b008c2d58265136a26044c88945123a0cdc49291e312ad24de3e28927004616ac3c0874f0a5624dc13283a31f8a3fcc8238eb5075a09b44a244cb87460ea481c8ff3099639da49bc7c50dba1e043d085ad0b42542c37649278c0615842ac89b4923b1f0496c90b92a2111be33c846e8f07072c3c1856112611e0e29583a31fe60eb4498460382e24a72140c3ad07460e947fd8db107f63f520e5c3a3074e24dc0e5858b1361072e0e58171138e05bc4c181e102be168401185ab07460e9c14089990c06249c05289b1128e09942ad834f066e32947e68959237e199a301c7c103fe1d1c30189bf2b2a26c2301c3a5074e11dc342867912b2272483c89b0850320c41404471a5ae490c13b4281839607840b889c7074a0e9c1408471137e4b6c4d842819392072c0f08603124e05bc4c18171138e0e941d389b1090e41e41404603839605c44e385a10b56485405289c91362251c33386530ab63d1a14dc0d50f05072e0e5897085031e0c4ac41cb8b4216b40e586ed0dba080498e81c083974a744e385ad004a0a044bd82c118b2260c3a382a707525584a9f8999138a0c1c1a686f903960e1a140c7c30b5a0094380891d133245e4161874f23da1e04947828119fa251c1ac820102825404675829a8b07166c2d286032aed06560b181f90f72149c2c188c1117a22fc483884f101a42a40ca82c905a24b32257c6c9095d3dee18d91de9ef3080494c47cd84121f3418983969eef1d34a7a84b49eeb54fc87691788a931ecc2a48f709ee71db43b087b29ee3548425a436586ca46427b7c1630aca0d5c04891e89edb05dca014f6b83f215744094ac58ab615942b08ac49a8f110c21c8d468c6f18dc31c87b29caf19ec72b463da24a16bc31e82a09ed328e42968a329ecf1d6c3b085049ecb1d9c3b685049ec71c049704f5fa536509c7af4f618222209a7afc007053d367624f81471b3939963e1873c9cc31b7c37285ae82af0804a69815692eb25d47af8e6109aa39927afc4d709b23ed27aec7c727453d6e131825f1eb319141a24ebd8bd61bfc1f64919a7e61cea049c9190066024a6d0c63d1b4122862d488a0943b0e941ed8a1c9d5b14b46154e5f8a4e30b272ec0350765396e06580c5085d12ae1d283db028e146c25585ae9cb300cc699c5b70bb634ca72bc7c50d5d201e26088069cab0c9c9c0824a9b43316c13080770545303e33c8c0e9b3f3cc479484d51df9367637f851a9b3702f429291d1255a4dfa6ccc1f90aba16126cbc6e129fd36560fe91ae9b271f148cc49f1869641546e644918802124464248a59e9e37a41378eaa9143094c84f487f8bb64efa008c4c1002121ee10384868fb346b44f847d188c254b22cbd3a9222210b22cac07908ca10b224cc45526a109162d2859f0c4501762228ebb2a86091402e843f088e0fbc24c8f711caa3d8c8d284f70fb64cbc2d8859f1eea3dcc9c78f6d079e3dba24cc40b07de091402e84470932397472d8e590b66165472b83cf2b3a397a2cac05d088e529472d449988160fbc12284470fb64ac47c28f831efa16e41e78f7707a713c43fa43cf8a12176438a84bf0d6a126400683d327fa21ea1e6d39508c20f040098015264e0fa202ec05d048b550c76084051d79017612280150fea12e4018843f00ba13a41e69543079e3b0c2ec85b9073a019c07e86b509323d9403f8d9b1d5a012c107944489331ad42dc85090e2a125c44f88fb0da90f3e1e784990022367c2058d96879f3db48598f78879b1fd402e84e909ea12e47c08f7b0022368202ec245002a1fd42238f71079a3e142e684ef078236747be805d1eed0f362238d9d088e3dc4018954308160f347be42458fea00c421f8447048a168c2ca859709d2)) (q (ReplayFast.packedGroup 6 0x15d44d087a106de22ec0cb82c5132615e406583a5074e11dc176897f1c3226744c8855b03962604679899f0f7a15fc45e88b10f4e0ea44cc853f0a2e266a176c2030046006462c91d525310b161d38e19133a065c10182c5039626041f7819b12aa008c2d5845308be25fc3a7926506d205bc1e489910902098c2b882ed1a3602948ae8999112e229c238445f833625541d38e19133a009400f80230032560c22ec55b24810f2601185ab24ca0da40b7956304c50bb60e5857113320eb44c842c58396065c1d183a5074e2a9c4c98991058a24b470c899d08324b6c7ec8571075a2662162c99103960e940cb83a7154e264c0cd8955018619cc4c083790b5a009400f83a30b4e0ea40fc85650b0222f4449845f1a360f244ce899b2466203c2b584e7259e0b144cc815f046225dc1d687dd1d2a0bb47ab41cb832e009400f80230032262c12381cb2b05091e1d283a708f62a9a0e5c3a70752072c4ce923319de203c2b5897f125a155c4cc81f908ba091c2c0445d89ce077c407856b13320e941d4852112f5072e4c981970336255401185ab074a0ea42ad84191a36490444a889312fe22cc45e845d125a49941b4816f04c6558c05285711332072c23f899f227214846b1897a88bb43543c38d9883970e8c1d38fd90752405c25e9018832f1174407899d0396020c0cd8197133e25544918025003e008c00c8c930ab6560a22ec1cb0106065c4cf8923033625542ab8c928397065c4cf8923033625540e585571926248c1d4846f133a33bc22e446f924611bc299819b12aa065c4cf89230aae468c45e90e7221608f44c8857320f249944bf446f8ae211764c8808d1259072e49181fd033625540cb899f0ce20e8c1d4880f13062674325856728ea15644da899909fa1b9c4d04197804a007c01180192b06066c4aa89230176072c22e855703fa065c4c9891d08de11e40f081d903ce262c4c085811186420427384e3133215c4496808d01c1139e1d383a92aa5138e4c0855703fa160446088a7075a11c425c88bf111a0e941d4899d0ae614ec0dd84e7022a1e7c271851f091e266a29dc5730b4200641b7821689cf1f143be915d0c96250c04791e088e312e42ab83a707521b443ae877709ce155408a93d8832f248c0fe845d0aae072c3e2819b12aa16b401284710cc6065c4ce8d1b0832490444a889312fe22cc45e874f06ce16142c0877d0f0e1ee486a89a1125a1b9c62c899905821c043a241978cc607f42ab819b004a008c2d583a3074e0ea49198cef0ad6099c4bf892d13320234144834b0eee3354733819688e3248c0fe819b12aa0e9c1d48943011e49a423887f7047e224c4bf8d1b0f0511764d881cb8f8a248c0118019015602b41b78663039626642b887810e9e25fc2b883a71c3226740cd89550ab649044c9891d03c2076495941cb874e38644ce866306de05fc04181cb036a25940cd895501760e9c70c899d03fa11744c9891d03ce19e4a85880513420c142ba921c88bb157c68d8419112a224c22e88b3117a112c2c28581097a1e1c29d41cb8abe12e43e2819b12aa072c3c0898b0e9e1ae44bf84792482264a40ccd1b2b051d1629089c68d730e9c23792db132511be1d283a708dd159e0cd89550ce2248c0e4c1fd238d066e4df819b0392325c97b90968393066c01185ab074e0ea441881c9133a48cc2b3899f23c6198c1324567839226744078991074e0ea42b589990aae48cc4bf89bf125a07e48828247917e20342b38964839326fc49681f910620a044c9855d048e262c4c08581117e223435c81c9133d1ae632586631322250c20c8091089d091e140899303360e9c4c884190392267c23f8f1a83930a044c989911062091c3bc8761137e24b42ae819b019216b401285a10b561a2433787bd0cce07244bf824f121e32943194247937e24b40b2855d03f220c432582811326247c0cd828b0b4216ac1cc83a3074a0e9c1d488331316264420c92db1fbe408c804847f133e199c33787bd04d235240e495950b6e17644bf86b90e8a093c40c8eb3105e091a419c025003e008c00c89370aba07e44c08581117a22c432583a3074a0e9c7ef9009203643541f9878f2052441c350899e906326fc49682811326066c0648023074600641d383a91066250c4c880b101223884675847f133e194c70d8419133a20c4a464ceb874e0e8c4c88023003226fc41980b11c420a040cd848122ea1f1411a91989067009400f80230032560c4df892d0aca07e40cd8ceb12fe0a044c98833131626042c088bf101a22f44588d191b3520ce1408993137e24b42b2819b19d625fc1d383a91b6220cc4cf866f0f7a07244ce874d0cfe15526d8c281132626fc4968565033633ac4bf81f908fe267c33787bd220a22fc40681c91b372674407856b1a0326643fc896499d703242d68025049e0d9c319916f194b088c16049bf8336080c4df80a52391271e941899a937f16842d589bf0cce066c06489c9138d26fe0cd80c9138e26fc4e4c67b2b4526fe1409109132626444a189bf133d271e0cd89c7004616ac8f182650b5a00941608c58938f44244a18281132616842d5899f1322199c4dfc653074e38644ce899108323c8a4c1c3a3074e246c4c84945ab22085a445c7b90f7a275a102c20506da0e3a0cdc603033520c601185ab0f421d3c13282a0901f) (q (ReplayFast.packedGroup 6 0xe9c35c85a1a21e450228fc2950e4e12e41d3851f13520574a36823909c620ca28fc51f0b42006410b8727074e1f0c373916f0e9e09fc3be451f8e4e12e41d386b92ac20c8c00f883306b6147a419c3a3074a0ea47c38f511f123e3c41984979fea142407f86bb115a125a35cc295074e27440ae898906aa1ae44de47278e4e225c14a8894912f148429389ca912b271429689d08e4f24942d5c9710b4e14842d545a7938a14ac4d343a7804a0e9c66a85a7052a2714293882313950e9e2d08019042e0a141d183a70e4e249419188950e76188430e92e10f4e225c71089b30a4a268a44bc3a5074e120424580cb08ed2256191888b89f20562393c5a10032085c142834b052a26a4a3682390c3e05644458115025a22544e887271379225614a85570a4e24e40fc88130f1b05943c6483387e20ffc6d4482f89aa3bfa411c32302b120662b8893c8f071efc34a472787460e941d4872710321e0c21f882f1c011c9e1d283a910461c9c21c8e250a123842418c3632ac120be2848dfa8f070e8c1d283a707521e0a40cc445086e2062411c3a3074a0ea47f785091fad20661d283a70752382c2848e148fdf0c1c4be47478c361042393c3a5074e0ea4812850920151ae635c872708721d1a3f3c17f0aae0e9c1d489c513a2558400f87e706a2261491985728fcf558400f87c10fce1fbc4e687f782ca3daa3f7c1f9074e0ea4919898502c6204a3f3c3a30752130426b8fac8f1b15ac4e647839fb614247e8474787460e941d48fad0a123ea23a2c30519211c9e1d283a91bea14246fc471f811a324a35cc3a5074e0ea47db85091f751a3e38087388b5714944d245a7804a0e8c00c83a90eee334c73345798e7605722bac0ff064e0acc84491148acf1fbc3f1936a8a7704b427f451f86a2258a273cc57003d11c681384711fba10f470144e386b647f400f4471886a110c70b43918f960e4222bc629086e19521ccc5030eee13fa123c7012af104ce09985ad004a16841cc83a300320e941d383a91b123c0479994931e223c74025802f1242091c4bc821712ce0b0476280ff054e4cec13486f10f9e44540358ea304fa3782123cd8907460e94a498f01005e3c441d48f33048e16f4264935c850310e46f0424782660e8c1d294930b42006410b8d891e0200bc7888025074e3d0c82e9351215653443f693f5026221d477784b909f20ec41429464826704cc1d283a3082217cc3de824705024f7c3de94592276007c0fc910912610a06338866f12ae0a044d54247874a0e8c2088621048e04cc2f984572272230c47987bd0d2a11be338866f13860a044b044578aae156c40789d4848f04cc3de824712162314a2c82ed8c06007a123c1330f7a0e941d184110be6091c37787910de64a0c22b89c50ac20bb222bc2470dde4a0c379878d02661ef41d283a3082217cc1d484570e4a1b448b084fd022a155c89c88bd25a622c42b58571139a24e40b290d5087e064a22bc6f50dde4a0c379897d08ae42ac00f44578dde4a0c379830d12e5091e09987bd074a0e8c20885f30e4e0c1412394592276007c0f987c7072d0dd678084371e39091e1d18247118623cc1ba84371e010dd61d283a3082217cc3488132848f0e9c78e4133874a0e8c208861f0c4217cca3583ef074e0ea44db89d708e211bc49482471382222c09989d30ab610642bf8db71fba408480388c10096241c1ba871e82670e941d184110c3e0e9c1d49233130e04cc70c893a82670e941d184110c3e51ac2f9862108de24a444582471382275c23889b707de0e9c1d481f90b0e230445f8907101a1c9c38f81331b6e3f74810900700960dd62de84c921e504ce1828f6f1296058c2b2837507460e942718fd308ae208c099891089c710e43f38c97003d11c637786f3139d11be06c89d7136e07f46ca848711860a04840895f01760e8c1d38f011e3a10e4070445f8b7609bc32a888912090f263cf87950e710eb60fd956485db502434a42c58bba51720e5c73703371e7c3be4197811e037a00fc025003e008c00c9583058a24b40fc81cb1302066c4aa8025074600642b28581117a224c1e4899d1a36264c4b2819705da26642b98131075a50d20cbc3a5032e032c1d384770cd233cc4cf82c5125a07e44ac81ca85db0bb422f897f06ce065c1d281cb13020b1449681f90aca160445e8893033625541e4899d1a36264c06583a708ee33cc4cf87bd0f4219a43d38fa3118623cc373877d0c964d8c347445f832e0e940e58981058a24b40fc85650b0222f4449819b12aa0f244ce8d1b1326032c1d3847712ca33cc4cf87bd0cd2213c1bc85ad004a0c946aa8355058615d495389a122f225da1e4c1cb13020b1449681f90aca160445f880d074e0ea4919880f0ad634044bf42ed858a24b40e5819b12aa008c2d583a300320e9c1d4826312860bb44ce9233101e15ac4bf8999132202c411f83ad0122373a176c19b12aa0bb44c982c5125a07e40e58981004a007c01180190aba160445e889310310bb6162892d03f2072c4c08197033625541d28cf3133e264433891cc858b072c4c08197033625541d283a71c322674162899319e6267c4c886710ab60bb44a186531a950bb60cd895506f20e940cb82c5132633cc4cf86710f7a0e9c70c899d1322156c0e589810afe22f42bc80cb08ee0bb44bf874711a2) (ReplayFast.packedGroup 6 0x484a6aac4f11a39352e38a83fd075e34b6438886d11da23648524d2b88f2556268dc4471e0d346633c8479245d340637f873899e708048fc812d22a133be0fe80e099d71ef434a456d8ada10c23fec1fd01761ef4338889d1126453441d87fd117a23bc885829301c603849bf858525f61a54024802b088e18ac2d9840319a7195c9a588e88e3f159438f4b4baae22d2c9954cc78936146265cc95502a932ce02a8cb2996f1ef48f94ca58dc6128427e4c978116486264acfbf08763f2a44bc07f0c8e098a2f4c16f112d03960b7836901c907762f485e503b90b7e16f92a697bb034c0134bc7814234ea5bfc20103be06ec553c09b01422552491c56d1245275e0b281f917b927560fe91b493a713cc98b40018002003409049d18bca178c4e7c059004d27360389406939713b48a149c78b5e245431140ed824a03b23eac36f038518063ea82c48bff18042c485fe938b09eca9b483f805a01822f3c5e729bd1ba684a821f0f9e0a2c9c2446f907e40b20abc6e908dd006600c81568c7b006431e49c3803239824e0c01928a5160e00c8582937f006494f48a1803222824dec0191b2d26de00c957c8dc30064370475580321d524dac0192a9d26ce00c957682f300640bc49b180325552308c0190c2126ae00c923a93530064a6049a7803253c24d2c01929ed268e00c94c693430064a83499f803254324cec0192479266e00c95328c0b0064302460f8032183a32dc0190cb5266600c91e69327006466349918032455a4c5c0192875262600c8c94919b00644664987803232e24c2c019196d260e00c92f09303006492b497f80324b7a4bec0191a5525ee00c925c92f3006495d4977803242b24b9c019224925c600c922c92cf006494849658032460a4b1c01922d9258600c909e92bf006485d4959803243f20e2c0190389255e00c90dc828b00640a24955803241fa0a5c0190295009e00c80268b5f00642d742f190c22174422884f05e1165e00385971cda546a2a2c6c90a8a12da473c6b51d62239c69443b180660ec240cc4d110311e0e338878292970d9c93641bda63a06f22bbc5772ab525263a6902a928704d4a7c492f81a24bba3d6c7ad125d1d1e2928746927b1f04a2c493b83f65202032c17500c924e637d94e8879b10141e64937803245ea498c305296524be3208e0685731c1415c492d8d024bb200fc525003d24ae1078d2c9253034ca2349278f764a2241bd11121a505a60b48836924b4af42c2492382e2080495949218286539a48fc55d24a1247676083271d41243ea89837084eb02f413a43a783f60e9a374c6e90a7d24362b2925085e3564c178490b8f7609d2076c019040e04ac92e92df013603b2482c01901de464c063922c812b1ee404a48ff80321b9c3cf94f118d51f9e0ff866f0fcd032e0659322917706d4459c075243522b634d86a32a29225e1b481be8faf00d43eb83b4912b52f40aa4883803249740aa4833805e239240cc4d5097e3fb2409c4d1099e12ec7f8480fa97639c23f7cddb1df6111479147e78f7e4f8a3d4c5bd07691e8e18f95908f1b1f248cc47478ce64f2a393c7c926690e963e083a488df1be423745ab811e03822d3c621047515d63d0877e87271b4c186890c8627082418987c706c60e4a29dc02f269d139e3dc857e89c73d1c8638f1e891f1e7c3bf446f891e143a1d4c30b215d0e963d19458874719e4354419586aa15740ca439583fe1ea2176c5b5110623fa14ac7c71ab104ce0fe9584804707f48d9401f8ce64f4200cc133052a00641d2802307460ea42908527003e272c49e84ff022a057440789d505da0d2c27142ed82ca0bb43e08f6a803f16ac01189268033008c1d183a90032271427e86e7074a24e400c89c503f20ea401183a309fe25cc08a89d10f72203c4e681650aba204c1ad835f003e53344a440258f8e0e5200cc4b9074a24e401280190ac604c401183a3075239cc73584c11fd90e9623783a509ce25c42d344e78a420e942928971134911be1d2889711290e9e33791ee874b008c1d183a90a75008e14a8023135215d41d3852509ce155c1c1925119224fd439388328047008c14a85750a4e0e944b889d6874b0a542ba852708de1d1c3de855728da17cc62b83a5003e1a540ff8bc711ed1d1e14a85750a4e206444b446f852a15d4293855728da17cc9f783a592e211ba011c3a5074e008c00c80ab0ae21d1a1d2c3a3074a11fc2064747852a15d41d183a50e8e225a2d6ced11daa10dc7704575874e008c00c8575003e16b43c6836b01611e362ba801f0f8e16b41d380230032440c05545ad874e06e42ba801f0ae2558444a4575874e020c2ab89730f8215d444a89d1061a15c449c878d16fd15d64b985570b5a00943f382c112fa15d41a6835b130a316449c47e78f861c3c1d3831b0e023d8c393873912721ddc3f34727836a06bc7bd4575860e451a28fc6bb0ae90e9e1d382950a3e149c3938939136647f400f87b912e60c3485e47278ae21c9a35cc20122a206ea28fc51f0d720a5439389710fde15c449c47ef8e4e14942b8892e8d73147c40c87268a3f155c2d680250a3e0b0435c815d279224ac855801f06b6345235cc5ad004a0b0439383192a0208d40ac84f90e75147e14a83a70a3e1ae4ab09179003e25c441985250fde25ca419c967060e25e235cc51f060a)))) (q (q (ReplayFast.packedGroup 6 0x316e2db85b31e0d174e134861304724de2275c5d30bb617641f48e82867f0cfc2758cfd00e609a462d80391f913f5e2e5882889d70cfc13482072446358c0649124867f0cfc8ba867b09d608dc86e44eb867e45d4275822501920e04103897702b113ae926833f84d246d4990934d09d64c3c2d1859d0b520cfc7eb83172a9a081c07390c322cd3f5e987833909d6168c990820722ae4bac11d92211fad46d610382691ac61eb486e8239294546ce6488c2a80bb374402e8ecaa3630e9461051af8a2613fa8d6c7090601465e1048cb0a3071c249104fb180f63ec28bdc2692a69444e66291129a0f484c0ac4519893e1462668d3b302a912ae66884ab1a0d1d5e01b815886930d243a98756a2e301d423b516d8b8a484a544caa914f20c2454451678b5e1c3448a5161a15a273601b89cca2af171488951518f4e1e6439c4f619ec221f28a6c5e32a55419e3cf9066a24b4b1c62d9267018a07c2886c99f0e69419e32487088eb31d6483340b19cee02c2370c6750dc24f72883c53707d9440e8bf823085f70bec44250fd83b607b407550dd8f8a1aa286ad0d30821097e12f8261002a167410b50d3a63245f285ec53707d5035e01080d6a17739c4376859b0e1905f68568e7702f90bee17d82f9047542e60ee8e6aa1131de48444f719ee2246a859c37127220b04a8950ad81d2039c0f850a58e121eca84fc0d112f2055284bc7c30cc1424661c855b185542260ec81e127f541fe31c87530b5d41e694587070b5d41862d4826487b70f6c2f850558822105423c917ca093079c0ec815a8eaf1d5c2d750478eaa4f02085c10b227940e61b8876f110a544a384c7090e0a16ba2a9c1790aa5190e32187b2a057408c2085029938631aa398c72d0e621eca813d09b273136866d0829ea04b121c209502387aa121a62dc33f00f6316a7e7c7630ede1eca5f3cbe70612309a7e4c38112aa3e8a117c9a90f01015602a822e9f233e447e48fcf0e323f1a7e4c7170e3a3f22810c79d0f5e1aa2091d10d0245356e01785b71ab53e663a485ae98a331445564f95933e1cda4f0c091011e27827c8cf991f2a1c547c850198472105269dcd411a75405e0038e2092332464411500ba7e60562804c08b153d3f7e9e981589c2f45f42084d43aaa615ca3cac79f0f2a1cda661c03b0cf6330c7ef80ad1a8602c266fc4d719be1f5c43a800d1c2d401e88884869fbf07bc23f8fde9fe708048614fd18cbe1f14456875b1fa1145666e87150a2a21b215dc2bb0b5d3fc64cf89589fdf1d9c7384fed88ee121a696c71509aa34b466e4fdf807602b27eec2e30a0e1c327edce710b5d3f5e1188e6b02de4b2a7eac0490bb64d9a4c2d3bd13093f4e0ee8230934339dc056469f8f921d3c32f899f0f661a7c33b89a09fa307742d74fcd820a009a7e5c9570ef53efe4aa88049043208456f8ae31f7b0c2c0ae49ed93de27b418589fa9f7705e42a84fb7a51a2c72787c081004d15363aa854c8d5b1e5c3d386ac97c304f408948419dde37847a18f4110823cca5e2c7a50aa5233e5e2815c91470e741d08f0e910b2f8416047e18c561f822ccc7550aa514d687691f527ad10862dc8629073e14d435a88cf0b32221445184209f6b142407e86b5268a37ea5e2c52f17892c769408b230a4e2c720bbc17702e6009a37dc7390df60b0228ac8d90bfd08be28a822e8fa711f43e94fb3869e51ca640c203019232040754fad86fe05040f84fa986361c043108e649f47081c06481f085ef096c0bb91b10541014e230917c809f014c02781f08223044436682f69f0b09f49fc4f818b6a42424e3c2692a6d231e2f189c6903f1384463881f0f513dfe666819d03e13df627c93129ef31d3c1b1877e9ee701ec0f84f71885e10b43218550996737946eb84011ad514de29b8cb28bcf14dc2f349c78a6e271a456c53711593dbe29b95288c6f14dc31b45498a6e15227b5c5371ee13d8e29b8f789eaf14dc7b940198a6e006275ac53728153ace29b957a8d0714dc3414eb18a6e547a656c53719593a5629b94dc9cef14dc7de4e738a6e5482738c5372a2939ae29b90608cc314dc3304ccd8a6e3332664c53719911cfe29b873e97c314dc5f049778a6e25da085c53702152a1e29b8a86922b14dc48a495f8a6e257a4acc53712b11cbe29b872e8d3f14dc34f42b18a6e0ac210ec537043900a629b80288f6714dc3d941f18a6e07c25f1c36f02e215bc5f1438983ee0d441c491709ccf080492d4c818a6e028404d8955014a08041c080c903e23de44d58225190139864cf87389cab14dc65983e89c4b225c8fa43cf87ee16d41e74bc58a4e2f1263ec52518f90ace35d82b297af149c5eb4d378b7a34da70dc5bd22c5385e3f6883e9c2b16943764e1188aa37ea29bd3f10a6e4faa701c3f91c05382e137941a9c0f178c1f64e038a1237ec9a193028a6f08e429b4e018806018429cc539023d37ee284908c8843108400795669bf30b44a724df78b6e00d41db4ac9951a15745fd4ac39586149c5644df598ee32126e7c047267936de461908119dd31967d98a9e95732ae42b18c6495732ae42ac8ab49b6316a42cf86669b5318749e3873b02b24fcc6cdc6fd0df61e9c32d92f48c6b14b48b3450f8df2143a2b3c6350ace566a36dc6b70b7218ac36d88fb0de203d472a4d97819e034c4bc4d598ba2) (ReplayFast.packedGroup 6 0x2b745cd8fbd17652b765628bf9186644a455e4ac5861a0c245f44911814602744cc48cd87f23e6a178c2a702c60bc23e9ce730a3502566cd93c6809f013c3e9809d012a081c3ab42bb85760d1a44ac10d03e1220e685844519391f4e6b1809512211c9689f8d5d186517b63dd838888ff510c0ae4095812a08e4103804f0146027433187c52a1e532c81080e708fe45743c08955197213e47bf447f8506013a04ac04f0cc650143e287d32052081c911809503c2079c0f680c5018e05544bc88950472084c10a92eb29961aa44bf89b31d66509c0838065019615cca3d42bb84ae0aec1a2447d953630fa22ec5a90c8a0fcc3d940ed8296146a03dc07b04cd032e627852b0a5e31f204ac207009e02948a98d63018a031c441405f9a8e3282027d3c9012a013cac7805f1b52208204ad3c900be11f430f8207009e11748e886130be6563c04a80cb162a2bd437a8d69149e484c46640cb80be013cac7845d08fa17cc30f80ed040e474404a80cb127a3574460834b1156241c3928b3315fa489c8708b3c812b2c245918af7127a45a404a40ed809e464c07780c5018e48ac4bc80ed272511f622e8207009e017c11d80cb08fa11fcaa191d12a5a36bc02f8207009e11f422e847f23a2563c8f9447d83a23f5c077445d809e36a2116c6ff1cc906964d487b281cb197c3e2896512ae4a2a064c9630f65013e02f830508ba08646608c9908fa11fca96823706460c743e2804f0cf6032464091992446197c32c8cc323d236cc061cb0923ca455a027c05f060a117410c8c9908fa11fca96823706460c7418b87c5040e330407280c329963f4c85c8db31a824bcc02740c380be326423f869b08ba0864660830508fa54b411b8323063a0c5c3e286590cbe47a40728207034a2c3457a8ad50ce6030c8c68b11158a36ba0d2c05f193211fc34d845d04323304182847d2a5a0c8c18b87c50cb2197c8f48fd1040e35741a581a50bda08b47ab873f276a479c0a78b7e834b086466082311cd6255c0098d41034a1dfa56bd0790f651d1e3e28fd288bb48d41039175060a017c64c847d08fe0c8c18b80e508ba2bd456a8b1515c62c3458586f50a5e1d1c90e8b11161e050c67d81551976049c09791f912fe430a22ed27f08b91c962f986a113524754392445d88fe11f43e2917500be2bf456e8b3302ba2cbc3a39451167a297c0a1845d0d422b5c6ae893d069622f486b8b4095af32ec8bd445daa6e521c1d240e596462b5c5848ae516322bdc58b87bb0ce61bd4a28921d14a22c6c2b8812d01ca2bfc1a6845d108e357458f8741197a2c72854c143198d216e42d90a8a3f307540ef80b11a8147de4cf94f4a3e70e9458451e9963a3edc3cf9078885b267c886875b0f65068e03e842c809f004c02781a503461b728f3c20323ce039c83551e781d607c405089aaa3cb29441ad8ae4a3c739c498a517ba2f614ac2968b22a3c324e437394f50f3e1bf44b2864ea3ab1b4432751cd8e9a1eca59cc7a10f012cd659a91cd0a422cf259acb35167147468708b1c82a716eca5a865481e3054c55380f0a36b50cc8da41dd998207728e6c52d166b149c59a51b5a6b2258a8bdcb1b0a5e2ce28b3c6e512c5455e6ae8b08978b078c5e25125a58652c2859c1df010205121abc35714f129de1a7835d14ed42361a38173110a0d0a81cc027275a01927eed47318552b160a185c92142055255ccac515712f563dd8bd49aa7110c6a94eb1988e149c62547079d6254ac2d745198e0e17c20a3c1470a313e8e91c85af07b71c1c1ed44ad895a18ba6e6c0371999356e3cb93b88eaf1d5c4cc42618c8a098269dc7111765312677283ff1af92f1e2b28c9093e310046c748f593e2522c6e643f38bc21c3202fc05f263a0fca02fc0ef04d20fcc2e5882900bd13ae2b88504867f33b464784011a09017e1f986a108fe550ca7183f30b961a6c351847f067e485402f82691a8213ac10b93d3178e44c460444eb9a82172c02f833f242a09a49e982171a7600546049539150e03248ba82270c790fce19f83f309d6532c13493f90c9f1f143be44eb98920fce02f82691ac6350487e89f107e64bac48a8fa287e709a411c8d63040e45b40a943e99bca09c47a5405f80be13ac19f805f0c3a3bcc06c868908fe11f4aa18ee50b6e0fcc1f48ef280bf0cfc775833f01b21a2423f847d2a863b9402f8ef30b6e0fa41f9cee72a5a39fc2ed8d7d005e1004024936687d303641f98d5b1af9017e19f847f2a8611f406c82690c26181c11a86a10d3a1a9402f935707d1017e7728ef50b7635f40178e7f009208341cd8ce91dce40e42ee83f511ea017ca1787b30fca193c85f90951196423416286b31fb9422666d9158a07339fc77a8d7d1dca3ba4773804928613e8e9118fa3249113ae077931d2afd0cfe19f861d09d60cfc814c61d0b074bd433a87c90b064bac81444eb8eea19643e4865f22190cfe134833f09d645ec98e8039034648d410381d12042039c8568fad12aa026c95a90b2989300e41348613042d0cde6248b7518420cdc6094cfd8aca29ea275c33f04d213ac91a92231a82529c87e93d50b9648a410b8317002e422481c49b18f8a197c4d845d3aa5608c2275c33f01b21a24a0280ef08fa550c2e990f92446031ca51823309d6440462d8cfd08023f2674d8dd704de3c1a67ed36500c5)) (q (ReplayFast.packedGroup 6 0x181c30986a105123104934949286932b94350869d0d4a0fcc292852f02ba1c141a58ae5022a181c30986a10d3a1a9402781430fa616a483b83491352192420b922d10b63f84317849b0aed216e297815d10b60c1c3e08c050fee2a3a42dcbf118220a9c42d43f38c0e184c1178c0309f2478a1f8cedb20924c047d3845d02b230fc32d91970d42187c34e86a5009e482c1a589a90f660fcc35e8fe10aae120c6f7846107e2451c6124def8cb61a8430f860702b23e9c9369197187e117488790492416444c98082131bde48ba936c01d024e0fac92dc3f1189d48be1a586a10d3a1a944e78b11135248bc7f08557228d482e350861f0d3a013c1449269090622cc23b4fa788ba056432d8c3f04d2482c88981430c261a8430f869d0d4a013c98087d30b5226a448a8649245a459452285770d1212e47d3522daa8a496c9cc520b82b2482c32d4e71a6ea416222ed22d0cb630fc13d86070c261a8434e86a5260211742d78e71180548b632d8c3f04f60564905c6070c263106350869d0d4a300c916857690b72aa46208c110aba216c9054b9d82ba2edc1858b9ca4d3013c9989306987f45b40ac4c0392ae1df2382cc03060e30fa32dd5350cb6187c8cb87051dad395629b81f11caa033c0134c478a6e07c403b80269827249c5254705a92a2b92356c95500b1196e44087050bc2196c3564a2d8e1222022f6cc2118962aac2f68c12872730846228a2d1896311c1c98bc0a4cf18148ae525d814e027c7df47118ac61c42572cae524b92b166198ac517653dce03b8f72a4bb05745cc830b176138265738b2f061a2c2a054ce77015127860828cac8fb338244f087d88aef15dc98a525b88c2120a8f9c6fd23e5495e23281f0a0134024513517180de45c2859ce511c7209bc6e3446f88de505a7d3ced11dc2374c7d38e96933b1e7c4ce4fa7806618ac93d488991120eca17ec2ff05fa1c240f3863b216537ce0f390b29be33fbc3ad85e712c929165228df1088611147d34df19be611046f8524d874a3192921ca4f011a27ba8fdd131252a068a607c537181d45363bc91faa26f44dc2fd4fa1807a04c27cfc6e30dd616ba6f6ce77015529167d08f9f088e37b23e9d14d0b5e26d43e94a3d948a28f26d1c99125b9233612b85ae87e30fc44668da286eb0dd47a04a458a5a14845224bd782ba14b45eb49cf8102264c4e7523d8f7e49ba91dc73b24731f6c0ac51558936144c2154a87a2aa2a1c8964f239e46024404789e49e472ad40458a32886b10d47914895912a0b0234bc14315ae1a5c3d3955d296d48ce2b18d14a45f1d7c73891e8a45b13e42798ba12239015602a8476a453013c241522788123fb290ec5e321792f5e5eb815ca43333242d752158e120c0a8fcc5bb088a476a8f9c6ff07d547a63d985e70e19479e7838ee504e2375a320c6410c8a1cba69ec74f1a79479639589589b4b173427a83bc87e30ffc1f88da4a3ab19c4a3a4e13910a426c082850095ff1c4461146018a12180221ecaff1c2610f28e8cc91161d054e2c68152a39b22c429e4e138886384a29ec1650a79075e0ef81d6a33305e42aa4ca7994e343c40f8ce4a3273bac7988ec11d421b6c797518d9b5e0572833c7a720cd45ee16193bd195945d671f8ef705a23ae28b4ce4705b23cc258ccb191e8209b47514895821222521edc3db12ad455e71f8ee51dee207c75c46438cee17c2215c643085542961d28bb099b7336c2d495a6a133393c7a682d11d9141e63218430a0cb38f477182d11d6d40f69948e449a3740f46eb8d1b1e0540f681e84410886379a81ecf47088a378a7cdcbf51d2d1fbe7cd87ee8e6f1f0c39b50298f8e473280dd3bd1ce1190e31f86429fb33f64a544fe78e222eda7ecc54322b137fe7218f1905b23b9a6b1cd63006a00cc6e3443d9bfe10f47ec4fd78ebe5322383c10528d11a5e34b87069f2b1f0c7ca4c7d831231f27e9c7c30efd3f461bf90a49cc31f0c7304f9b9f364a4c6f34f9b886e10fc6eb4f799e0237842228f409eef4444896829a9d671e9c3d086cf1311387677782711bc1382e261903c9bf353846fc8f0109b63cf2216c7c3085937e626a84d11e0536be49894771dbe1c547714475931211d26b4c9730545358e6eb80311c81351e77e8ec11e62207c7234d2d8b36551a66fc7091339330e7778f4305b2392a65ed4190ffd10e67848f25087237a241ec83d21324caa140cf1d05023c020ebc1d7037532961ff8cde99431004696451587fa145264cc3f926a1325e1ae8c9693af15744eb46db859e1b6a1c9c5230725159e135856696831d245a0445f888a117a53bd3b506b229da370c6770dc1261634c8984903f00d440f4c818ad63292450c59d114126964d389a498fb13846fc4bf58066382a5aac27d16a90bde06682f6925f1f1c7bc46358f7218d20ded3d503791d4609f892e80cb1d440324be78a8613a42ce84310042167c25a4b9b8672167c13d859d287a09920eec21903b92dfe017956a96831e7c7bb445f8c56117a59ec20129a92cce77e8f1b0872377215dc17305752c7e100915f1f7d2c667a08ec51e861b6c7514b119cbe30ca586c4411e5505160a28300961325ec47c4449889251842c24affa036387421c8fe695fb00f48324af79bba3bf42228f2e939715544e5859895eb0d9c876839895cb2f9c1838bf495bb) (q (ReplayFast.packedGroup 6 0x3541f3508592c2485c6db4aad955a54b42cd9084936b26d494646cb857a1b2c1a351f7897a3cea8b4c75b0ece3a52897d44b0a091ab6356802680cb08e40324cfd990233f26a4cd491531427e1668d789b6f24dc3194297852e2602032d4cd00c915fe6db857e87b70f6c56b5039a9b23bba391c7b90e453e967d789709edb029c65c40d7a182333406b813080f70704897807a9cb744449d4829a80cb09fc0324e5597a2284c1d68bb29aa731a42938c629a77027c053820112f632e267ecbc1176233f48a34caba0361bb2600c3a5180207e453c4c81974a2ec41a88a7a98fb47fc413933680cb0a1c0324b09969e0d345b04aaf976e30341aa8aa08b33450c25885a50b310bb677b8ef31afa3ae477386b700960bb2556d1112a5a2584a0a8632945f00f4119810e943b4f3416c84388c0f07e430346cf9382255c36747d58ae21f524d5d1691dd51f7e79594ab1bb917b63ef92b68b1735bc6bf8d79103e364225dc63d08e307840ec81ba88d312ec77f443d882a11a42084389a4f61052087c29f12c218cc3d387a1126e0414a3140cd926e0a82032c10f042608cc1428305064603349049223241218cc88c88f925fa1974332864b00ca10545178f291cea313c3ad87670d2d0196898865d0916121c92d841107aa3c3c4e08461294201947f785731cea162a066c323021e084c11982850cba1994182811502a2053c066843d21fa488c6a080ef195603140638e5b12fe44c4240897b020e1044820955307da15cc2d286ed09962ae41c48471155a2f5ca288ac2887b1974332843d082a3ca4627854b020e04c45f1914919f21694381851d0bda068467b8e548bdb07046fc8fa5166631122a5d11d0f56410221ec48b090e496c20883d5125227042308469087a04944d5443d8262333490b806519da33ec2b9858b099e33fa066c665222221ec14f89610c6610543d081e1019a03448988b09207210f455c85ec821f08cc18b8285213e043c90386650cba47dc88c88f925fa3d9c7b283050a9610547948a1d0ee61a5c4078ab10a4e2aba50ec5050a063cc42ab909b18fa48f45588c2706b645d22a5cf650cba122c92d92690822270428194a11ce5043e1098127021e0a064bf9222821f199432e812d046612e4142810f0dc61dcc3b3926909e610542a58b33143a495c7d38d9708e9043e18b865d029e04b411984b9050a0c1414084150a962ccc087856b0a8e56049e780cf19ee0ac2087c4fd0aea426c8b7810e8a972aac6108bc106b64a42087c12d1666043c50e82b10a9601e49d64a1d99da354c64e4281824e04b4332865d23ee12e4245848724b6104450e8d971252270423089790d6632047b682bd0b16155c9358eef1e860a04a6b8d3aa4d7493421c926b0e2a16d436a88fd11b23e046488e7f08fe2aa2926cc911621162e2c592911832493479e4c19a27e2c442938ca318314a4673f8d7d25ca3b9284fc63303b2079c066909e98fb1c547278f051bca3b2463e8ef2a51f3ac48d850078bce0fb243dd11110f6401a93dd27b0821401e8e49006a5172a040468a16a51313b488e5283a0e2426c27f49ab93563c3a940cbdd08ed234e33888d28d0f1a1c3d94bdd819e2f7293dc63729421eca605cbb3153e0d54605446b88d64f3a937c12d0fa92a4e1a68a92a4db45bc96e817320dd152e09681071b2e0ac42a5829ca4d33e7c92dd137091515d63cc857498032a641d294750ce22d245ad835514c9123e3cb848e9327264c0aa46f99802301c37c8c86a4af527c9e7451987c21462920c1dd138148f66488bb0a45f151c92b451b9bde146a916d20b02a948766488bbca41706b40d081f08d0f07743434aad98722db460692411869289651489e506a22892517caad1846314c6228b77247a28ba1c4cab518ce30ac6348c170f6e0e2287ac4871e1f0f6423484611e1d3fe650a8bb7169e2f6c0fd921c9c1719944ab877e987f4a8c83b86cb23d9157e2b08559185d0e9e5638aa113ca0e9c55f44af8e9a12ba1edc7a107b5136e2af81568997136c265481397b2156c5e544db9026382c26d8c3e9c17204c7058ff8979f15842ac8bcea083050c28d8fff8f2e482a40cc527186d1b2694a8a210d91132e26588191ffe12f482046c986860d0436490f4a43b19c49a4454f82e2153a89bc415226e1042905c79f0f4e2b5a89bc3d7090d446e83b82c1027a0552804d295255d043e087854a9fd7023406f4fa78dc61d6c2f389c09bdf1e7c3d387ab15ad310631d9550987f13147f54c3d8bce16ba21ed5810ae610f2612c1a913412226444865497ff166c2d185a519b2460a5f8d25d0d7126a602783a38746074234fc6590d3d216e3aa85548fa706dc8b24349847618741a44709874a2c2a34ec69d173a0c341838bfe8d4b00bc024934e8d3b2e745f5830918790e8e1d184828cb711e488d460783fa277a2bbc57719222c2a2bbcc912011117602485db226d0d261a4823a87e33b347928eab1e760b1c28f4349869205641009301025a43847e1861f221e48748cb83f115ca032ca4943f1a4b63b6a1a4c65b0d3a30fc1a4837f02b245ac08286a5195a013c30988810e12095c350879f0c92084c098861f07e10fce3e087f687e34124241842908c2262c4bc43498cb6465c1f886a10c3e11740ac8c3f2602443c1a483f322263de456e43f395ca) (ReplayFast.packedGroup 6 0x2344fb44bf897e3c2231ec5b509aa352a0b6c16d27a609e226dd1190822466c88342798c7a136c0b68db10c9644640ac905d063a172ca9b93b104f204348b78ace84f309e48ac8975213645041ab4467882a1044243846707aa47a231ec16d2a6e4bf482e920902da34b46d88f651ece172ca9a863d0711043616082bf021a44c2567d1751cea41ca1abca7717460d5c571427994fe2bac50a8bdb176e3c8c0fa87bf06ba09e24dac08b15cd249e04789dc89b74c74493415790262f5c0ab84da90272f3c409415797ae26d40ab83a502ba0c2c7d98b94936b2e747f3495f862e477a493c16d27a6206248eccd920ee05047b1481983ae465226dcae115da2b9c5758aef09b62b7a1c4c389082a104489b90230e191db68ac907322ad1c1649b89730541112648e8eea881f0864660895e82db11240b69109091d05b6332844902da0a1c13f820117e2438401e812d0fea103a273c7971bdd07062b8926e82db112413f9265050e0814325816d04022f8c35c910f21c207020b6c44904fe4994143820504021ae409694d102da438481c8e3d0d3a139c367c5210e0907060968fc303822f5c2ab815d0eda2e7450f815703fa0c2c367476d9ff232440ab416d824a04ac1008cd925460ae41bf816d03823eb43b680cf22f511262248bcd2b21146e2048476883b159420e44e78a5a0c3440c4449891e249c10a84e720ba443c10989b504fe44c428d8449227e3bba28dc51b20b9249e273827f091e443c82e82151946084c4da91311382192c4938449162230646368b831a462af2224d05d024e084c13f8287042a05040ad81f3221e4124325865d2262460c5168bff2a76336457e8235219a02047d184170756469470587b508922a3e2b2855b159d26d62478131020a19748c1492784fe085482e848f0a3521ee83f83468a370dfc6d7910f046a34348b58a2d0f2e1e9c93c89e0829703b40a5851a89cf139c25c848f02b241248878127025e0854143827f10f6249c5ef89b51c7927068b989c0936b139c2478159221e09fc5ef84b9024e04bc10a8287209221ec4939039091e139c8878159025e049c13f8bdf143e3d4c24382871e1e0d045a8841109e24e644da8b45060e2a6c5fc890d151d2d4613f84e70c1a2d425efd13125452d4650f848f02b204548878b5113831ca44e04b51936a2d141838a8f0f824b744e090cd15361fdc6024b4596222a245b9871f188526d6184830d0a4e2fb2493c15d1b5e08d4493840b1e523b5c38c8f30924f05746d7910f20920fbc4938edb1dae35ec6e98e7d1da2149c4da49278c9605741f789270e32149c6f48f091b223cc474989b5890e3c3c97289cf251618ec4da487b84fe0a1c10a887b054246942ba4add98022f7a43dc87b0c6608d420a492782ba287c56e81fd0d9e0c2c5448b5116911b3e5a291d5173d103e43d9111021e45f411a840e89cf123c0ac8d1d221e4c0432e866504fe084c96e81312546041c82084e7082244dc11d8837266d139e1098131020e1994247864b0be61834367855709ce38f481c8a1f0d3a47142968521190d139e0ae8bd709ce23044839479173e249c5de4fa3882243d420a4f9d811a2992773d1a502b1395601e8ccc9c7b3b3c77182cf1d6d328e13f91ca9803300472982d31ded300616a82d71c7d2f7e7678ee305b238f25e6d4cd091d145e7ce8516975702ac038806f056117262e490a10fa92d4638f8bbc95072ee45a88bdf1756348c54049ab9caa30041d28fc50aca29e2252c4a5282114062938bcc894b156c2b28a82891f0194176865d0f86172411c910c88c73b9c24543d79fda32443dc87bd18850bb614289ab00ca129431d841704660c5c1eb85c90756192c18283cd050e122c1f7840b1946482488c92fd04fe12e43ea86332262121c22984631f461404176917519862a6460c87bd1fda155ca5d855b091e17c42d790cd159e149c5654fed8892324430342ed82ba0bb45d585271801129614284a49d2b33dc74a44a5894a26ae1eb823913563cb479493111e61129614284a49327550c20292091fd91296245828700ca08cc1eb85c90c960c142028ca324124464020827f0faa273c8988993090e051c0f984770cd226242ba84a50aae428c6ff8cc3249a48748498e3f1afa0044776521da38e2a62851d1c72439140684d85011edd40266b78e4f07f6390a734c47108ed384e73480268a031db42804ca38fea01925d5cbab19462ee20abcba317762e5c0ab8bb89aab101494084868b33428c6f244b1896205c42cc43d784720f5a494c51f07d90a5e11282968acf08944c0451f8e0644721ebc28500ca355401f85c9078a0f04a07865d0aea049c18b814f04660a1c13f83d726de384c15e90091cd2009c2188929090e36147758f2b1e3637747938ea10056159a1ebc5c904d2496c367840507ae495c7988eeb1d823c6c7938ea1059e147a773c4051fd918063008f269c073b9c73f8eed1d72380c6be46cf891e1b3a92dc57524b549a677987151ded496e24785f10d9d48f61be82bc82f305e442d521784a236da28dc7970a3520be7828e4f1e9a34dc76444bf897e20ba7d3c7671f4d23c678c88f11b210196032912f242e01941f785e3064616fa90bd4e300c944bea498ef99df20ffca934ef99afe0fe477c4aad89fa44bc25b43e7a2222ab21f2c3e501a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c2d8859b27f254d418285770972081c06c8545029e270406188cf016127064e689c08a8b214c2bb820702aa446497e8cb90a0a140c09e90bd00e615148978347181245d467e48cf86fa233c58e8a9119d10cee6248eee8187030c852833b1dca35f46a88e7e86770d641af8a9c852b214c141833b052a28d41b8837d040e0cec42993712092443c4bb890f112a167c9094a8f860e0c346034a839f7a2e7a51ac33b02b1270619f90ad29212686017935a92e3028c04e8cb88677214c141897110a601cc0388021002a15dc18e890f06e241bc84d833b0a0525c6429935f12e1261e946939909e64592139c55d04e525c64298207007232e24b0c91125121b72429c853240d24463cb879f174213e43be476f9e0e3a448ed8d8e8ec7013c3b180ee86af2a441ab457792c200ec84e8961040e15dc488462d8e3a423a2bbc2070aee04bc093862d12fe03ca316c577024e04bc0a7862d080a0a046ac82331f4918b62bb812f0ede18b427b951d0db925862bb8853824e04bc140476f8aee04bc0938ce305010cee1be833b12fe0ac23b1d42501d51b2e365911a8aef081c0aa813f027a48242e880410aed115622a93a68e5b1e943be462d8e5a13ec2e6881b240d0e5625286050c5a0e542beca8f0af91cb627d9209040e055409e813f077617342bb462d8c5a15942ad8aca8c0b31942b28a828aef085c4b880ea893b3cbc7758ea104da464a088c1950f8a044424e877d0ef613b40a8857726de187c18b92eb0d521044a0f911d181d15de08887c5246a065424e877b09da1df40db812f02a2053c2ab89490d120c141f7861f1a32408497586a9082210ac6f6911d130e45f43f782150c0a15dc6eb8de90c7a3792302cf011d16378472c8f3e8b2b16540d190c2893b1814a654111832a4eac24e85050ae206543e289490aae140c18e872d27ae044484d870b1a191cb60ca8479060a187c05787c52042532c975877d08560d2c3f7857708ce103a24ec195093a187c31bc7c528aa1aa224ec1950e5a187c31b85030f8a2524282855704d211e434484b9060a532c97590210d524574215834b0fde1d8c10a8963093a451c58847639ac63c747a08d251e011cb60ca90b106d6499c42946378c3618da280c50102b918de9758726893f3bf44b08f2887b7008424f80ec8713332c813431f815e06bc4d0427984464a6a0cac195203108de6488bb6832b065434182790b8e08dc4e087730eb61d9c3ba85c70d06188418f872d0dbe104431b837d29d508de18b82790dce1b8c3ad87670b8e06543418d2d25fe2a8caa4823724124bf49138388846f0e0437387730eb61d9c3ba81950d064a0c576823707b509e6191819504f208e481542798d064f4c0ca83170d064bf413c876f0ec60f6c30c8a3495471a0c9e94a359a5a36c497f870d1f9d119e6e38de905a237421edc68308cd0656191861f0d061f1432c865f1a321054208869b154628d49e9819525fa0f6a0cac65f042e00549d68017002620a49e987c507da16942f5873f05862a9437692fd22322cf47e791d3032a2b82552cf670c622f142f34a3588221f146548a349547187c20a869b08221f1468c865f0cb21a0c3b093d3042e004c97e8ad7200d28d6208905526722b5a442d23d110928767498e3705a239ea1a9ce4d1d8e0b447a44195a2ea287460e819506a60d7c54a419596522cac580819514a5285e0578037184918de31b8c3c938336c437649ab9552149c551481f903e3d22233cdb108cd264e6c892e51d25258626b8e46906f285c0ae4683850a0f5a00cc1e7003110362938a3487af198c1eb838117e2171c4b0865d0eb61d9c34186ed1fde1a143fa8487038a1b0488e85a504fe20dc20649618b8e2f34371827f12c11a0e4e1899f0d050f5e32e8bf10b8e0f5c6a58bf107ae1a044c994cd0ece1d6c33187730b8e192c13f828704261fd437686c1222e26ac2f9930102b2443c8248aa523c633342a88ab90cd207cc6a48ef09357169464349938cba3e7c5e6860d04751a063b3875b0cba171c8c18a2d0d8649021ebc66317e201943ed8823062e2fc433180650fb60eac18294cd0eb61dcc368864b04fe0a1c11987f5047249b40e184b90dc613bc4e082bf22324bf42a88fa70d02104c4c98417101e26ac6518e0318320f5c541855b15360e545654ca399463bba6a5c9c3133e18247324d1d83ba08c2340c65d0cc62fc47cf8fa70d024092651ce4b059a3b12643d10304750aee01082bb04cd301638e87b098031fd480c4bf197e2198c0b64a178a4e285a207d147176504a6094840e97ff04942074bf197e2198cab0848e97e319743328e6097db381c2064bdf836a39c2552c20120da056a541c55b154926ae0ae8a830a4e26aa15ac2b51c252f3e310873a979b1b8c3ad87672481108621d842089cf139c96446db800e47ea256c26d0db505d60ba84ac8a331a0428c4b9d86f640a25a8c3631eb91ba610686e885f71e5c17d49cb8eaa272a0bec797217503a6074817c8957167c2554421898a10825a2c0371efd26c64d881d08abf157c848469f86fa1a7a57ece1704752bbe30685ae896312c42cf914280b3102402c481f9e06393440f8ec695db0a8c6d081e122812a461af8a7706a62a42570c80f295229fa56fd1211625136e97e84da860337cc1804acf949e29741d689d892eb) (ReplayFast.packedGroup 6 0x149c2968a5914ae4474946849b078e296c65f89058ab6294a467c263121d22565f6841490a70af415f802120c11f86315824a8af700cc2bd927c8f2351c43c1476f8f06473c96244438886414a3b1c79916711d5e30a89bc8887110c9298ff681bf420c06f44438886110471640ab808602aa392c61f23721c3611c8235069109964aa826504c624dc7b1447388e60a6c23c83e4896f39cc56b84b68d9f09fc94240658cc601921f0c3e109cd19fe7848d9108023d32254c7b9095119164f88f068b8700fc23d45138c8a098a26dcde9088a3c22254c7bd168512563c88d4e88f7170c1e0440f89d20f121f1ce250eb10f0e1d28b14877f136c7204281a28e2c2a018c02b006235ba0f4c5b90b663d32079c5db044103c63158e9e81cf39d48d940738a2617ac362870c808703c4079807303d20a0407387a50f3a010c09293130efd0a0603980f301ce06cc87e421d833e0872103d2511765056e34e8bd70a5a1b3a078c07303d202949fc40e780e6010c10380e701e204ac09280ef154e0efa078c0e702b603c2073c0730086081c0798281154e039a140d4a302b701cc021820702b60a040a7812b024a03bc1dfc97f16890a060ad83be81cf039c5a241e981e601cc092812b050103c6039820701e1056e079814f00e60494095815b22c20a020adc073014a0a02079c073040e05549048aa7244501ce039820702b608e407981e900864e4c03983bf840e33420f4c07301dd068e9248f591d6903ce039820701e6056e9d9815a81e701cc0218207279248fc18e80ef01e619fc904942b18020efca48828301423baa039c07325fa068c021939321f9068e0d1807303d2081c11c815a8347081c03981e902b64bf49b78cfb03da1eac021832324464164860931d0fea041c141833f223a068c62787a50f3a11ec1f6820b0ef9068e19f81e306f610440508ce880e701cc103904902b2010c6e694a281434504050410b8bce0faa075c9392235031e6488c22814332043f0835b152501ce02187f5040e010c05080e71b9a4f2406c80c71b9a44648cd831d2a6a4fe441482330072167c65c911b021601cc8ac890f068241cc46740c7840e25c2062c2452629028605080430fe9028605095350142010c103876321f6350407583ef08220314063920927e6484c9e9803d0b3616744bf83ed085e12a42b98ab912360f0a050c3230086081c02792230ec643ec6a080c724120fbc3fa806501420a240038239042a084c208897f020e554c2b98ab912360f0c10589290dd902860d18239009e0194103876307de488c90480c51a8243ec8e483230086084c14081070c5e3dc455c80a1078703643ab8f02834708e49e492232412010c1b392a3040e013c1918771239235042b9874d217214cc3bb855700ca0d2c3b183ef018e43ec134831d060a0364208821519aa179c07b810707da152c28386250786068c828840f00660f8c472876e881f414406c8e271ad6268403143e38066111481d83b510d621d444f87ed092a018c6df41a387c6068a1e1cf431ef21c9420786d307851d5e8288d671b1512a625495528b630d6c575457795ce2be452991291615153643c957087bf2fdc634830b18550f0e55a8c69201a30aa19bc057004d0a562e683c28143173c050420b8b363852074c74d2309030e4ab8fd28163314457f40a18ed632aa04dc3e51cb5010e021812d040e214c050809b1971028e676833f194d027619b8b1680874f244298207016202743ab823910a602c404e8295040e028c0748cb912f215dc20883df07ba45fc021804f0eae01941f784b901b20c8c18e827d0b62030c27c84f320e249b47cf86250416316c7a585bb1e09082e0d190f31b12363c6c584411831068e75d8f051afe3a0477f821100c6176c1d086bb2351030e06c84b90aee0a5407483ef009e02c41038853013a1d5c03280a3197225e4021917f04fa10441ef8215024e24144bf90fb12aa09a404180c325464d1c44a86cb064a4a5435981a304150f8e1f190030b7240021f1c5b31469082e4e6892b041643cc6c48d8d1b1e360c21b863c81d3214c058809d052a081c0518cb912f2049c482804f0aee1d5c0328955042a09f411983e309f213cc93684810a9a03a21f1c8530162027414a8207014632e44bc89550eae08cc7d7827d047208544bb8323024e2414021897f009e15dc0328269010612e406c8961090211841f180c325464d1c44a83250d66270251ac5b5200927064e089cd98b6414478249c1925643cc6c48d8f1b0610dc758492b9df63c14740892b1d35030e601879d018525de1038853016202743ab85770472538a495c5db1255233e6be8e7f009216c23f0d441153916c67728d7d2b1a3bca2a6c79d175d03a600e8faf07c603a4230854c8a8b10dc3f044db9c9e10046b7420b9b2256347a640c38dba45bc2b580e8816315dc10380b121c2056406190fb22da2bf2061c2950162082c0ac812f10a6081c980904926e225dc0618545040e02c49b890e109b5030e10380b102b2214c9b890e1052a082c3ab80750aee030c8b6931d27f21cec7c88ae528b6312a2a2cd3d1811136e2bb80c3a25e4c1ca7140b190a60a542bb820706460c7401c9535263a4fe410b82330b36167c88d80b121f6104426d92cb12c20fb2058c85327f24c7410380b112c2466a058c8530072)) (q (ReplayFast.packedGroup 6 0x80e08481c082d70dbc04b8109051215bc9d482131916031431085c10ae21bb43618c590ed215bc2ab810906de18344ab8097045e09a40bf8239051205ac10192551f5643f480d416b8c42170437686bd23821b041f785f30fde4c043d9816b10a207ba0b5c66907de099c033851704fe05ac7b4427f9bc23d0478085bb0af507be7108d851e5e3bf478d90ef1a6105ae9f08c6c8213027c053820104722662062c5c1012e0dbc06287c30c161ccc4ab87810f32031404b836f02121ccc14493010c810316117816b038203120b5c22f02d615c4062416b845e027c05385c10c460dbc10081ef229605ac0df41ef825a031204bc22f06de199432e80970ece1d6c02183d709163a54084c6df136d025e0218096818707bc9024097842608bc1b783d7091611ec03280971dae3bac16a8f30812f04241b786650c16030c32e899f045e0f5c245847b050e1c3c4db86b319ee3d5c3e1917704d205fc11a827f012e18cc0878470812f26142298efd1d0e3cc46ee8ea10b7a1b5c019806911f6240485f87f3012e2ccc2358db9282e3c32084c28706de0f5c23d8065045e122c32e86650b7e177c12285e10bca178c13f9265120a3d4c1618109242a0afa482cdb919ee2f047ab87de83371e5c0cd4851890e102472d45c99b722f020f7c1ef0b91184e8a58cba877b029c1e2422f8c3e198c3e2836f045e184c2b883bd0e1905ae0f0816b13a11e660da925c80f7080403d47958416173c7ed47359856305c1a68bca8d431dec350874b0e9226da0b4caeb142a2d3c5ec8bdb02d22ea2393ccf922921d243bd46a79dc2374c7cd8ed08203040485646a18f2a1dea34cd31b11d655c225bc48b0efa1a848f0865922ba120c8c484b70f5633ec1ab8b1d07c23eda1abc37d06ae33a225bc48b0efa120c33c865922ba1df49e9877f0ad6140c25b8675802e085a02ac1e700a919ce4ba8b26899712e489e84ca8b2b1f142e0875b0cb21a647f792188a17426c97192ae883f3e2c7c78f93083e3e1a088c04f02211206914848086ff0c8c6d4401f803e2964285837f0646297a285c675003e2964285837f14be14fe3738bce8a172944292850a86ff149c285401f8e4e294400f873514ba187ca9b8410803f050c33a837f02aa4bf40ac873514ba1c9c5288209149e0c140a1915b0086007c52980af0f8a039429f86a71922101c864453f860a10140888f9f192224542ab91ae86ff1c9c528873514ba14fc52f814322b6010c00f8a4906fe438c980861f149e294c057830d0f8a03943538c91080a155c522437f8cea29243938a5107aa295429f8a5f0f72050c3018a4f0b2a0e043d5837f06fa291c95c8a4b149a29dc339885114b516560a886750e4e294439a8a5d0286456c39480430152294c4b28151025e0f741ea80430f32101408884f309f2447448d879f1f7616523ccc0430f32101c2788d5b22391e6608884f91ff91cd629f8a5f0e4e294433a804313b21cd43d5870b14961e64870919b060a241452a8929078e323444e886712760c7452749298cea1c9c528853f14be1cd43d5870b14961e648cd890500861a249cc84f1289124163948143003e0f546cb8cc708ee4e6486195451882261a3ccc7b70286010c4ec8209149e0c2c648893b10ca218c3fd879914aa0f54663890514b51e66479804313b24b5ca82844714a51cd633a928d078e010c4ec872714a2050c8938a55191a224c45e92b914b63134529453f8a7e1c9e33a872714be0c8ca8447278a5e142a33aca570a1614b4290852b14be296429fca512a7e1bfc00f87c3134a19843d98a492136292c1bd837d149e293453b8371054e344a285c50b14ba48d452783a5060a36a44958a5e8a530e043e287b30e7e255c11395188a17142c52f80430d12180c527892b159d142e02189d903fa44ec45e88b10d12142c5258c57149e2b3c1838a488a171c048bc831b003e425c970874f0e9a295c5268a5b1442156429f953f14b1048e35b80fb0245007e00f8a5f0e4e2944297852914ba19ec523867914aa013c4ec801f14be1c9c52886690f4e1ee496a850b118222f448390e71126244c8db923504320fec5278d0d182514a600f8a5f0e4e294433487a7290623dc44d804313b2258429487351919007e00f85571252297433b86750f421e644e194ef0cbe1a648864929808627640fe872714a21e6433487a706464b8452b852b29121cf62f9873c803f010c4ec8669003e29749f085f3248d007e00f87c118ae293a00fc04313b219e452a80bd0cf6291c0fe872714a219a43d3801f197e1cd68788a588e4f1e9c39a8a5d0cea19dc4948a5f13861c9a39ac6890e6a24a64bb8a55008624a44ec497fa69221943fd889b206a038239ad53514ba297c3d087990cd21e9c02189d90e7a1cd4182832112fe293c52b81fb159e324429093490aae156452c864b0f02296c49c86e5251a45cc1b88973208647d24bfc7a729e925de229897712c2010c4ec4977a542297a4b0ca550d0a291c05d867914ba19a43d381fd128e25845288cef249e420452c88c312e3149c6ca496194aa1a1452380bb0cf2297433487a703fa251c528924f14b2149c6ca9589118222f446185f51156439c840891301c60864024802b00c234343f28a4b217e0f44912492983fa02f44948603149e0e94495c30d149124a63dc86690f4e) (q (ReplayFast.packedGroup 6 0x1dfc9ea850486830d043e28d19009e065428d841508220d2457e869b0bde4ce407243418cc654da0bcc01500ea05e219dc703208d0cbe00f856521b50bfe1b8837b1f9d079e7cf85c8835345f417f419da66e174a056c441086900de5aa80d3015e034c9f981b3036a06a40ce92130b3e45b4a9b81ed006e285c9c580ad03ce01d4096814f123a3eb40a1913d0e761f54265854f23fa41cc34e841e82533ae477b82cb1d9d034e14191fd00a1027e19784691e01014619d872d0252027c11c821504fa0a1c14181ed029e054418b8b45068234ec61f85e1077a034c0288411090a3cbc77e8f291e5611242678441182d0d060948e70867704a45ef42b99cfe35f402482b88253027c0f68798813f027c01b81290f5d0cbe26184cf1e6504a609484fb09f209f4143828304d20cbc77a8e991de235f419d8ee50c561104419432f850e0a0c488812904fa443c96e84f909e618bc88e86e709f6027c197921a83bf0ffc0ef432f8da201d40bd839509c50ae66be8ef51dca0cec0efc5bb0a75027e01b81a9013e2662094c2870506206401b828304fa0fc409483411dee3b3c75c82cb1d3208543968083022a077c09881071dda0ae426484c521fe469477842b9975228545db8bdb14fe0cbc3df949b03f650b20efc2831dee0a1c77a85b909723bdc35b8ecf05963bbc38c815d0db21cec4818235109a4e0c73f412987e2085413e8283006e11fc15c812907e2077c15cc10505063bdc10a8037254643b416185a50b520ae404f80710aaa28b46be8eef046a49a4779873b0afa3bc48d28ca11dc911fe082803709590fc613e8283006e0fc4082847f095b079404f8c3f0e8e1bea23fc3f1042a09f41438283006e2444a6786dd11664cc48d286a325c244741c092a302f622041ba82351b5e057454d847f135504a60ce809f187e04a493c8cde83bf085413e828303da00dc32081d503be37b21a0d10f06810fc6141828704fa08542568269100a12e43998911299e1b7445986a325c22c6498283f0903306d436e4805850e0a0c5ef86dc895b3b8c36e91a50d4612b23eac68f06811f2e16a85788f5f4dd409845558eaa155445d8550895b3a5c7708eb71da23b6426484ac8f33054401b814f025a37b23a3c037013e47b45ff899c8e6738f416382d51d991cb6399872d050e146c975922104fa532c0f6823b17fe4cc482491bf0e8d1d6e3fa83488e670a1c11c81d103da00dc0a781511cee486c0ce812d12f604940f885370fea2f7420884828e5b1cb439987438a3608ea399d10f050609f4143823529960d1ca14915c8e5b00dc0a781ed02a209f41418317187e37b237dc2b9058519061a386410ea641da363cba10ec62562362c1ed006e2eaa157c043015d07b615781ec8d47041c87441ed8d46343c36281ed0d8e33b2362c083268e4df437d8ce519d2333c25686c51a151bee3518d0e8d8f135467d42af81064d1c14182ae83db010c0f686a30f4a1e740da933283db1b1c3d781ed2a96118c67b46c78f5e1e7428d931d0d511b1614393d28d471a8c35ec23926011a8e35e80430d451af61f78295067d1a8e9f98287198234146478d0b009216cc3ed8ced0a7610dc2208cf1117633fa157d32103c60dec0d9890e852b13ec14a41678e860abc0b3468f86fa07540f0816f1ca919061a08af3056e18e62d78613845628b22e3c03d285213e42e781e50c264b022cac5c70b2a45a2311c62309ba135c79e46239c96133c72646178402457c7b688188bbf080488c81be86cb3aec72082d11e1103ae10085df02aa03ac2ef83652a69184e07585df0e660562075c2010bbe3dec0758c588bcb49445144365827e080469d83648bbf0c8c7e185de8bc305bc61f83408bbf04941be8c5920e20b048a885a50b3e1b1c4ac4529a0e21bea239d06308590f963158eaf26ed0e060bb913085f31e5c17c8884862b1f2c18a868e82f7302c0bd8a95069a29f20bdc35106b62e9a04dc3810cb2197c34d85291ffe0f9435191112536026c2398f77044e05ec54389650ef21b1431745c98efe18e47cc45bf982a2c6c5bb823f1d41146e30f95430e190c0e6f990670605145e203954288f70ffc9b6446b80861a0a1ebc04311750e4e2a193a886c316cc2fd88e31c190a7656b810a84ff20ac42c8360845f41e40108f6a84071b0427986ec81db470437681c50d8203b20f7c487122a10ba0d7c06b1a4223ac93e40c38822118420a40a5a98646da04bc36f012e030c34180a5035e503c6a09562835f025c0618683014a0dbc2389152812f0dbc04b85cd035e07bc9928613077907be0d787d50fe906be3ed809682d71b749058f550e59025e1b794cf0fe901ee86290dc804b0dbc04b807b0dba00940d781b5013e3db2012c36f012e01ec01280c58f86182c30b8c02804b0dbc01281d704722012012c36f012e01ec36e8289193e08bc0128077018a034c4bd40c583ce1b740cd80c50213010c24340c5a65e388413485c5046a08e418180c507de07ba062d32f048a188c83b85e31ea61722012c36f012e01ec36e81ad004a4cbc1448c9f0336432ca67822f018a010c24582451c42171431185e3231636e41c940c586de025c03d86dd265e0a2464f90c5045e0fbc0629153090e09a40f740c58a360a7203dc10906de05ac83580970ec60a240628621046a0a8c10191c100f5) (ReplayFast.packedGroup 6 0x8cc11c8d8d000635ac7c28d0d0219000e6b98d791b1235bc6c380fd098e00c40018d0d20dd000e22383db1356417408f87ff100642bc84a87f110c2219400188450ff6087ca3742458dda29fc361909e840750843ed87c30b9e080c3b38769048a538c1d742459b12028c2e787c30f8a1da43b38797075e0fbc77c8245118d0ebe6bf8d8b1b0e130c6c7844121b20ebc435886f113e21e43d2843180b655c432b8d831aea189403f84308f4b361c29992e3271250a46bc479d8252057223ac48b08e91e260218b548ea7009c12a82168e7f01949e94641a66e209c8be4177a7e600f42e790710b8e05dc00d81490452337c32e8ba082ef1b0c66c93f3007a173c0bb8640877b264411483bc8e671c5472942bb8b5e099c3a982ba8e1b010c4f946bd80861f6225bc0a3096d19ee12790848ce7198c03d43bd84ae095466f437b9e4619cc00f4347807a41dc95181050262167c10092ab24250bde1bc88d282e7093c17b834702e6084c01382251b6d04a63998128867f3d8419b41ed817633ba0f1c67b1aad076e035862924e106f62e8905a8377142439f40a381461fd40ed87a50f3a06ec0de877b014613dc97e41bb83b6028c0dd8ce72a6e08e43d2879d06f61c341de877c83b7028c0ed84fb25f9076e3fa80a283770c1498040a38d7a33045e98789100e010c0f68ced03b6078c0518c9d1106023c04693d3037a06ec00f41ed991e010c40386bd198233b401785f3067e1e242db8fd50d12028c4418195091633da051c6bd0be6020c0f680af27f24d1c0bf80a28f131e240328ced1106201e66086bd19da16dc2f9833f0d4a323a402c6d30fab1bd439147af86aa288a35ec6bd1a091eae2db905e8f33010c50f478983da4bf23a3c62b0aed1cfe9a2930a8e5b1c5c9d0470d80be01ea29cc7f52b3a08cc11c84ef09f612e47a095371ca2363c7a58e911e8e14e479c80490696338c07e86d90316424a37dc4ef0f111b660168e008a7314e47a5467580921a8c38a86748d5f100c7a045399b1e394477a8e911e8e3d0479c802d0092063435180fd0a711a8e201883e8ceb44d47c0463f87fe3d022a2c5bb0a8918c621f8e9c8c331c547624607805a048a2f8c2331b9517be2008d3286770cec2d745438e2a3a3a117c54310ae08ba2c8d089295114d6024802f08023f54329907a852719c414942db860e0a9c16d45319b6635ec7688ed31dbe321402585d9203d087e48588b70172087a274c5070a610fde2ec83f70bf910be021848a883700ec79683cd1e2904065f384e9078a005400b8cda80f301e45ee842e814306d40808f7c80773c8421f8437087600ec7fd8e2f19c600ec790843b086e3fec8199543080a404c8228dc30fea12e464a80a11cf200b420d903f09de413c2dc82d9099a3e0c1c48534899b03ec35b93ae8837012c3fa84b92a860fbc07e8606814310ec21f85e11c5d00ee01d80a0824315c42b78a2081433c8421b8f04807700ec05093250ba2529481b91a5205e39bc8188dbb0242338c7e0412181fa0b6482b8d2680773c8421f84370bde4c9401d87f5097213dc274954307de10146b88dbd1b8237146da80fd0a12506447d8d2719c636b201dcf21086e10fc2f7803b024213dc0f681b5020204c2090cf211c9e174409043d180864cc2090c437087e17bc40d84050076103c01693250242404480790150836201c4808d2707a1106e16c83d199c63ee2090d3250076103c40d83ef078a12e479b804b005a0e7c07e85f10242412c30c90bf113e133420d84190f9e16441e8461991f6349c6718fc6824303f40168509197a04822f8c0fd0096338c2f886078a1220fca0c87e48be3412c16c8fc68bdf421caa187f5294a46941f78405097235b47118dc91c56383c01680fd0a12506499d4101820604049ba45e1808600da2e9c0972a6d02860508e1e82fb1e9c0be44ab8b5212aa22bc5bb08ad11ee017847a87b7005c1ed45558c421552289c513234d0be63d382f880ab1e9c02a40cf819e53ca064c21919821f1406445c983fe010c30342fb8f4e0bea2e0c63f1a7d15de2dd888886fb0df4846417d8f5605f2054c1ed01510cee2d2833a8aab0c8c48c454f8b82479228cc2d71c35133e4e194ee89971b9ca7744c58f8a26a225bcf7304c512b6191873a891f532c3e2877b0dc626ca23fd135107d11a60839398886b00fc278919c883f1864577422ba0d216bc11582c087e3412423b43e1aaae05621dec043091d021e04387ce872b038c8a28cea868310042db834086af100c43f913526d90d0683d800b16fd0bfe1868af083cf010c0ca41dd8e1a0742050c43f2039017e1a0954300be15c41a0931d0cc6146c02780a129221f646ee40a180be1de432f85710ec21dcc1a087c5009e12da02fc66300be4f4c8a6405f8f8a198c28d931d06820e541de86af009e120c32f865903ce169428c805f155a4fcc17f405f872a146c3e28663263a0d041de804f03ba0c5c90783230e9a248c285877f00be37c49f9912f22321f640508dd485ff19d4318405f8f8a1abc02784830cbe196433187ab06fa33b417f837108c20f841ab8bc5163a15dc197805e85ff197c32c87c50cc61cfc17f85f103cd0ef6344869b29221f7c77e8ddd1e5a396474343958466077632f866303ba484c7b341dd8cb21f1428d83951f3e077411d43958f8a)))) (q (q (ReplayFast.packedGroup 6 0x1e427540c7a0320bb4119823900f20c1488495431e5a3cc47238efd1d0e3614a488f2f0cea13848d884411e5615c406342ed84720c8c03c8043221205fc17685cb049a54dc00b81951b624ec42459265058652446a341ad9c823c2475d83650c0d068e3a7925e80f31a3c03c836f0dba06840d68785007a009403d8289012e02741828043221231ac092814f115a220c28e8bdd1b6610442439017251d02763e9819a80f31a3c02180790dba35640d1851b0139087624390168347356434780790dba010c03d809d834206b418b81250256053c456893717ba068c24386cb1b3e127203cd16d0d1e06dc63c878521ba00f4a9b92130b3a06ac1b480432212049410e893717ba01e42438e191666538c20a809c88273554209468f8e7e025c6ac416b8256049449b836f218a05ac09f898088e311c40eb88b88cd704848ac461d8bb23a0a2f3d10f0aa116ae104919a8b4f0f549cc4319a85241c42e793f3007a1a3c9608319077a4b722adc75f0ed6179a2a3c3fd0b6e0ed2259c461090111960838cd4863f16f43d4913310da163c85b429d806616ec9cb40558966196432f804f0cf21d9c23c81c50ece1dfc8bb8055053a484c0eb429d8ece015414e84650a8e22b447c429d849a004c01e829d1cd10156867803900aa0c7a259c65f0ec24c7490981c284cb029c58f41c78076071a03bc12b024a3164932891d00ee0992242c93b27b63232228c14f11d60a22226c20122be32e2211c1fb293107c649b825103e1068e0d184b70b52446a0f8c95503e10d3e4ef87af141d065e4cd8766812b05c4191809515b6108c5ac819716ee11345b69535069d11360218a05089a2e2c0b8809515b655841b6834b14da24548f5444d812a2b6c2118b59032e2ddc0b8861d246a2db41a7c171045a2e1c2928b4f060e453a04ac171069e02545c5434f82e2315c0218a0516da108c5ac834f075a0c1c5a7434f832e2ddc5b68525170e2d3c216834f14d910b610090e0884705c462b8b6d02e2065c5bb842314da03ac5848f7528e614945c34423969e0d3e1ad890a832f05c41918197171605c462b8b6d0f7e0d3c41182130b4e108c5a78219266e2d641838921170e010c502817118ae2db40fd838d1da63b6c4308509108a3b6417984b322f22d62211d4d103ca45e21a7c55502e1065e0b8861b1272065c4d842058cbe1964216419782e2186c0218a0508f22dec5c280bd246a2db43e0819715b61a0c2c1419782e2010c5029261192e0d3c53680eb16c105c60b8842316d905c60218a0503f624140cb8205171a42bc43287fb16f632441d285650ab6149c3e28a6d17122e1c0b893bb22e621344b280b528be16ac56d4423a46a065e5c6860316da240c5bd8b8b0c062db40218a051276218c479886511221fec2428adb03f608141f7947d011e194c2b381970cd6038434880b9016e002403087e50fda1f8c43a891708a211342ad8422890b010c3018b6d171608145c68a050d0624644918b85090a0eb464885270aae2e1c927836f1741248e0218a051716180c5b68b8d1206159c5bd491b8da2459248ccb8b0c0624145b68a6d0086281449d8865118a468c48ac56516f5242e4868b7a920b180c5b6848592062e32102cb77171a081491a8b6d0a5e2412102cb8d16ee14bc102433580861212102cb8b12162e345bb831d25d20d2c2fc8043140a1ee496a88bd109e07f4a4494ed092a1e3c1b18205169e2d8453682cb0669242e5b6890592060e920cbc043140a065c56d4903861a2d3a480c3c708250cd60b18334845f346c64f87ee8147028c11740a181460282239c0a308e51b1e05186c68b2b028c2ca48eb81463dca3cac0a30f290a76051829c83df028c0f7410b8146042a0d1c0a30345234e0518caa843b028c10e48c78146395245cc0a324590c7e051831e8d0f028c34348ad8146482a06bc0a301ad2226051922e910b028c4f048838146311a34bc0a30d2d21fe05191e890b3028c8aa454f8146153a215c0a30855039605180e490a3028c56b442d814610b217dc0a305f51cc60518730909b028c7f9482b81463fc229bc0a30a6d179e05185e69037028c456481981463dba2a4c0a30a91201e0518cac9007028c73547ff814633323f8c0a321851ece0518cc88f4b028c48a472f81461cba158c0a3056100a605180288ecf028c3d941f1814607c2139c16504e519ee95c849b295d10ce025853a82eb00848e086ed02ea10ca337c2a71bd5187e0518f7304cd15a600a8c888637540411a831b0e0239922b3c1fb0cde02f44bf893a8a673bd46ea84451dc9137616682cf1ca512564a385f90929130e00a8021043d0ebe00a83ae886308cc10a82130cf50f6e0218a26876f331c72d43af8042485a122c215046a4694208421f8ace26fa101c51b233d043633192eb02190696027861f0d064baa086c0a30cc61f140d286a8812b187404a40038ece1da43b58d8f1afa080c6b78003021a087c13682711aea3e146b5421f9b1635bc6be818d003e4fe40e1410d9b1e362c6bf844109ba063486c8035076e21c445c85690a6621bc43c82690861000ea9b8269012e17343b48d8b0ed635f41018d6f031a1f0c3cb86fb1b12000c0ae8527223a2a02001c7c30ed635f41018d6f0ed2362c0c685cd0df6361c26382450dc61d9c6c787c70f2e0b4c1668d7b1af2) (ReplayFast.packedGroup 6 0x2ad404081592412069a088c7c502220ee47e541a784661aaa040c12f024e25e449b81a703aa0544040825b04a205ec1b88ece834f050c47591be8347146ca7141a1a36e29a20cfc30d14f9065e55d81718646067c46488670086278c49083c702e22acc37f87bf0706526c0bd87c30e9e065c680419f8286010c4f18921078e05c4559955f15561bfc49e852b25c22ad20b8c0bd191a437c44e85f310ce24ec182822c82df050caaf8aab2a7e1bfc3e48767127a14ac55a8d9d13462d020b6cf07218e3bea0b5c4fb063105a66a9852d0a4231ba0abc5d90375051601e8019026104b6a398b1282571fbc2e08af681bf037c6ca412591521b048c541218c4639042698f0081d725943bd40e7803202ba069c15d0a4e2a02053c5b1161d0286050831b0d86029a068c73102b1028636180a1014f4c7c1608367002e44aa050c0a10d86173c37680a706ce50a457a40a78b9e484c82e40a18d86028415f942920b902861b39536813b062c72340978c424c5203cd08326fd01961938b02804b1dac3af87668033009400c93f900ca009400c93f31679019601280190eee019410093f308e1019601293f9003101467978b0d1df90096028809706de0064021817f04020154012806517c607040e1828903ae46449d4876923821e5430f81e302d901de7208e45086e3942032c0a706de1134012c05100aa0064021812d04164704069812b024a04b4012836f00320a242e7831918b201944bd895504ce03444568763043d0196144820100361144128918326e50156191801900a2009437286e704020dbc02a88231cca04ac0e28ba101420a2412c899880ab009404b84150032014401287c300860dbc86b80eb0dce025c8848f2f1dae3bf477580551e56019403b91d715ee22ec1324077a9222f02032c2c705a63b042e38e4680ab157c4098441069a1cd42ac8c1a80a3009404b80650cba1994239866300861a0c012848b012e019476b80190d024424a488ae48033010c02a807706de009433980190cba1a0c3328f9509163b5c7988f2d1a8a3baa00cc07700aa0dbc0128673012e0064021910902fe1b740288289193e05b424581590476534499b824480a3084c0288b1e80ef02740738079036e015403b8128813b01e402a93d322da02740a24077a426167c2ce807719b101e607385710ade155c00c8055008601e409087791b622b740ab8169096a005c1264169aa6e45620abcbdb012a2f2c5758a15011e324a090c05502ae1cec00c812106d2097c07385710fea06c40dc805502d1055e0ab816f003204841b4825f01ce06c40dc862102d505be021807900aa122c76b8f3105ae391a0b5c0550ae21fd40b4d10902fe39d4353895f0d39055e073812106d20d2c021801900f215c42b781690fea39d2090c05515ba066c09085c5028b1cdc8c6412180aa20a435c407980aa1f1407385710032010c3fa872500f201ec0d186a90746069c0d886770cf20484401834882431c9486a834880f3039c2b887250fea01543e2856f00321de43b085cb0cb24c7412681d70026005411d8d1d2b023f448d6869b00f22b745998bca81cf039c02a815881cf006402a93d30dba45941b492130b3e336491092130b3606ac0cf88031989026e7e6814480330064100809b06de084c2ba8bbf043d006604d805502ae31e40738019053d039e02a809b0242055c07386dd225a38640ac82010366067c0968125025624dc3f884b12a6e346c6fc8c6318d2149ca3d41218402026c0b7926506d2096c09081bf1a3e25ea0abd3d30136015498e8e6680330a84112801882431d3c0f540e78f861a8204dc09b01ce1f1410140e78136055c09080e70ae2010c0bf87f502d605b46968db127a6172c25d416d9c423c6c7758efd1e5e377413881ae82d700e49c5931d16aa24dc86282a082af15bc64f91110b2d04862b780550402084c09081b5034204944cc821f126e07c434285970101048602a821301ce2c7a04dc0e700aa010c0f1809b004a0434261848b02da05ac1098fbe8137039c2b8856f00aa010c884809b02ae1f143e19277090e444472d83d516aa1ae41e58c590241055e0ab80e700aa4f4c98e86b882db2f3c0b641578086039c04d81e30ae215bc02a910903361df40d1920d0e921d2c3088819083e121c39b8e5b07aa048609481568137122c240809b0c22193a073c0552461031e4208e4a80f319aca5440558472031c3e28055263a01ec71a86a880ab039c06387c50ba608e403c805500f61aa46c9834b06de31e433c856f0ae239b43f781a304be048202ac7c50ba6010c032819500be120c02a87791679039e06385d3047201e402181dd1cae172c032819500be524410b80151e62391c77e92c709c249942df40c780f2031c1b78616818f010c2e980c709160fbc1768239139a01e41829109093a06b40b886dd0aae08fc47a822f01cd08fe2ab85d300f20c148848e7523a105c603c82ed0472174c4e680c70086122c1f78233090e4a6c884849d035a0c8c182834b06d2097c0b88121040f030c3f741218aae174c03c83052212081c8d9828122b22294859812109c20d920b8d4a91a3605c460b8c2b18ce28cc593823f257d06b62e98043221205fc01c8b5520fa20a49c592651c32167c25a82c322b21db42c59073037206b4a4b881f015a32947ee449d8ba6)) (q (ReplayFast.packedGroup 6 0x3e02123c0511e623ca438c87151dae08e47964177845617440288f31000a3cbc79482331dae1c6411a873b2426057416582d51d823bac4e282831d42377412384b909e213dc0bb4247820a00f40f28cd529a20d1a115c0511e6236147948efd1b3e03be66e800110ea3cb43f6847b20e901466c280051e5e3ca41238f2d046a3a1c024822b1dfa077c07780508457091c79682351d0e08e476b8f2902d60a5427d8ec107de101c1154247848e1f6c77e41db805616cc0ed42479e520eac00084b9097a0374793422b81ba3c34172860082ef3c9c4738f2a800b091c002954329290016794822b04723b5c6c282351d0e4f5477581771e620b5438c85cb000a3b04443815d0c165404887887b2545001638c8004848f4f5477581771e6208ac11c8ed705aa3ca438c862102b90016172830f1092212c07a87eb000a4db2115cf2902ee3cc4796871527aa3bac11587cb1dad08ae2e59213263a377423581771e6208cc7438d850bb600acaa1824c82ef4f549f9941d08d60a5411582470e7e0a54a488eeb1dae05dc7608449058e2e940ae911f0685091e98e93f308d60a54a0e93d51dd6172c01e8239046a525476b81771d0e0bf476082e5058e2e62115d3f308d61c3c11585951e5908ae9f9846b052a3ca438e873f1dad0516021907c81df3fa41eb8af681bb041c0a2409b90ea1fb423d40019b0a3bf42f98275122e21ac37880011c8e00f406e8ec1020a03bc76b8c771d0e091c79893f30b9e1b0c838942904d20ef417d87050452026c192822b1d42019c312824a848f245c63b8e8710da236443888af080216dc39687171e523c3427491fe81df041477e802f04663a1c2ed824705c641bc1268f3081bb3bf46c28917080200bc06e8ed704663a9474340dd8002391c77e8d85122e21ac44f840104ea16dc0178c771d0e03745e182511e6213cc7948f270c5a4c0c786850723fd037677e891718ee084443586f1080200bc1cd8cf505960b1c7988eeb27e64f540f5941304d23cbc57b8ea11bba0d045fa845f104a338404280dd01b60a4c15581630f9e20e402381d28003361477e811500023b0407780fb1dae0b2469740019dfa361448b88750fda2024200802f05023b5c030800d000214641698f3101423baa140cefd122e21d43f684010466550474340ef85023cc47238ec101f63bf46c282750be652442db91630fae0b340bf8eeb28263774077829f15ee08cc9728e86853f0a143ec42819c8e3b0477e85f3292234da13ac5f308290996a098eea84a31c5c18f424d8da23bf47948d9f0a8e1c543cd42478bda245a122c08d011e007a11fc081124e007a117cf4b1e9e1c547a042058dee4dfa01bc043006e0562101c487112907c67748ee5086e3bd20f5c27b27e5027604e8ddc83bb088c04c9277239645ac3d3824f0546221491541d78f8625220e8c40b2a85013602683f91c2220fa0e0c4d91f6906fe3b3833d100d06ee2359536836f00f40ac41b583fa0e520d9d56f26ed06c61f38c7c835f0fe46fd41ad8086039a0d5c3af1ebd06a62cd85a30c25069e35891ac834355a485383f6833f08142c1417190fa0fb42f581a882ab013c341861b0f19051e28d805f21ba50cc2474111809e1a0c072c51b03a102063018a9f022203940408ab70a4e0e92088c1110c062a7a088c19f01c902060a38a9f022203940408aab028e49fc54f414782e20204072814702aa2a2c0408aab01ca07f424a87cd157505560aa81a701022aac072830b24fd055604080e50dea2aac55d81550bf22a7c1858e628103180c04040e5835603920b8c04313c505be2cd859d0ead03960b78abb157a010c4f180e518ae1c04a8094fb153e086453486711226439c47787830f861cf2072cabd01ca315c54f40e5951606b455e816f157605c455b804313c60eb40728521155614fc55a416f82de465ca8b816f953e05bc0d08305074906860d781a1156619e497a8abc835f2a7c0b7947302f61a7c55e416f83422acc33c8a9f157a1f240b780e51a562aaa072cabd0a4a039455b416f83422acc33c8a9f157a0c148578865118a06bc555852502de2ada0d7c67908f252fa0d0ca9f157a06841238a8b035b0c1c53e41a1809e278c2298a9f0f822af485783a504ea219444d81ad155612041fc9531034106b655e81ab29fa366c2aa41ab86462af20d3d235153d065e293937e828f051c55541559556051c5558abb0086278c0fe8494828f0824182804313c61ee429792d5118623cc6588abb0bf243445348a7d06120c445454111860a03940cf8abc81cb1bfca9f81970f921ce49e386c10f4a183a040ca9f01022af437f8197064653f2040ca9f033e1eec387804313c607ec1c68865113603941e383d501022acc6468aba81cb1eec02189e303f60e3443188f310ca2314430890722e64e6494687a7074a14b455a814701ca2aec8d18557022217cc20884ef07720eec8b284e70c76104a088c6ef0d221c84325891a81cb4e64072843527ed03960a1815902aa44641828209153e0e94648855701ca2ad455c84d109a614b43a6862f094e394c55e91670e61039654f830501ca1e9c37080812519039654f830522e6155c07281110dce02049cc84ef27ed020655e87bb0086278c0fd838d10ca226c3fd88c507060f1c1ee83d515664b5c96a91b708b6020c2968a69082e) (q (ReplayFast.packedGroup 6 0xefc615831d1ba50efe0fc87bd053e26b44d78d1106ba325c9018865039a02dc05c8009267a20440c8811717950d8e00c804f14660364593829f188a02041bd81f5246a30aca56838510ca1fec07080bd18be0cf623c800081b30364615833d246a319a19ec0d918562c9c0218a33067a025488491fd01020d8c91b8c16867b082418888d517ee31a41848bca81b308fc1c18305164e036400c808106f652b40fd87c1067a4b121a3c08106b62f2a14fc29f05fb0fbc13a429f86fe48d46158c69053e49fa0cfc61b0002160c34d819e847f010c519411d8032017e19184290086198c32f805f015e481408e87730dda206c3ef82fc823b017c9028663008602bc28d8323085211c41df867f196608fc1bd811d068e0202238c05f240a198c02180af0a3610a434487d91ac6375c6f28d6b0b6e11742f8446d9bae37946b58de10a2a37a2214c66327a5100641382bc8243188c0908f0287f3100403043ed87f212646fd416d8a6e11b41f640ad89c602b40b641f7a1ca07da203c1d310a907de0fb855d27190e3e2ab834b24a10da63df81fb011634441ae833d992e21940e688111fc60642190c01b0852080a18ac01903c90c4e2d482b704cd0bfe2968521159909d62178000840319c48f7419993ca157451f41778da21c643e540a9815204b600c801e8153010c4fc81f501522cdc17f8b3b0ac614842c088c1117e241c406812d04122bc43fc8b0506260d8c1c788310df20c142038b42825b0bfc59d852102fe0c5409640a982ee0c74054417782ee010c4fc82ff16762c4c9628865118a02a44b88323168502a6054815882ef02a40bb8b1315e210341a68201160a15c42f4417795e202a40ac8043069655845a182ff1676149c0548177003e15c42ef4177860a27e40bf80af02ed02a623880a9069647f2054c47103322bc400c801f008627e417f8b3b04ea0c1405483211686149c0bbc01f165a0da42b281771c5109d6104804313f20e3c1b1833c8333066423884a9064214fa0ccc471033212a419086e72a6a1cea0ccc2ff16762c8429280430032007c08a89f925aa22fc40682750aae066213ac04313f20bfc59d81150032007c3fb8b3f08e20824093812f03fa11cc368935304ea46045a18d4d060a259a239c04313f2006400f892f067911c600c8af11626103400f938724a22c4a19ecb0502c637f459642ff867a2cdc00c801f0ac611c45898c9108ee0bfa238c47118ae2d0a238caf1023a11cc2b186350a5a1b4c46088a708e21392239c6ef0e161bfc57d8b430c6a14b4460890715e20c24203c6d30e450cf600c8473008627e400f847b0ad62cfc596836902ca0cf437f84a927ce04540ac85ab060a3244589433d803e010c4fc847b165a15ac59f847303fa050c28e83c7080e2cc4927833c88f7007c239804313f202bc1b48de288e70064239419986d2066217fc2ff168511de18d8afb060e2bc2239d387003d0c5687b8b1282ef0c5459b856b167e2cb4a288b1308e60d2c447927502ed11ce596945123fa2c4a18ac17f0aae036408e80af165a51445898315168612a42968193039a15fa18ac31b064220c457d8159160a4a8c33741778eee0d8c58281631bfa1e1c2548177062a2bea1b4c24501162cb211fc23f2a5e0da2075c6770f421f143b180a101d502a60218151029e02a2238c48d2239119600c86c488b7121ca26848a88ab11549b4445985b238ea228c4dd22e91136954888088931204000443593263c2220cc02b0771104e0138225137d039e02780e6881b0d6c1ac801e880f10640b284072b2a15043c588b511321162203c7870f1e4b9c6cc43f786462f3a1cac59f072905de1aa817687cf00bc2f743e58e0612aa0ebc6e703ad0f5e27684648793173437d40dd89e603720d4c31703510f166aa848a877b083c1f243bb8b6e4f0a1dcc26f0d3109b6136854c87470c5c31c4179803605e21cac5a90d86460a1b4c9b514250d1e1a186d32a5d0d0e12289fb0122279a1a0c1651bf90cfe2438000867b122c00041958376065219dc00103a20c6691c81590ba201044a283010fea36bc27b8c3309e2045401b910f19e60574040835b0c5e0fcc63843018002074491d41c3901e070a17ec0190eea203c04041c38386020217dc5991bc10bb62068a3885cb00641b8409f813e3cd479e84bd1e050b4e5f98c23060e2f0a160c2c117de2ef41848c4285832a3c54142bf8912000204ec09d1a350aae7708d7b1da23b543148832813b2bdc04e87ee853f0c345e54295842a0cea06bd42301ad0a061e48251223d09d600c86e70261099637e8e6484a3182c2a7424d829a0cfc9684247803202020ddc1bb2a8508ae3dd87b7162506be1e78dd882ef058c952409d800e191c444409ba0ce0c02028c09b19b900163d3807308ed000600287f5000100160d78d85000a391c0288f31000213bc79380fd09ea3cac25c81771e5a3ca474380490db20634132809c835f08cc00281588003001424f817700023cb20bbc00517c901460028e471e523614028823904663cb474380ef880619d2028cf29000a391c36880511dae1c6416b815d179e550a028cefd000a391c79484d901de3612002c22b0ba200f41e2822b048e05dc74380051e5e01447988d851e5212e42788f270d6a34a447d88fd217e23640d78f0d049a145c796424d8806) (ReplayFast.packedGroup 6 0x2772241c04313bd12060218a0688f7010c51544798086286223ac043146d0fae3e489b287c30d14333411f806a047c40e88711bee24247a543df84f60f7a1d5c5a30b520fac23a4315807a0c52155c0331de50696238827482231b34aa240339afa11140ac80331d9e3bbc602858d022209a49f98ca11ded04462f983ab1b5600cc22288e480f70d1403d404f8a36013a057c5ad0555013e23c80e707c204441a290dd1a7219dc0d287a50032013c99894cb0f8a02bc7cf8573042a084c4d986c1233111e607383450c6d02be1a280af0ec6146c86e40af809e00640574477868a26a2239c009016e02e499e4471868a146c26243e3868a4baa1b8c3e306e1119644b890e84cf47048a082668863010c057c283015d10a62d9835780560d5a130d1f50a26098494b4407898203621f0c34509890f7e5cd8216877f47043ca42f5811a0bd21c2c219051d0da61a290dc81cb0d140724363868a146c6c942e781761e4c8c7883b05ce244a1a2c05f0cc63f7a19fc05f0b960a14683430186460c02199c40b00010c4e1918313265e0562189c73b09ea17341f042ff805e0ed2178d0d3266d0ace5ce8572824b1bfc092422b8f7e08ac58a428d81fe0aca0d9c7551f75061e034862b0caa06cc1de88e10302061c378956d0fc2338407c8167051a101a161c313119a0b0a0a9c06902a50bbe00c8a8485b700f47e642bf81762752153d06505ae0b2c71d4093888a024a00ec0130036007482486ac854b010c5588a31184e31741b48b2283a7074c41c829285431afc1a2429f80860afa139c043067d0996021846484a30bfc56141138d5a2554089424380864dd211fc9a30e5d089e4cd802483cf1c7c06c4155844e0c8c0218a4100322b1c0f380a9011608fc61d87c106ba526c43287fb25ae31d41398c7f0e9a089c3e181550486266c36f86e504a21d9c4cf910f04ca10944e588228487079c054823f18761f0400c8ac706ba010c520949b10ca2314113815518f60a7c1fb8c52847f079c00c8ac70086090c06c80af047d08b62b28296844f320c00c8ac717b6180c61d830d28a203620f3c1e7299a30ea0f3c22d044e079c0aa8c7a83cf08b4113804314821f040f38865118a0a7c6298bdb060e3ea45fe429f8a4a4b520f3c019158e010c52081e7293508b61168c7b0542320c14f8865118a149c49e42a1864608b463d80431482006456381f517b60d6c15088231f522f3c887907117fa0d1c09d8c1f05e20e12150c019158e2f6c1ad822d18f6314c2928d5c845b0a840aac323045a18840aa42a199060a7c4328c830f7623140218a4100322b1c0fa85850aca036214fc7bb00322b1c9e28bda852f07f4492427f8286557a121c0d90aae02a45ed835f0086290404581f5048607340b180e1183e420441888c32b16320a121c043148208246fe87b911aa320a11fc04314820234a3f422799060c345ed41e786b62f6a0cac7870f1e1a5202fc01900bd0476113929a80bf017c235811d0329017e0f3805f0329079ea9b81e683cb47d49008370832b065413a41cb8bb61eaa0cac043032906ae3e180c5039505563e18323124254fc00c8d01045a1b043728251131232d4860815882a709fc3f040d982aa054c06c81e5012a06ac21887348357054c12180d9053e0d9c60b801901020a5c6348153060a0554615823f03f60e1442e884f10ca226c430884503ca02545e58269054e4a9c177833304320a9441e81ab1d7d0a7e0a9831717ee0c140aa8c2b047e07ec1c288651136218442281e5012a2f2c06c82a508623ae41538c1683cb00640f24243862e2fda0f2c23f1796055461581fb02a60c1414f89ad135e02041ad838510c2219442e88451136213c14b8c69062e2fdc37a894303ca046c15282a1182e0bbc153821b1af20ccc121933c8543054c1828155185608fc0fd8bcb01020d6c1c28861108a219444d82a5022a446415042a582a60c5c5fb823f060a036414f8c45054a426c42f8c63223a4e640d283c707aa319c6468c5e85430d1c06c41e582a608fc18b8bf7060a055461581fb179602041ad838510c2210c06c82a102a200f40f287ff03c20b6c60b834786ce4502150c153047e0c5c5fb830502aa30ac0fd8bcb01020d6c1c288611086036471f836705b6305a14bc32302a5055618e815381b2564406c829f188a0d8c04a8153052e319c0d2815524b20f7a14bcc2b068e4b1443288c501b20d8c04a804314661a248d180190002155c55c904902b2443c24381e3054200f4317929b020e0a5a0a9c0d906c602540218a33053e3114615846b02a6319c1df93e51dbe317c11a929a877f30ac0218a3303f60a7c06c8c4508d6054c633948110ca226c430884506c602547708d7b0be616cc11d83190432088c7688bf70a760bcc0258c630a6232341ea8c5e86c730ac1b18043146607ec14f80d9188a11ac0a98c672902218c47986710f7e1a540218a33053e0364622846b06c6054c6338671185607eca40885d21ce0eee5e9891282a709a4344851b06763b7c7708ed102a60eea1b1c29f188a30ac06c8347258a219442e8863118a1fec87388f306c604443ad8479043246ec62f436398561f040218a330176319c00c867126fe07b414988b725f61a5404080890b660d5a1a3cc2b00320d1a06cc04306c6319c59380190102036451980af06f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2304422828117720bcc0b9428187aa050c1db423f803229e40cf8bbd0f6e139c0cb8d9917722eec113c3d52151080610c801914f215c431a852d118221144838223172e0bcc3ea8bb90da20f54927939905360e4c8b24125833e2ef42738125169106ae5d8815d033e2ef4273801914f207d424a419f8f8a067c28d8476833f06ac3dc819f02b906ae00c8a7909ce0cf45d98bb5011a159405e82968333006453c417384f22e5a09dc5270de614440e78078824b1c7c5d9410b8e9e05ca074c7a51f3d031619180330e76146c17e40b383ae036204bc033012e017c0cd80c518d5025e01985710355010e6c882d91add00ce3e186e70dca00cc02180970ae202cc3c086c70e9a269c2f18125095e569404f40b3812e08e40ac809705ea1cac11380250dbe1b944b987c30ebe1ecc0598571008600cc3738019218200f418085530e4e027a04bc09700861f0c1918571223e1e0204bc6e5012e085c36f86e700321f0c050875f10464304191823b22f23474824897c812f00f40208043024200ca021c6df0dca08fc36f80e900861b9c04b8239248d025e04b906281d309cc3ae87310dca1f0c3b3899f0dfe1b7c37380190ae61094074910f2aa503a68a18158808700043ae86e50dce00643e1833513361cc43b386ff133e208c82490c1008503462d98ac0814f1ef42ba40338dca1b9c00c87c318ae0a041ae80e901a21ddc019819915422abc1af837d014d00ce068877705021f0c07487670dce315c2b8872f0e62198436f801902b21bf437f813b1f2e3b6c77985570e1e04541fd914321820c4c7a88f8f02163e1c24b8f8923e63af432d81550d1a451c28e8aa1006615d209dc31302b2450c860810b05a6443c85a8d4282170fbc0858da681a30a043e180e90ece1b9c62b85710dfe1cbc398866106ba1b7c00c8781069603440ac81152286179c09d9125060e2b2209dc5c90402113409d880d117e1602100c30717f60fcc546413b8b92127c5508beb186e30e42268377027614940b2880b101a308c3ee88bf017a468c61a865b02a903463738c57050203a42b887c30f020d2c37287670dfe1cc4330835d0dbe1b4406881152286179c1008c3917d60b7c60683672425080614080e90e621f0c3b386e70dfe15c43c080d10dbe450c2f3834b228e00643738ab881a30a0407480d083330d341be840c81d31b9436f89890ae20a043e183590aae1e041a586e718ae25cc4b18155012a19a43d3835d00321b442e487bd01d206641c582010f22129c432885d0b6602ec97c87fb21ce038c1488447083106661a585570aba15948f88d5f1a46219442e85f30b66226c8738e65074e0664254928704ee105c5a5826903c90e9e18291f110c2210c05d92f903160b82074c6e70dbe1b944b1815506b2155c62b8973012a262400c849f224a30d43fe91dd191a105c1e3892101d10d663738c570dbe1b944b9896302aa02544c4866900321c3c1ac83a70b92494428e87fd0e3e0afc9f091c723d630d48ee8c8d0b6618a49d088e30cad0e9e1ac86e718ae1b7c372896302aa262400c84a715422afc1d381fb0f7e0e2cacb88651136477421f80d886b31b9c36f86e512c605544b9809506ba315c00c834b0b56129c4998935154207ec1a687bf06b21bdc2c245ab86961b9c62b86df0dca25cc4b18155012a0d7400c835b06be265455789970b5a127a1aec2810dce315c36f86e500321f0c53f8bb70b560d2c1ae835115d62ea41be85710f02155c2d8437d8cc21d9c1be8257133d16c64b7896d09d625cc4b1809502aa16b637b8cb68b571b9c62b8bb7003229fc48680d885eb1b7c372823f92c608fc17a45a3869a2aba226cc3910022a821a6c34d06b62a5a140c323050107660a0844c81af076406b43eb881a2b7a17ac34507d508ae0fa82f483c31a24115416d83c205b22ccc05f11e9165e02f828881d70d140754177860a05da259c409096516561a291b48b170d146c9453980be14e229ac3451fc114a61a294ca899b0d1436741db841a076a102c13304090fee082852882af0fec0ab42bb80420aea175c2d10999048e1688122843b15c410e42818f420a02174c5bb0a690936385824c821b146c08641d386f20ba417581d280f301e467745838aba47aa2bfc73b1b5e1e72011c02326fd0d0e1a18081165e022c24c40cb8d2e032a2b8c57100be3f7a2bac193039b073414b4571868a11ac13a4261912e09822acc30108210ef635a83bc8aab104413a454f99262b422a0ce4f0e66392a29fd48f00c111060e8800087573c242208f48815b02b406c404380860eaa29bc0431ac90c8602183208333010c0cc445b8086116a10ec0430439035e02180d68687010c1a142ed80860bb2101c043040514c60218a42869f010c1a7437b80860dea0f1c04303c5147602185e483df010c0f74519808620da231c04308c50f1602183c4874f010c1d345178086289228ac0432485144e02188b28a0f010c4f644f7808627fa275c043142913a60218a0c89cf010c50744e580862842271c0431415138602189f689bb010c4f544d1808627ba262c04313f5130e02189da8983010c4f444bb808627f225ac043140512c60218a008957010c4fa44a9808628ea253c04313c9127e0218a28893b010c51e4499808628e2247c0431435122e0218a088913010c50944878086) (ReplayFast.packedGroup 6 0x8342ee81651c9e20fc9f4957482cb1f6c1e991a51e9a3cdc2108f448267146c04480e508e2101478a839d1b1a3cfc1a280cf01ce37947a582690d12165c753823306963a3c2ee81331c9e1f6c1e981e91e9a0ef479b41338bba012c015839d1a0601340c38f37079207a2073cde51e96111401d84471e0a3d1420d81011e7e363411985d11e6e3a3c8d2804d1c9d0226073801908e20fbc067851b068a04cc04080891e96379411995370116363474791f91e090226099808102ca11c41f7851b068a1a243868f4b1bca3c8431480890aee54dc782416588e20cf406783050a36105c0038165164a0654943858b15b1065644e8867215e48d405941338266146c1a29537038d04ce28d858b08e20cf40038165082e146c0998de5003e07e404684c109561f042b2944f250d04ce238833d000e05940678133063a1452067c1a50a36033c0d181ab088e3d140e48195042a3b9a0e4c0cf034606ac222851b1e0906ae00c851b019e068c01d81950426379403ac0750155068e28d83451e950656a9b80190692086419e80cf0a360d1415781c7082e001c0b28195048a12ac122851b1c0a162c2604195855e04ca0b2c51b068a43e2067c165019d050e3148ea7000e3c82067c14308e20cf4067833b0a360d143448de51e0a3d2c6c6802b0b760ecc22f887510de3a9c3f68879000e3c8422b93511ace3c54045917d085a02020a1c33b01ce146c1a2868904d209f47828f4b1b1a3a9c0178746827310440d241378106013c099c51b1bc903ae00c85c880a71f441e684610266014c413840922fe05c43668f610e16042409b885901d6152209bc4610f8a0422099c46100a6209c204917f02e204440ac41258672214c12f831105c90436128835506b630442968c0c81c719f432440e182ba04943cc830b011a29d2068c0330e75033e19d8348816702cc0d18c328167021428d858b019e034418b80191d5a1ee404283db03fa15c45b580b30b0a155c30285950f8a04343a6850b06e21e02068c0e1019e397c00c80811d5a45cc3dc80850a360cec1a4904922fe03444e491bd16d630bc0598d9881a3146c2c58230819f033c042851b0166162c5b540cf87b603846ca8133186502ce07080850a360cf461483db07de07f44c6898f118222f4461884521ce224c8408277237646dc89192d700d201242ee83c700564cf403084110fca0cec85f9095060a0c8c98582c5186602f43798942810b09cc00c808101a22dac067829b082e0214619868507b6038461887bd03fa02cc2c388c311e615642f986150c1206544eb8c2f084a20aa067c0e1010a30cc13f8c2d07b630c43de81fd0166161c46088ab078e489418d8be8810b0f6c0708c310f7a07f40598587118642041f7898d131e033c1e383d5185a1bcc09d8511039e04dc09c80e3003200ac04080852679033e0688b6b0d0a050c3a881ab02b2006404086050ac6033c4bc80d88357050c2ab80d116d61a1422983db01c230c43de81fd0166161c4608907108a22ac2b88305062e2fa405e87d50da21b4c8b280d90032493c3028c2d019e06aa0a1c14301b21c3c1ed8c310f7a07f405985871182241c0688b6b03920c1418b8be9100a02f20e4cedb04f22b120a1c0d116d60a6c20b868508a60f6c0708c310f7a07f40598587117a22c446088451156050c61681ab019e396a0d5cb6b07de1d444bc815920ba0c145f4922508de0bca0a1c14300324e646638081091a14f461740b381c203445b58c310f7a0f6c0fe81a318662c4475681430032020413983d501664e6414d8cc70b0a123420b8c2f239a22f208bc1170321068e070819f80660fda070cc21018a09d41ed8c21186614bc6ca88c3210207f4224867906c62dac05d80e100320204045810d1615059619d81a282670f6c0fe857122761604618855705ea14d40cb874d0abd0346618867107b602ec0fe898d131e034489d802302664754ac48079000222f42d9842f21ce213c1f7816481a330c433883db01761ef40fe898d131e03440008109085e0fbc00c80b30b0a0a5c9f081c9117a47642d990e7109e059688589130bb604d6024816681a3034461883db03fa0afc8e18c29000210bc00c80b38ae202043028563016603641138b1081a30f1c00c827308a60f6c05d8c3101a2008cac4807900561152068c001085e30c42b883db026a1c3c13f8c2d0a4203640688557032d034633880bb0f7a275414b93e101a2072209ac42f07de02041ed80bb06f230c43de81fd131a263c6198b111d5a050c22d8cc717d230bc3028d9902ca275414b88bd0fba00ac0258085026a4cf20b3c62b00d200ac030933d0fca1fa437888cb04da059c3f0419980662f3a0b9c571012e53bc4d38fd6817b006453c84e7176602340b9819f177a02f43de822c832f23fc2654173824a066404b834b033e2ef43de84e71766159404681cd1bf904960928bb1033e0bf2092c173176a0c140ae84e7003229e40928bb90ae20f5492793990f4e1c0c1f881592a8a0f4c2898bb30886030c04685650e32274c719412582ba006453c812509ce067c5de87b7032e149c46088bf1156223400c8a7907de067c5de84e704f22e5c2879225078e0a6c5d98417011a1594227844b0ca61944571949d23424f9c0b18ba282e72ed40d5815d003229e40929111253608641008bb7047e)) (q (ReplayFast.packedGroup 6 0x20b406782ad08a601b421d80011c9a0f1427a9454824300640ae80070f7204845d38bad168e1c7c274412186560c9c0c98e3b0aae21dc2524111822206341ad8355003253340038a99069e324c5ad4111831a47f40ac8745017903d60038e991dd2083c1cf80f504e903fea1c898881eb0fbc71f81591afa08cc18b802d1cfe0af4024933f1d71033602b827d007203344c1945481d3255c32485ae81cf001c13a8109001a17842dd8159001a10dc11c80c300ee3c746528d82819f001c13940ad800e042204dd17508a2116476640578506015c04b80190b9e00e4376820b0d8202b42b9809a815b00640bc80aa813702b42f0809a815b04cc00c80cf037a0a1c02b85cf04fa00e405680070ae61da43ae810904860f448cc80e326c21b044c48850819f06f414391d701b1026e3fa812080af006413e803905060a1c04180570dba43140cd81bd048601d41e880d9019a07c41c08095000e155c0aa82b31926145a02bc7f50bc239d2017c2711ad500366c7802f019e1f6c02b80e91e960034119809b1dc1033e02b80e9045d00360748e911e960034073409b8e3a3d0202bc02f0bc2379c01580e91e9603fc0678f07001a316c642887111da1eac2c780571e9e026c765850d0629026e02b81111e9d015e0748f4b019e3c1c00681391dc237d47488c8510da23649848f1700ae00bc2f08de7005603fc3d585d50bae16342ff886b01ea1bc401e8d0901ba173c79c8f2f013607ac77a81471d9604143a99428828f0b1c0ae828d07220ca405e87bf24e5026e01793f304d2173c2f08de7007a3aa403482491c620a2c192933705e250a4230809a8273033c0068f07005e17846f3802b01d23d2c07f823303963a42088cf410d6e03a47a580cf001a3c1c642887111da316c26a86d4819f03a47a581111dc208cc0678f2e822300bc2f08de7005603a47a5811107a604e40b58f411e9e05dc9a08ef51e2e27140d88143880a000209cc02f1d961f6c07483051e9e0b2c2bc4111860a08ec074c0e908820032074c00704ea0444000840901d23c5a09bd41f0561044619985c3005d03fe31f8f0707de00bc2e186af1e9500be0ac802f04723d2a017c02f1b1e00340178c5b0c8a3c1c7288e5d10ea1fb46c7802d00ca3a4402483f880cb08cc0ac402f82b239446c782390a7208cc7a58f4f1d2203bc7a0400d9e0e3d041ff800d0bc22bdc3f78d1b026e00bc7a78cdd10d621c485f88af01fe3ce41c983d709da04447548ef5051223d436480651d9503fe07f8f4b047212cc7708f170e323fd207fc0072ad23c5c2308108805f04dc2f0802f2b324fcc2e38f391d9603fc35d81391e96055c78b932d0eee0a2209cd5991e7212cc11a8f1707da3a4209bc4d5097a3d3cacc8f38826700e400c8074801b394478384d707fe00340ac82391e96316c6a882331d2100367288f0709ae0ffc0178133076a21d43f680611e0e135c1ff8d09001a011402387d702fe02340fa8de7102a00e403a8431030607c2099cc5b17ca3d2a074cf0707ea03a47a785bd086503a602583f5005e3d0464c853b0fca1fb42c490bf10ea4c2c43485091ca2037479c40e78092316c78386450a75033e2f995431e8208ec20280cf1e2d039642d89cb0b52069a064c097077d028e73a80d881233cfc7808d8907ce3a2a027c34b012d008600c86bc800f013c1b18007068a024401080a31b1e032478b8f41019f08cc3fa85391d223d3c2da871501de068472884f11e71028e01080910146001c0648233014903266bb80e48147028c1f795430041028e00385b30146008404880e50d1206942fd840511ae237485f87eb0192033c2d985fb11b621e446b90bf0b6608cca9b82690c62360c7858e85274e531412040c9800e16cc34485fb11ba1fac46b90bf01ca00840d284050192033e6f08d6b1bb255a40258ddf0d460f4c6e340c9800e16cc34485fb11ba1fac0728021034a10140518091068a0d84223843f2a46360c78e82330ba24694a4786a31c89028e28d80a306d102962ed861c81470244010851b01ca0f343fa83e30466190c067885680f718ac9f640218032029428d83690cf2509c00a83e30cee039442b80cf01220084098801b0f8a11dc91a8305068a42d403d80c90242028c88e40c98032036468d85570eee08dc29986db0b4501ee28d8689014a0da433c9427003619dc3e28477216a006400a83e301ca215c067802102621e94294846d1fb214d403d837b01460d9c2008294814b02941a287ef01220c142ab9235192202ca052c3450fde0244182851b07c614a41bf80a50a6a051c0b480d9223a037409040a5a46a0e9405940918a3614a404881390ba202947738534814b146c04892390271024628d83e3278e0394238833d01221d0c10c8529068a0f1c202933700ae19040b887ef0d9a02946d785cf019102966308b83014a46ea048c09108e1033e3e2834501d22522048c7430f8a146c29483e301ca0cf40f7801b1a3a10ac02981590272443c2e883d3234a1542047c03302e50226047809124a2120a003c0cf064602241348471067a0fbc067851b068a1a247a58133000e050c09b80e682873c142bb802f1b19001e09b8006826718ac0a14007868a146c0678471067a022407280e71bca3d2c13483ef080a3c546c6804b0266001c790806b0466174413d8e8f1de6) (q (ReplayFast.packedGroup 6 0xe622080350076040479b8de508363cfc2e891a51c9e00446c640358882022c01c808900861f6c01a40398c9608cc01c87db07a601b2021cde3000210ec6ed83cd1bb237942d98d6b1bc21fd4044804309de1c740d08dde807300d4220808b007237946f08d6b1b8e03bc6e54039806a1fd401c84ef011635ac6e38de11bc6372c6ef843b009a376c00083cd1bb100e60458038806b1fd4aa18083088e00046c58e4d1e7a07442028f451e2616cc04280111dba3cd411984ef0072111c01a80ef1e7901fe045808900be00340f48f4d1bca3634015804100fe393c0538f45088e062c26f83b902463a9c76483df0db9029e03f8e4f011208cc7478d8d1e5a529479f8f372a8601342028f1480ff3cfc04483d31e6e022c6f282331d1e3634015807f07da3c52045c0572a6d022601b87f503760c64044806d09e20562044c5d11dcd0216015862c80ff050caa1406d801a00e4aa1806d1bc2377c6f283cf00ef000403ac4051bb101b600684472a463cd479e8f4500020f341e78f128087374c2238edc807337a42238f48806b372c2238e8c806300341a5803515ba16e416c82331b8e08e471b8271007254dc144804300da00c4000807f00ea01dc32b900911d20f343f9903c80ff17440208add0472393c01a84472a8639342028cc3081e37fc1e78e4880ef371c02480310b72334c03ac6250c52391403f87f5010215b40e14039806a0b641a58add0472393c1198e370bb600346e38d630a8200e2036c00d006a203c02185b905b208cc6e38e37006208e472785db0002150401c80410ba252941e080c71c9210140d08dfe807300e472084450f5501ae206801f162a0d545a88b0680cb01ac032916d095901960038019055e01d4032827500d60214a9b921322da13f480c859f0aaa1dc43b2810907b20f5418b806c80eb01ac00c82af00ea01dc1a1916d126101de6f48de12a6e45b46eb8de5194235aa03ac2af1ba60d0c8b68dae80d715c400c82af010a12e4a9b800d006a01d415380cd00d60c949084075aa6e00641578089000e01dc0849537007200641578d6317ca09d42b8870f0f86030c03a82330fde42641b281cb14390226032850280ef001ca9b8be5082a09d203ac00704ea0064157808500ee140c383806527ae426c17c81bf02de24b2032c05f001a01dc00c806500ea13c468d80891bd2378c6f0857d0e2a08e46f24089868602247a48f3d0e2a08e47a24075800e09d403b801900ea119c1a9844701130cbc040855d011611d203ad3d707120f540674065800e01dc00c84ed00ca4f5c84d845b0001019601a806508ce42641a180750a81021607385710dba14dc2ab8097003247f407a800d060a029c07f8085047249a46b04085800e0214044851481ff001c138840d0a2a021207acde91baa0b641678dc71ba20c5c1e540a7800e0d0c6f48dd505b20fac2068aa9014e11ea073c5710dba14dc04b801915ba45b46d783431bd2375416a8dd280ef15ac03b85710db901de2b880ff094225243e382e501ea01dc07381110eb103d600389490f8e0b943a6856b03ca459407f84a1093601dc07380f50eb241dc0a48979084e080c13a4111862e41da07fc74d0ad64b8c2a882e503aa1f1c1cb805f129103d62b583d325c615c407a82e481cf039c03b40f58f8e2522073c56b04c21d3401e921327a6536c2ce94330dba1f1c7d881e50aa201fc251841280ef15aca9b850480d746ac16b8e411b8e209471c4065806a08e4153403997ca538a01ac06500ee19fc007c0651e1201dc7a685b7006a2b7477b805f04660034749800f00ae00e40a28d911e4a012421b853a801f00347a68e531e1216dc6f484db053a09c40c4886f0af609b4007806700d63aac79286470b22047a01ac035015715c40064035815601947848e53006a10c401b82330372364474983ab29524b9201aceab0c56192c7848035114a136c47240ab9ca6033476682c901563b8a066c27b024902ae0328f0900ee3d342db805f001a36441198e93009214ec3c484da80ef36440328f09047208d456e91131d26012403b84390ae200340ef8f4280ef364474980490b8a01dc00682850c760f8203bc0071b223c242dd84db0a7600041f788f108c20a7a032c4411ca636447a685711e8601dc00681e901360194749409b8806176c024847f0bf901de6d782331b2201c47a68f430806394c024883f0fca425495b82e3005a0004106953700ee015c84d8de91e760e8407e804d267a55b478c806b1d564cb4792407780e215042b8800d03d2426404d807506963d0c766871b00ee338ca9b84671b2209ec015804908061174755883f0d161f943789095274a4adc198884680ef3d0c04d836500ee10c40bf8ca51b2101de7a1836507fa15c400684db0d4a364203ac2d10c3101c674585431d2501be6c48d811ade35cc6c881c11b0d01b62088c5510fd015e00c80570486033202bc5e1050e0a0c01c827d00ae085400c8075048602ac03383d1070203d40368001000e178401c801900ea090c040807104ea0f441c080ab00de025c08480ff08c645c41ba8fe507aa034c16680e71d7501c6003800d1c8a01dc21d8e4d000213d486283c480db001c04185e1050e0a0c01c827d00ae006403a82430156019c03883d1070203d4006809704d2044471c8e4502420d542a291151c82) (ReplayFast.packedGroup 6 0x69201bc1590282540c8b582b702b204140a69049221e0504000823b007a00dc204840b083e0164013899100bf02ac4e7405d80221fba017c057051100869bd94810081005e33880bb06f2074c1734013814e001e13481ad04d2001c8b68be5000f001c18b800704d254dc02f823300424fcc2e791192412085c191831d0026005400b906f005e0b94a89920904d2017444b8263281a47040128399000a033a02ed29b1ad20a8c12e86c10a963154224402f84d223d47ad8cd7054235a2010c269000e08cca9b94e300be003401089cd010e358c73a807123ce00bc1da805d10ea426c3f6850300c202a4024865301fa39fa038c00700be003413495370042024402e80cd2166229487c80ef088a18f202ece751ac62734a71800d105e017407a8e9300e2287418f40f5876a21b446c95730ca603d497282eb1b2101766bc805d25ca39ea048cfc91e1235fc7828e41019a461c75d408784d2001ca9b94e300be008401e8233029e0544909859d010e02446eb8f091afe3a04782802b0925024604888a521f23284880409184d2027447587ad096e104c083812701220362043c05f0b32479c04e80fd0571001e010826902b24fcc0038087079615fa043c08904d208ec1118571001a479c47a88970fde03f41558dd4800f09a40ac93f31b5e1cec00c910f0476484c0ae859b0b3a001c04390ab00ca0c542b488ce810f09a411880652181001e010815904d2484c2cf93f31b5e1cec0ae80ff003206dc824823b044641dc0038065118d001e134823b044636bc39d815d0112006488781590412001c172890f0822019412d8337020e021c25f809189aa47da043c69d0a62374a010cde102120cfc0068f3f0b66362401083ef010e3b6c04880891b5e3d0c7808f7909220a742c7887111da3e3436b84b91bf2132473a82cb062a0f5c761409184d2402a043c02107de37846c4802b02120cfc006826f1d463cfc13495371e023de4066839b053a3b144358873042202447a193f31c9608cc07d80871d15024610882692a6e3c041cd8f3f0b661adc1198e8b02020242010cde104d254dca7180208213378470e8eef001a09ac2668ea280a3375c6f48de11ad601446e5410380220c62080c5db0c9a205a017c02f1af903fe4e3948681fb003413883e90c7a37a207bd39b1df503d67298e4f0c7a3902077c2390069021e1748049010d03a60468feb08e6108a073c85d109e21943fd88b71a2e059c69140d5826a0a4a065c6f51b2a01e446081cf243d031e0088d1a800f001c15240b1800e0bba055c007064102a60038154814f001c054409b800e0872045c00705810216003812a8107001c469407b800e0f1203bc0070d0d01d60038b7080df001c5a9406d800e2e3a034c007091d018e0038b9280b7001c240404d800e2d92022c00714e1010e0038b808083001c6394039800e2f42014c0071721000e132801900be00f42e793f30066000c27c87770ed204c410591c1051203240a8802905320aea001c007047200e42e7803300061bb427d8554800708e401e85cf0072180c01980dd00320c142d285a90d7e1b8c86081b300061dac3ed8411225e027c06580b08007001c01e80190dc604c40a88029016a4fcc3618103068e03dc06e85a50b9e43040d985690a3e1afc2d486b300be08e411980390c0600cc1348305051250dc3c0828b01aa0a7c0ba83ef082214e43da80331146000c0209125008600ac6f084230939010ea47853f0fca1fa484a887900863c548168e8e808716cc374805b1d0901066f18f1f1e8a076c746403980be00e402180450dc6173c4c4804127e6053c0a88979056223ac03e828901d217ac0124045800e0f6413a4043800e00e427d844902124062020c039000e365c139403980664fcc2e7803d0032017c2b48315026203b410591c102a20c5c081802902fa255c875816d004a50da01acde11bca35ac02280411b96010c07787ed1bd221d448b8dd7007206ec6ef800d0b6600d438783c8808b135c6eb8011008a08cc18c40459bca135c6eb81bb001a16cc2698de309b237a46b58043006a1f9429190bf00024c3403a8da4808301346ef8d6b005a37846f28069008a08cc02084ef0376374c931800d0e3a16cc8478076808b37846b58c9b1bae01141198dd2808b00b42a3886d11b221d43f685b7080654f43518063194a1ef40fc8045008e20540c2829680d337846f28403005a37a417d82331ba6022416b831f1bad0136026803904660222026cdd71bca378408a8d630a8e21d43f681591bc235ac11980439bca372c02486a28073550c01c83331bc900e601c8de3098e550c6b58de101fa004400c8081000210146ec85092ad215749ce403989ea00442038de0806b35ac04d8dca802302ac000803b006a022c0088de9008600e4aa194a5080a06bc6ef40118002110401d8089006a529400885d12a8608cc8d283ef080a01ba008c035294a000402184410076022404580390b66013400885d12a8608cc8d284051d063c640778e42809b022479d87150ba208cc8d28e8901363922008c043007600d40458039079e00449588e528087110401d8089006a022c01c85b30c96010c21f80011e3a3d0c08083cd11463ccc78885d91b1200ac02585d1046654dc8d28e8b1c96031c106827b1d4601a403d40438116378201dd59d0069)))) (q (q (ReplayFast.packedGroup 6 0x23141ad80b9012a15c402d81fb0b0a36646ae85570052149c5d0924500d902e600c80450172018c053c32300ef06640d2404d8036001c18e910923fa564400f834b014e13040b187bd1bfa2b6200dc01b16ce180c5ad8017061a324400c8a630aca2d7a00dc04d09ee15c404b803300360d2c3a694ef0aae15bc68a8a6316b647ac03b401b80360064531401b812e0d2c27b801b018201de3d18ad280372d6c27b80c500ee2d7200ac015003609541c040cd8c062dcc00b801914e60d6c4868b82818301342c18b62817b02f400394cd098102f6245801709620c3400c84c328a212d205cc52d28ad02660038ad481270c3400b408f8032011203bc09700ee0d2c919809480ef15c404b838f032d01c609386ac80df0044a5c404f9f3a12c2025c0db0fba03e46e7404782c637f4059403981ae231a01bd33d008e012c288402786121f5200bc06f002e13ac02785710032121c013809703ae1e8c1a58479123e02f2013c0170032121c0fc8571001a01c403784eb009e00e4003815d011e02f403b83050f32077425d8671128e13940ac8037025e049c114802700ce024c04c85f30e3a24c427d8f00813319c40fc904d031e1dba03bc017011e02f400c8487178e1222038c0710706026400b804f00ee02e41d2830503ba1e6205cc0c100ee005c00c848700e202640ae806f09d6013c2b88519019a11e42ae8bd5192213a418280b8819b15ac5d092448183005c00c8487018201c203bc0170032121c038807701830d2c486848880ef005c01c809902ba01c403784eb0032121c0fc84bb0ce2251c27283730706013c3de85710182146403b84e30f320ea437a8c9110ba23442ab855d0e822e8433d847880ef0c5c98c905d289a332c385814d10fa443c3a78af3025e01dc1ee82b48183005c01c809902ba01c403784eb0032121c0fc8671128e13941c1804f28e60e941a883050f3213a40ac8037221e168409782291b45026600b8019090e01bc275804f0ae21e8c04b81d7017a0d2c23c81f7111d005e00c80d902ba033401c808f017a026406081fd002e1294079867101de251c069808117922f040c79473044e1402069c039011e02f404c80d902ba005c07980ef017619c406681fd0f7a1c7c223883523aa4d2410c80d3060a053407040f394c215945a640ef8f7a19c405d81ed084601e43fd871d11ee33aa00bc039011e02f43de8c91060a005c0778fe30ae9005e04c808f017a00e46488d1503fa001c00b8a6081df03640ae8099011e02f401c8007011a002c5a640d98182023c05e804f0ae2025c02a81d70696129468a40cd88a6033a043c5f30e3a2404242400b83fa1ef48d18c93010e345464888bd1186231406683510616439c479800a818301bc060801914fd030603780390132079c04a40bf8ce220e447b891317a61a5204cc6030132155c027806f0ae202f40008019094a06940f180ad0e9a252c08e911104a6133c05f80c702f60364a3982810a0102fe02b804e8173443c2c940998132013c18880bd19220c140ee4099809e533404c40b18dd61b8c4be4099813200e48d188c910ce006453a804f0ae202f468a959f069602a45ca4099811e02f468a8c9106160d2c05c408fa99a013e038800709ba0e0c0378aeb0ae2023c68a8c9101620d2c568804f10420264488905c811f001c00c9355003d01be003808f00de04b205cc09702b9023e00c808e80d301a4017408f80de533405e80b90072121c68a834b011e29840ff91051192219c49d8097060a057418581dd14e902e62b0806f048d023e30180b90ac201bc01c8007017a02fc060812d0a5a0574295855700de01540478a7a819b19c445e88c31192439c84088f310ce244c45b87830d2610a41c640c1817607fc338893d0046561c8ea8079117a00ac2d990e70772442a05cc03900de001c05c80bd03fe324492880bf002f441445e90e7118a19c48e3904d0f7a324c15f910b1226054c195832d05ee005c389830f21164ada058c039017a07fc88288bd21ce19c414591c7209a16cc6488305000e13742a782bf12260d5c05840b980de001c0968039017205742969139117a439c03785710032121c885823d06d600ba05cc06f017102fe00c84868173001c04b87a306da007a037c06f02ba315c05e806f02ba07e401c8563220a2324433809706964b12005c7bd0ce21e0c8ea85f70e260bdc313865711c21bc484a80b90496002c05f80f3052502e6148828f01820882058c67107765622054c24f005d021e2fa866d27dd01be2968603017a1c4430180bd010e14b438781f90072158c88288c910ce05fc05880b9258a0d2c0548571016207e401c8563220a232443380bd258a0d2c017823d060a230c47988bd21ce01bc25d86710f0617cc1c2823a81730c1405e947306960d440ee810b172902c60fc80390ac644144619081000e13747048821045601bc13c8ae8815305ec244896912d608145a6406f8ac600e43de871f011a1074037894d129e15d405b80b90012046499e809187de0692043c52d010e180c38880bc810f0c2c038c603017900e601c80bd000e5334053406f811a08b2034c21504261d4a01cc0710f820e0c03481fd000e029c04388c311924204433838d060a022c0ee806f1a2e02c40468038810f1f0403481fd0b0a02c42b2803880e3013c9288557011e) (ReplayFast.packedGroup 6 0x274c04f80a10c1a09ec235800d046a00f402b9049221e45ac000840900224e6434e812700e2017c7cf401380ae003c001800b046a1104028803d0b8a09ec026846b001a18842f983ef04d20004204801d002203ac0098a2d029a45ac18180ab05b5004e3cc808b004602ec33893e1036a155c223802b291e37e429f81df086a1fa474d85b90a9900466bd8edb1da201bca4781de801f0564005c2390007533400180d10646000e0018017060a085400790490476006401e801108d60fbc0058315218204c4463813d03e6004c0d4918310fa48848e0879f011204a457e90b504f6038a009c05b02b6008a005c003060a085402b800f221e08ec00c803d002211ac1f78127020600a4208841522fe06a40a083370026002c3a9805304b24c6407283a3072a02cc0bd8daf0afa4942008c00f003200f40018305002e08ec0199049042a011400883150ad21a741f2815b1d8a0b2c1638f431dde51cc3bb95a11511004610a9049008a08ec01d803d024e1ca4031810318a9003e92580028017443c78780ac8007000c109821500ae11ac037800b00323b6c0088569001e03b40b440118006002c8248edb08d6015c037823b07de09a400780dd09f601cc20880af01860192007cedf1dc6022431e8ed080170564001c019000211ac0058151029e08cc18b8215002e015c0078003005e02740104003842a0c5c119800b0006003c0a8827b009e0044463843d007100462358057042a0c5c119800b001a000c0f4800f042610441a5827b0026045413484b9024e17241f780ad010202cc22984611e1e0e1c078815f10ca195c40888e111d206443f18873076200b2007c00308d6469436e83d30fea000c06780151b2e04dc759400b800244649048233062e084c10a801700ae11ac00584110026003c00d91c10dda071496086c1223a0d1c5f0801105720434651401180ae11ac1a5827b0ed600447878054803708cc235801b00430ae4040835b0165006e2ad8024801f015c6b1846b001a08cc18b801707de003c4e68e750036008484d85030145004e009805c8043358c84c8467143a0d9438a85db088a1ec2008c057008e00fc13d809b0571002e119840500f200c43fa80170016228c9cc86d106f2172400891192412084c02b83ef09ea0204059802103860d6c430886510ba028442187fb074a044c17082dd05da019c08d80350302084402588b68063015c00b8317046601e4202846b001a0fbc134800f03d200c403f80a50b9200441f78081016600841d28715006e01044dd849913722fe43388caf0436039a03cc23300eb011c0564029851600a2004c0a900110016145800480730a2c01c407381620022036c28b04cd0196145864080c7087c0044061875e002202dc28b033901561458082809f28bc004404d821e0022024c8a10011011e94d8008808b25f400440438546002201fc633001100ee11280088067088c0044023802e1e6404580bb2b1219c49bf91d5004601e445e85b30056439c48980490bb601843f287ed212a237c95b83090bf90056202803f024e02b403d8d97002a0ac2012c777006613fc7cf8073004a19f405640378166126495f8040805b03dc6eb4029a66e104457240278a4214b423e401580fa01c2009c0c30159002e01983c8800b067c3018015000e002c59a85710032004c82e91192412033c1ea85a7249e0e243cb87a7000a1194064819a8027001c0058b35000202b400c83d508d23e82005c01700ca4fcc00b80650da2004c0038571001a006400f800920ba05644108239001610549fc80ad040e005c059870d06b60e9c648400b8da2005c01d80b3165e1c341ad83a7001500563018571001a001c1f780150972362400b806527e641740ac8e4b104208e40168f3f0b66006c01d870880373624780823305fe3a9474540158c06004c00381e10ae2003400c801f00120fbc00a83171db6006c26880930989005601380bb00520c1438f83ad00f20f0c4a0893f161e158c00a402983c2006a013c4d10a0e1c44270401ba6fe231405f4015817619c48d193e1057e22f42d985f521ce213c06a910a801300a4004834b0c0612c403a80990f7a0dbc1b38a65008e006a004c0290012013400b80750f7a12c400d801914ca0d5402340098c06025c01480cd001202542968099002e1b4c258807526fe2304483802716ae00542b881a9062e00bc12b821505760b0c8c140098052002400c804f016500260148099002a00245ab8317006e2dbc126812f20b900de04b831700520264066801500ea12c40fe8527027601e41e380b5131625e40ac4009812e00a404c8017019a01d425881fd12a6254417186f5061212545b4804316de149c065807901be0aa405b8009006d010e3a7872922e634d412b82150b5d00a605380cd00320e0c2e48571002e029c014830d012202f41d68c910a5a149c2ab80950086015402280ad00b62de404387e680b700a405380bd178e159c535405596ea2f1c5334043805229bc4ad895d00862df2022d24f07aa169c8b283c909e62f942084043927621943fd87bf01d2058449d88650ff620441ad87bf011a045c074402980b6004c2b887c1002e02e404a806300aa025c0eb8045069600a41a0804280c7004c3e0805b00c60d2c1b3836f003601140b18dfd0085018e0478063002e1f0418693c510ca)) (q (ReplayFast.packedGroup 3 0x4a9a400d800254da005c00127e500260008b1480072cbc000c1a5001656440058003001e005c02b8621046a11ac0178159221e0064220800102520024006888b0ad201b2006c0c70041002600b8003001618840068235000245ac0458799001e015c2e2846b02b204a44e990490426183400c84410be6010c334808505720024ac340018006002c11a8159020a00040ec92a28003000c005800f046a11ac0ac8105209201a409f805900010036001800b08d608d402b844107de00346bd40098006188423580090092018403985a30296009a006c00d1da201bc73e85bb0d49003e00780030016188400987770882) (q (ReplayFast.packedGroup 1 0xc119800d034a000403a84148007003c03b8007003200440ac8571002e002c6d7801300122434001400180020012009c00100d50046000801e801f) (ReplayFast.packedGroup 0 0x603001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34241 : (runProg 6 (evenMask 217) (s34241,get4 s34241 0) p34241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h40 h48 h68 h76 h82 h84 h88 h90 h102 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s34241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,Z7766,(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4802,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1834,Z5640,Z1834,Z1834⟩,⟨(R Z2673 u20 20),Z6995,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z244,Z3661,Z244,Z244⟩,⟨Z1112,(R Z5109 u90 90),Z1112,Z1112⟩,⟨(R (R Z2077 u102 102) u112 112),Z5845,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u127 Z2849 127),(R (R Z7310 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z5354 u102 102),Z1390,Z1390⟩,⟨(R Z2185 u108 108),(R (R Z6388 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z676,(R Z4480 u102 102),Z676,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5478 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u126 Z3227 126),(R Z7626 u108 108),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7803 u108 108),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),Z4836,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1896,(R Z5708 u102 102),Z1896,Z1896⟩,⟨(R u84 Z2693 84),(R Z7020 u40 40),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z284,Z3699,Z284,Z284⟩,⟨(R Z1179 u88 88),Z5141,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2115,Z6086,Z2115,Z2115⟩,⟨Z2897,(R (R (R Z7404 u24 24) u40 40) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R Z483 u12 12),Z3934,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1439 76),Z5379,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 Z2243 48),Z6448,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3093,(R (R Z7543 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z704,Z4548,Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5519 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6817 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z7650,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3557,Z7839,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1032,Z4886,Z1032,Z1032⟩,⟨Z1941,Z5745,Z1941,Z1941⟩,⟨(R u113 Z2739 113),(R (R Z7085 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3760,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5170,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2140,(R (R Z6238 u24 24) u88 88),Z2140,Z2140⟩,⟨(R u113 Z2946 113),(R (R (R Z7494 u24 24) u40 40) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4271,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,Z5410,Z1494,Z1494⟩,⟨(R Z2319 u47 47),(R Z6604 u40 40),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3124,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z721,Z4640,Z721,Z721⟩,⟨(R Z1761 u102 102),(R (R Z5542 u90 90) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2569 113),(R (R Z6875 u68 68) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7715 u40 40),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3616,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1071 u81 81),(R Z5088 u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2004,(R Z5794 u102 102),Z2004,Z2004⟩,⟨Z2792,Z7118,Z2792,Z2792⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3810,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1314 u18 18),(R Z5328 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2156,Z6344,Z2156,Z2156⟩,⟨Z2994,(R (R Z7510 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z619 15),Z4364,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1525 u62 62),Z5447,(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u48 Z2359 48),(R Z6684 u108 108),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u126 Z3211 126),Z7604,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z748 79),Z4758,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R Z5575 u90 90),Z1808,Z1808⟩,⟨(R u113 Z2622 113),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3335,Z7745,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3420,Z7772,(R u1 Z7 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4811,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1850,Z5653,Z1850,Z1850⟩,⟨Z2681,Z6999,Z2681,Z2681⟩⟩,⟨⟨Z258,Z3668,Z258,Z258⟩,⟨(R Z1126 u88 88),Z5116,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2081 u112 112),Z5914,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2859,(R (R Z7314 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,Z5363,Z1398,Z1398⟩,⟨Z2191,(R (R Z6393 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z688,Z4508,Z688,Z688⟩,⟨Z1629,Z5489,Z1629,Z1629⟩,⟨(R u49 Z2509 49),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3233 63),Z7634,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z7812,Z35⟩,⟨(R u84 Z951 84),Z4852,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1913,(R Z5717 u102 102),Z1913,Z1913⟩,⟨(R u49 Z2706 49),(R Z7027 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z294,Z3718,Z294,Z294⟩,⟨Z1238,Z5146,Z1238,Z1238⟩,⟨Z2122,(R (R Z6116 u24 24) u88 88),Z2122,Z2122⟩,⟨(R Z2907 u88 88),(R (R Z7409 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z492,Z4040,Z492,Z492⟩,⟨Z1454,(R Z5384 u102 102),Z1454,Z1454⟩,⟨Z2250,Z6540,Z2250,Z2250⟩,⟨Z3097,(R (R (R (R Z7547 u24 24) u40 40) u88 88) u108 108),Z3097,Z3097⟩⟩,⟨⟨Z708,Z4584,Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5525 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),(R Z6830 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z7688,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,(R Z7845 u108 108),(R u1 Z91 1)⟩,⟨Z1046,(R Z5074 u90 90),Z1046,Z1046⟩,⟨(R Z1945 u40 40),(R Z5756 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2750,(R (R Z7089 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3764,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1291,Z5176,Z1291,Z1291⟩,⟨Z2144,Z6280,Z2144,Z2144⟩,⟨(R u113 Z2955 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4292,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z5420 u90 90),Z1499,Z1499⟩,⟨Z2338,Z6616,Z2338,Z2338⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7563 u24 24) u88 88),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4664,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1770,(R (R Z5551 u90 90) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2573 113),Z6898,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3295 127),(R Z7726 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,(R Z5093 u102 102),Z1076,Z1076⟩,⟨Z2010,(R Z5800 u102 102),Z2010,Z2010⟩,⟨Z2806,(R Z7132 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z394,Z3816,Z394,Z394⟩,⟨Z1350,(R Z5332 u90 90),Z1350,Z1350⟩,⟨Z2167,(R (R Z6358 u24 24) u88 88),Z2167,Z2167⟩,⟨Z3005,(R (R Z7514 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4385 u90 90) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u126 Z1536 126),Z5454,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2373 u62 62),Z6712,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u126 Z3215 126),Z7609,(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z752 79),Z4784,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,(R Z5599 u102 102),Z1814,Z1814⟩,⟨(R u113 Z2633 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3353,(R Z7752 u40 40),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,(R Z7788 u108 108),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4816 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5661,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2685,Z7007,Z2685,Z2685⟩⟩,⟨⟨Z267,Z3677,Z267,Z267⟩,⟨(R Z1153 u24 24),Z5127,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,(R Z5992 u68 68),Z2095,Z2095⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7318 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1425 84),Z5367,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2214 u47 47),(R (R Z6400 u24 24) u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3079,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z692,(R Z4520 u102 102),Z692,Z692⟩,⟨(R Z1654 u88 88),Z5500,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2517 49),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3241 63),(R Z7638 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3528,(R (R Z7824 u40 40) u108 108),(R u1 Z40 1)⟩,⟨(R Z969 u81 81),Z4866,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1922 u102 102),(R Z5722 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2717 49),Z7032,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3733,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1259,Z5155,Z1259,Z1259⟩,⟨Z2131,Z6140,Z2131,Z2131⟩,⟨(R Z2911 u88 88),Z7450,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4156 u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1465,Z5394,Z1465,Z1465⟩,⟨(R Z2266 u12 12),Z6564,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3110,(R (R (R Z7551 u24 24) u40 40) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z713,(R Z4596 u102 102),Z713,Z713⟩,⟨Z1734,(R Z5532 u90 90),Z1734,Z1734⟩,⟨Z2541,(R Z6844 u68 68),Z2541,Z2541⟩,⟨(R u127 Z3262 127),Z7693,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7852,(R u65 Z127 65)⟩,⟨Z1052,Z5078,Z1052,Z1052⟩,⟨(R Z1950 u40 40),Z5769,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2765,(R (R Z7093 u24 24) u88 88),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z343 79),Z3771,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1298,(R Z5313 u90 90),Z1298,Z1298⟩,⟨Z2148,(R (R Z6296 u24 24) u88 88),Z2148,Z2148⟩,⟨Z2965,(R (R Z7502 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z603 76),Z4325,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1503,(R Z5425 u90 90),Z1503,Z1503⟩,⟨Z2344,(R (R Z6636 u40 40) u108 108),Z2344,Z2344⟩,⟨(R u127 Z3162 127),Z7567,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4688,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1788,(R (R Z5556 u90 90) u102 102),Z1788,Z1788⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6946 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3318,Z7733,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3637,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,Z5099,Z1096,Z1096⟩,⟨Z2025,(R Z5809 u102 102),Z2025,Z2025⟩,⟨(R u63 Z2815 63),(R Z7158 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3828,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,(R Z5337 u90 90),Z1364,Z1364⟩,⟨Z2171,(R (R Z6370 u24 24) u88 88),Z2171,Z2171⟩,⟨(R u63 Z3019 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4396 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1547 u90 90),Z5461,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u126 Z2393 126),(R Z6745 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 Z3219 126),(R Z7614 u40 40),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u79 Z757 79),Z4789,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1820,Z5606,Z1820,Z1820⟩,⟨Z2645,Z6978,Z2645,Z2645⟩,⟨Z3375,Z7758,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R (R Z7798 u40 40) u108 108),(R u65 Z23 65)⟩,⟨Z917,(R Z4821 u90 90),Z917,Z917⟩,⟨Z1873,(R Z5674 u102 102),Z1873,Z1873⟩,⟨(R u84 Z2689 84),Z7012,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨Z273,Z3684,Z273,Z273⟩,⟨Z1171,Z5135,Z1171,Z1171⟩,⟨Z2108,(R Z6028 u68 68),Z2108,Z2108⟩,⟨Z2886,(R (R Z7400 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z466,Z3882,Z466,Z466⟩,⟨(R u84 Z1429 84),Z5374,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2237 u108 108),Z6428,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R (R Z7538 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z696,Z4528,Z696,Z696⟩,⟨Z1659,(R Z5511 u90 90),Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R Z6812 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z7642,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3542,(R Z7833 u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R Z4874 u102 102),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1931,Z5733,Z1931,Z1931⟩,⟨(R u113 Z2731 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3746,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1277,(R Z5160 u102 102),Z1277,Z1277⟩,⟨Z2136,Z6156,Z2136,Z2136⟩,⟨(R u49 Z2929 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z530 15),Z4168,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1478,Z5401,Z1478,Z1478⟩,⟨Z2304,(R Z6584 u108 108),Z2304,Z2304⟩,⟨(R Z3120 u108 108),(R (R Z7555 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z717,(R Z4613 u102 102),Z717,Z717⟩,⟨Z1752,(R Z5536 u90 90),Z1752,Z1752⟩,⟨(R u49 Z2546 49),(R (R (R Z6864 u40 40) u68 68) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7702,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3602,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1059,Z5082,Z1059,Z1059⟩,⟨(R (R Z1998 u40 40) u47 47),Z5777,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u126 Z2781 126),(R Z7102 u108 108),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨Z353,Z3794,Z353,Z353⟩,⟨Z1307,(R Z5318 u102 102),Z1307,Z1307⟩,⟨Z2152,Z6320,Z2152,Z2152⟩,⟨Z2989,(R (R Z7506 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4344,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1511,Z5436,Z1511,Z1511⟩,⟨(R u48 Z2349 48),Z6668,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3166 127),Z7597,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4752,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1798,(R Z5567 u90 90),Z1798,Z1798⟩,⟨(R u49 Z2597 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3325,(R Z7741 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3644,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5104 u90 90),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2062,Z5838,Z2062,Z2062⟩,⟨(R u127 Z2840 127),Z7167,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,(R Z5343 u102 102),Z1371,Z1371⟩,⟨Z2181,(R (R Z6380 u24 24) u88 88),Z2181,Z2181⟩,⟨(R u63 Z3037 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4432,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5473 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u126 Z3223 126),Z7620,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4796,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1827,(R Z5623 u102 102),Z1827,Z1827⟩,⟨Z2664,Z6986,Z2664,Z2664⟩,⟨Z3395,(R Z7762 u108 108),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,Z7767,(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z4804 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1838,Z5641,Z1838,Z1838⟩,⟨Z2678,(R Z6996 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z247,Z3663,Z247,Z247⟩,⟨(R u82 Z1119 82),(R Z5110 u90 90),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R Z2078 u102 102) u112 112),Z5850,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u127 Z2850 127),(R (R Z7311 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3849,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z5356,Z1392,Z1392⟩,⟨(R Z2186 u108 108),(R (R Z6389 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z677,Z4488,Z677,Z677⟩,⟨Z1606,(R Z5479 u102 102),Z1606,Z1606⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u126 Z3228 126),Z7627,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,Z7804,(R u65 Z30 65)⟩,⟨(R u84 Z948 84),Z4838,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1897,Z5710,Z1897,Z1897⟩,⟨Z2694,Z7024,Z2694,Z2694⟩⟩,⟨⟨Z285,Z3703,Z285,Z285⟩,⟨(R Z1180 u88 88),Z5142,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2116,Z6108,Z2116,Z2116⟩,⟨Z2899,(R (R (R Z7406 u24 24) u88 88) u108 108),Z2899,Z2899⟩⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5380,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2245,Z6492,Z2245,Z2245⟩,⟨Z3094,(R (R Z7544 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨Z705,(R Z4556 u102 102),Z705,Z705⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5521 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6819 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z7665,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7842,Z88⟩,⟨Z1037,Z4887,Z1037,Z1037⟩,⟨Z1942,Z5750,Z1942,Z1942⟩,⟨(R u113 Z2743 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5172,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2141,Z6256,Z2141,Z2141⟩,⟨(R u113 Z2947 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4272,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,Z5415,Z1495,Z1495⟩,⟨Z2326,Z6608,Z2326,Z2326⟩,⟨(R u63 Z3137 63),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z722,Z4644,Z722,Z722⟩,⟨Z1762,(R Z5544 u90 90),Z1762,Z1762⟩,⟨(R u113 Z2570 113),(R Z6878 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7717 u40 40),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3617,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1072 u81 81),Z5090,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2006,(R Z5796 u102 102),Z2006,Z2006⟩,⟨(R u126 Z2794 126),(R Z7123 u108 108),(R u126 Z2794 126),(R u126 Z2794 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3811,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,(R Z5329 u90 90),Z1341,Z1341⟩,⟨Z2158,Z6348,Z2158,Z2158⟩,⟨(R u126 Z2997 126),(R (R Z7511 u24 24) u88 88),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4376 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u126 Z1530 126),Z5449,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u48 Z2361 48),(R Z6688 u108 108),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u126 Z3212 126),(R Z7605 u40 40),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4759 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1810,(R Z5579 u90 90),Z1810,Z1810⟩,⟨(R u113 Z2623 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3341,Z7746,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3451,Z7774,(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R Z4813 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1856,(R Z5654 u102 102),Z1856,Z1856⟩,⟨(R u84 Z2682 84),Z7001,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z261,Z3671,Z261,Z261⟩,⟨Z1129,(R Z5118 u102 102),Z1129,Z1129⟩,⟨(R (R Z2082 u102 102) u112 112),Z5950,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2860,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5364 u102 102),Z1401,Z1401⟩,⟨Z2197,(R (R Z6394 u24 24) u88 88),Z2197,Z2197⟩,⟨(R u127 Z3063 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z689,Z4516,Z689,Z689⟩,⟨(R Z1630 u24 24),Z5491,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3234 63),Z7635,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,Z7813,(R u1 Z36 1)⟩,⟨(R u84 Z952 84),Z4857,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1918 u102 102),(R Z5718 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2707 49),(R Z7028 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3719,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1241,(R Z5148 u102 102),Z1241,Z1241⟩,⟨Z2125,Z6120,Z2125,Z2125⟩,⟨(R Z2908 u88 88),(R (R Z7410 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u76 Z496 76),Z4044,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1455,(R Z5385 u102 102),Z1455,Z1455⟩,⟨(R u48 Z2253 48),Z6548,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3099,(R (R (R Z7548 u24 24) u40 40) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z709,(R Z4592 u102 102),Z709,Z709⟩,⟨Z1712,(R Z5526 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2535 113),(R (R Z6834 u68 68) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),Z7689,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3586,(R Z7847 u108 108),(R u1 Z92 1)⟩,⟨Z1048,Z5075,Z1048,Z1048⟩,⟨(R Z1946 u40 40),(R Z5759 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2753,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1292,Z5178,Z1292,Z1292⟩,⟨Z2145,Z6288,Z2145,Z2145⟩,⟨(R u113 Z2956 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4304,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R Z5421 u90 90),Z1500,Z1500⟩,⟨Z2339,Z6624,Z2339,Z2339⟩,⟨(R u127 (R u126 Z3152 126) 127),(R (R Z7564 u24 24) u88 88),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4668,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,(R (R Z5552 u90 90) u102 102),Z1783,Z1783⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6918 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 Z3297 127),Z7727,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1084,Z5094,Z1084,Z1084⟩,⟨Z2015,(R Z5802 u102 102),Z2015,Z2015⟩,⟨(R u63 Z2808 63),Z7133,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3817,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1351,(R Z5333 u90 90),Z1351,Z1351⟩,⟨Z2168,(R (R Z6360 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u126 Z3008 126),(R (R (R Z7515 u24 24) u40 40) u88 88),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4387 u90 90) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u126 Z1541 126),(R Z5455 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u126 Z3216 126),Z7611,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4785 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,Z5601,Z1815,Z1815⟩,⟨(R u113 Z2634 113),Z6959,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3357,(R Z7754 u108 108),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,Z7791,(R u65 Z19 65)⟩,⟨(R u84 (R u82 Z902 82) 84),(R (R Z4817 u90 90) u102 102),(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5663 u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u84 Z2686 84),(R Z7009 u40 40),(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨Z270,Z3680,Z270,Z270⟩,⟨(R Z1154 u24 24),Z5128,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,(R Z6000 u68 68),Z2096,Z2096⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7319 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z455,Z3875,Z455,Z455⟩,⟨(R u76 Z1426 76),Z5370,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2229,Z6406,Z2229,Z2229⟩,⟨Z3080,(R (R Z7535 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z693,Z4524,Z693,Z693⟩,⟨Z1655,Z5506,Z1655,Z1655⟩,⟨(R u49 Z2518 49),(R Z6809 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7639,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R Z7827 u40 40),(R u1 Z42 1)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z4869 u102 102),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1923,(R Z5723 u102 102),Z1923,Z1923⟩,⟨(R u49 Z2718 49),Z7033,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3735,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1260,(R Z5157 u102 102),Z1260,Z1260⟩,⟨Z2133,(R Z6144 u40 40),Z2133,Z2133⟩,⟨Z2912,Z7464,Z2912,Z2912⟩⟩,⟨⟨Z512,Z4161,Z512,Z512⟩,⟨Z1468,Z5395,Z1468,Z1468⟩,⟨Z2295,Z6568,Z2295,Z2295⟩,⟨Z3112,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z714,(R Z4600 u102 102),Z714,Z714⟩,⟨Z1735,(R (R Z5533 u90 90) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2542 49),(R (R Z6851 u68 68) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z7694,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1053,(R Z5079 u102 102),Z1053,Z1053⟩,⟨Z1977,Z5771,Z1977,Z1977⟩,⟨Z2769,(R (R Z7094 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z344 79),Z3773,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1300,Z5315,Z1300,Z1300⟩,⟨Z2149,Z6300,Z2149,Z2149⟩,⟨Z2981,(R (R Z7503 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4327,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1505,(R Z5428 u90 90),Z1505,Z1505⟩,⟨Z2345,(R Z6638 u40 40),Z2345,Z2345⟩,⟨(R u127 Z3163 127),(R Z7571 u40 40),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4700,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1789,(R (R Z5557 u90 90) u102 102),Z1789,Z1789⟩,⟨Z2594,(R (R Z6947 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3320,(R Z7736 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z5100,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2027,(R Z5814 u102 102),Z2027,Z2027⟩,⟨(R u63 Z2826 63),Z7159,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3829,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1366,(R Z5338 u90 90),Z1366,Z1366⟩,⟨Z2172,(R (R Z6372 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u63 Z3024 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4400 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5462,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R (R Z6765 u24 24) u68 68) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u126 Z3220 126),(R Z7615 u40 40),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z758,(R Z4790 u102 102),Z758,Z758⟩,⟨Z1821,Z5610,Z1821,Z1821⟩,⟨Z2647,Z6980,Z2647,Z2647⟩,⟨Z3378,(R Z7759 u108 108),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R Z7799 u40 40),(R u65 Z24 65)⟩,⟨Z934,(R Z4823 u90 90),Z934,Z934⟩,⟨Z1880,(R Z5675 u102 102),Z1880,Z1880⟩,⟨Z2690,Z7014,Z2690,Z2690⟩⟩,⟨⟨Z275,Z3686,Z275,Z275⟩,⟨Z1174,Z5136,Z1174,Z1174⟩,⟨Z2110,(R (R Z6045 u24 24) u88 88),Z2110,Z2110⟩,⟨Z2888,(R (R Z7401 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z476,Z3885,Z476,Z476⟩,⟨(R u76 Z1430 76),Z5375,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2238 u108 108),(R Z6432 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3088,(R (R (R Z7539 u24 24) u40 40) u88 88),Z3088,Z3088⟩⟩,⟨⟨Z697,Z4532,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5512 u90 90) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2525 113),(R (R Z6813 u68 68) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z7643,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3543,(R Z7835 u108 108),(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u88 88),Z4876,(R (R u84 (R Z1021 u68 68) 84) u88 88),(R (R u84 (R Z1021 u68 68) 84) u88 88)⟩,⟨Z1932,Z5735,Z1932,Z1932⟩,⟨(R u113 Z2732 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,(R Z5162 u102 102),Z1280,Z1280⟩,⟨Z2137,Z6164,Z2137,Z2137⟩,⟨(R u49 Z2932 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4180,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,Z5405,Z1479,Z1479⟩,⟨(R Z2316 u47 47),Z6588,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3121 u108 108),(R (R Z7556 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z718,(R Z4615 u102 102),Z718,Z718⟩,⟨Z1753,(R Z5537 u90 90),Z1753,Z1753⟩,⟨(R u49 Z2547 49),(R (R Z6866 u40 40) u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z7706,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z154,Z3613,Z154,Z154⟩,⟨Z1063,Z5083,Z1063,Z1063⟩,⟨(R (R Z1999 u40 40) u47 47),Z5781,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2783,Z7103,Z2783,Z2783⟩⟩,⟨⟨Z354,Z3795,Z354,Z354⟩,⟨(R Z1309 u18 18),Z5320,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2153,Z6328,Z2153,Z2153⟩,⟨(R Z2990 u62 62),(R (R (R Z7507 u24 24) u88 88) u108 108),(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4345,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1512,Z5443,Z1512,Z1512⟩,⟨(R u48 Z2350 48),Z6672,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u126 Z3208 126),(R Z7600 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z745 79),Z4753,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R Z5569 u90 90),Z1799,Z1799⟩,⟨(R u49 Z2598 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3326,Z7742,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3647,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z1107 82),(R Z5105 u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2063,Z5840,Z2063,Z2063⟩,⟨(R u127 Z2841 127),(R (R Z7307 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3842,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z5349,Z1382,Z1382⟩,⟨Z2182,(R (R (R Z6382 u24 24) u88 88) u108 108),Z2182,Z2182⟩,⟨(R u127 Z3045 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4444,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5474 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 Z2466 48),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u126 Z3224 126),Z7622,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u15 Z766 15),Z4797,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1828,Z5633,Z1828,Z1828⟩,⟨(R Z2670 u20 20),Z6992,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3397,Z7763,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,Z7768,(R u1 Z5 1)⟩,⟨(R u79 Z787 79),Z4806,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1845,Z5645,Z1845,Z1845⟩,⟨Z2679,Z6997,Z2679,Z2679⟩⟩,⟨⟨Z249,Z3665,Z249,Z249⟩,⟨(R u82 Z1120 82),(R Z5112 u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R Z2079 u102 102),Z5855,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z7312 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5360,Z1394,Z1394⟩,⟨(R Z2188 u108 108),(R (R Z6390 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z678,Z4492,Z678,Z678⟩,⟨(R Z1627 u24 24),Z5481,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R (R (R Z6799 u24 24) u40 40) u68 68) u88 88),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u126 Z3229 126),Z7629,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,Z7806,(R u65 Z32 65)⟩,⟨(R u84 Z949 84),Z4842,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1911,Z5711,Z1911,Z1911⟩,⟨Z2700,Z7025,Z2700,Z2700⟩⟩,⟨⟨Z287,Z3706,Z287,Z287⟩,⟨Z1235,Z5143,Z1235,Z1235⟩,⟨Z2119,Z6112,Z2119,Z2119⟩,⟨Z2902,(R (R Z7407 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨(R u76 Z486 76),(R Z4016 u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1447,(R Z5382 u102 102),Z1447,Z1447⟩,⟨(R u48 Z2247 48),(R Z6516 u108 108),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3095,(R (R Z7545 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z706,Z4564,Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5522 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6820 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R Z7672 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R Z7843 u108 108),(R u1 Z89 1)⟩,⟨Z1044,Z4892,Z1044,Z1044⟩,⟨Z1943,(R Z5754 u102 102),Z1943,Z1943⟩,⟨(R u113 Z2744 113),(R (R Z7087 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1287 u81 81),Z5173,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2142,Z6260,Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4280 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R Z5418 u90 90),Z1496,Z1496⟩,⟨Z2327,(R Z6612 u108 108),Z2327,Z2327⟩,⟨(R u63 Z3138 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z723,Z4652,Z723,Z723⟩,⟨(R Z1763 u102 102),(R Z5545 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6882 u68 68),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7723 u108 108),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3618,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1074 u81 81),Z5091,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2007,(R Z5797 u102 102),Z2007,Z2007⟩,⟨(R u126 Z2797 126),Z7127,(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3813,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1343,(R Z5330 u90 90),Z1343,Z1343⟩,⟨Z2159,(R (R Z6350 u24 24) u88 88),Z2159,Z2159⟩,⟨(R u126 Z3002 126),(R (R Z7512 u24 24) u88 88),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4380 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1534,Z5451,Z1534,Z1534⟩,⟨(R u48 Z2363 48),Z6696,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u126 Z3213 126),(R Z7607 u108 108),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z750 79),Z4761,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,(R Z5584 u90 90),Z1812,Z1812⟩,⟨(R u113 Z2624 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3351,(R (R Z7749 u40 40) u108 108),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3452,(R (R Z7777 u40 40) u108 108),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4814 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5656,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u84 Z2683 84),(R Z7002 u40 40),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z262,Z3672,Z262,Z262⟩,⟨Z1141,Z5120,Z1141,Z1141⟩,⟨Z2083,(R Z5960 u68 68),Z2083,Z2083⟩,⟨Z2870,(R (R Z7316 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1407,Z5365,Z1407,Z1407⟩,⟨Z2198,(R (R Z6396 u24 24) u88 88),Z2198,Z2198⟩,⟨Z3068,(R (R (R Z7532 u24 24) u40 40) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z690,(R Z4517 u102 102),Z690,Z690⟩,⟨(R Z1631 u24 24),Z5492,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2514 49),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),(R Z7636 u40 40),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,Z7815,(R u1 Z37 1)⟩,⟨(R u84 Z953 84),(R Z4859 u102 102),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1919 u102 102),(R Z5719 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2712 49),(R Z7029 u108 108),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3725,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1242,Z5150,Z1242,Z1242⟩,⟨Z2128,Z6132,Z2128,Z2128⟩,⟨(R Z2909 u88 88),(R Z7418 u108 108),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u76 Z498 76),Z4148,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1456,(R Z5387 u102 102),Z1456,Z1456⟩,⟨(R u48 Z2254 48),(R Z6552 u108 108),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3101,(R (R (R Z7549 u24 24) u40 40) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z710,(R Z4593 u102 102),Z710,Z710⟩,⟨Z1723,(R Z5529 u90 90),Z1723,Z1723⟩,⟨(R u113 Z2537 113),(R Z6836 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3260 127),Z7691,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3587,(R Z7848 u108 108),(R u1 Z104 1)⟩,⟨Z1049,Z5076,Z1049,Z1049⟩,⟨(R Z1947 u40 40),Z5766,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2757,(R (R Z7091 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u79 Z340 79),Z3767,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,Z5181,Z1294,Z1294⟩,⟨Z2146,Z6292,Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4313 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R (R Z5422 u90 90) u102 102),Z1501,Z1501⟩,⟨Z2342,Z6628,Z2342,Z2342⟩,⟨(R u127 (R u126 Z3153 126) 127),(R (R Z7565 u24 24) u88 88),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4676,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1786,(R (R Z5553 u90 90) u102 102),Z1786,Z1786⟩,⟨(R u113 Z2575 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3299 127),Z7728,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3633,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1085,Z5095,Z1085,Z1085⟩,⟨Z2022,(R Z5804 u102 102),Z2022,Z2022⟩,⟨(R u63 Z2811 63),Z7136,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z401 u68 68),Z3823,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1355,(R Z5334 u90 90),Z1355,Z1355⟩,⟨Z2169,(R (R Z6362 u24 24) u88 88),Z2169,Z2169⟩,⟨(R Z3015 u90 90),(R (R Z7516 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4393 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u126 Z1542 126),Z5457,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2381,(R Z6728 u68 68),Z2381,Z2381⟩,⟨(R u126 Z3217 126),(R Z7612 u40 40),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z754 79),Z4786,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,Z5602,Z1817,Z1817⟩,⟨(R u113 Z2635 113),Z6972,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3359,Z7755,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,Z7795,(R u65 Z20 65)⟩,⟨(R u84 (R u82 Z903 82) 84),(R Z4819 u90 90),(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5665,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2687,Z7010,Z2687,Z2687⟩⟩,⟨⟨Z271,Z3682,Z271,Z271⟩,⟨Z1167,(R Z5129 u102 102),Z1167,Z1167⟩,⟨Z2105,(R (R Z6012 u68 68) u108 108),Z2105,Z2105⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7355 u40 40),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,⟨Z1427,Z5371,Z1427,Z1427⟩,⟨Z2235,Z6412,Z2235,Z2235⟩,⟨Z3085,(R (R Z7536 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z694,Z4525,Z694,Z694⟩,⟨(R Z1656 u88 88),(R Z5509 u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2521 49),(R Z6810 u68 68),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3248 127),Z7640,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3536,(R Z7828 u40 40),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z4870 u102 102),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1929,Z5725,Z1929,Z1929⟩,⟨(R u49 Z2719 49),Z7034,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3738,Z300,Z300⟩,⟨Z1273,(R Z5158 u102 102),Z1273,Z1273⟩,⟨Z2134,Z6148,Z2134,Z2134⟩,⟨(R u49 Z2920 49),(R Z7479 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z524 15),Z4163,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,Z5397,Z1470,Z1470⟩,⟨Z2300,Z6572,Z2300,Z2300⟩,⟨(R Z3118 u108 108),(R (R Z7553 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z715,(R Z4604 u102 102),Z715,Z715⟩,⟨Z1736,(R Z5534 u90 90),Z1736,Z1736⟩,⟨(R u49 Z2543 49),(R Z6853 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z7696,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1057,Z5080,Z1057,Z1057⟩,⟨Z1989,Z5772,Z1989,Z1989⟩,⟨Z2776,(R Z7100 u40 40),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z346 79),Z3774,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1301,Z5316,Z1301,Z1301⟩,⟨Z2150,Z6312,Z2150,Z2150⟩,⟨(R Z2986 u62 62),(R (R Z7504 u24 24) u88 88),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4328,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1506,(R Z5429 u90 90),Z1506,Z1506⟩,⟨Z2347,(R Z6656 u108 108),Z2347,Z2347⟩,⟨(R u127 Z3164 127),(R Z7581 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4704,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R Z5564 u90 90),Z1796,Z1796⟩,⟨(R u49 Z2595 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3322,Z7737,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z5102 u90 90),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2028,Z5820,Z2028,Z2028⟩,⟨(R u127 Z2834 127),Z7162,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3830,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1367,Z5341,Z1367,Z1367⟩,⟨Z2179,(R (R (R Z6373 u24 24) u40 40) u88 88),Z2179,Z2179⟩,⟨(R u63 Z3025 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4416 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5464 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u126 Z3221 126),(R Z7617 u40 40),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u15 Z760 15),Z4791,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1822,Z5615,Z1822,Z1822⟩,⟨Z2652,Z6983,Z2652,Z2652⟩,⟨Z3380,(R Z7760 u108 108),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7800 u40 40),(R u65 Z25 65)⟩,⟨(R Z938 u20 20),(R Z4824 u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1885,(R Z5678 u102 102),Z1885,Z1885⟩,⟨(R u84 Z2691 84),(R Z7018 u40 40),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z276,Z3688,Z276,Z276⟩,⟨(R Z1176 u88 88),Z5138,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2112,(R (R Z6046 u24 24) u88 88),Z2112,Z2112⟩,⟨Z2891,(R (R Z7402 u24 24) u88 88),Z2891,Z2891⟩⟩,⟨⟨Z478,Z3886,Z478,Z478⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5376,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2240 u108 108),Z6436,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3091,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3091,Z3091⟩⟩,⟨⟨Z702,Z4536,Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5514 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6814 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z7644,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3553,(R Z7836 u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1023,Z4883,Z1023,Z1023⟩,⟨Z1933,Z5736,Z1933,Z1933⟩,⟨(R u113 Z2733 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3758,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5163 u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2138,Z6168,Z2138,Z2138⟩,⟨(R u113 Z2940 113),(R (R Z7492 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4184,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1480,Z5406,Z1480,Z1480⟩,⟨(R Z2317 u47 47),Z6596,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3122 u108 108),(R (R (R Z7557 u24 24) u88 88) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z719,(R Z4616 u102 102),Z719,Z719⟩,⟨(R Z1759 u102 102),(R Z5539 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2549 49),(R Z6871 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7708,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3614,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1064,Z5085,Z1064,Z1064⟩,⟨(R (R Z2001 u40 40) u47 47),Z5786,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u126 Z2788 126),Z7104,(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨Z364,Z3799,Z364,Z364⟩,⟨(R Z1310 u18 18),Z5325,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2154,(R Z6332 u108 108),Z2154,Z2154⟩,⟨(R Z2991 u62 62),(R (R Z7508 u24 24) u88 88),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z4347,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1514,Z5444,Z1514,Z1514⟩,⟨(R u48 Z2352 48),(R Z6676 u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u126 Z3209 126),Z7601,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4754 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1800,(R Z5570 u90 90),Z1800,Z1800⟩,⟨(R u49 Z2610 49),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R Z7743 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3649,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z1108 82),(R (R Z5106 u90 90) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2066,Z5841,Z2066,Z2066⟩,⟨(R u127 Z2846 127),(R (R Z7308 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3843,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,Z5350,Z1388,Z1388⟩,⟨(R Z2183 u108 108),(R (R (R Z6384 u24 24) u88 88) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3049 127),(R (R (R Z7524 u24 24) u40 40) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z669,Z4448,Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5475 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u48 Z2467 48),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u126 Z3225 126),(R Z7623 u108 108),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4799 u90 90),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1832,Z5635,Z1832,Z1832⟩,⟨(R Z2671 u20 20),Z6993,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3399,Z7764,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R Z7771 u108 108),(R u1 Z6 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4810,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1847,Z5650,Z1847,Z1847⟩,⟨(R u84 Z2680 84),Z6998,(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨Z250,Z3666,Z250,Z250⟩,⟨(R u82 Z1121 82),(R Z5113 u90 90),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z2080 u102 102) u112 112),Z5860,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2855,(R (R (R Z7313 u24 24) u40 40) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5361,Z1395,Z1395⟩,⟨Z2189,(R (R Z6392 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z682,Z4504,Z682,Z682⟩,⟨(R Z1628 u24 24),Z5488,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u63 Z3232 63),Z7633,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3519,(R Z7808 u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨(R u84 Z950 84),(R Z4850 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1912,Z5715,Z1912,Z1912⟩,⟨(R u49 Z2705 49),Z7026,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z290,Z3710,Z290,Z290⟩,⟨Z1236,Z5145,Z1236,Z1236⟩,⟨Z2121,(R (R Z6114 u24 24) u88 88),Z2121,Z2121⟩,⟨Z2906,(R (R Z7408 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u76 Z489 76),Z4024,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1452,(R Z5383 u102 102),Z1452,Z1452⟩,⟨(R u48 Z2248 48),Z6536,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3096,(R (R (R Z7546 u24 24) u40 40) u88 88),Z3096,Z3096⟩⟩,⟨⟨Z707,Z4568,Z707,Z707⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5523 u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2532 113),(R Z6829 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z7683,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3579,(R Z7844 u108 108),(R u1 Z90 1)⟩,⟨Z1045,Z5073,Z1045,Z1045⟩,⟨Z1944,(R Z5755 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2745 113),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1289,Z5175,Z1289,Z1289⟩,⟨Z2143,(R Z6276 u108 108),Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4288,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R Z5419 u90 90),Z1497,Z1497⟩,⟨Z2330,Z6614,Z2330,Z2330⟩,⟨(R u63 Z3140 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4656,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z5549 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2572 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7724 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩⟩,⟨⟨⟨Z194,Z3619,Z194,Z194⟩,⟨(R Z1075 u81 81),Z5092,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2009,(R Z5799 u102 102),Z2009,Z2009⟩,⟨(R Z2802 u102 102),Z7131,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z383,Z3814,Z383,Z383⟩,⟨Z1349,(R (R Z5331 u90 90) u102 102),Z1349,Z1349⟩,⟨Z2162,(R (R Z6354 u24 24) u88 88),Z2162,Z2162⟩,⟨(R u126 Z3003 126),(R (R Z7513 u24 24) u88 88),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4384 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u126 Z1535 126),Z5452,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2366,Z6700,Z2366,Z2366⟩,⟨(R u126 Z3214 126),Z7608,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 Z751 79),Z4766,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,Z5598,Z1813,Z1813⟩,⟨(R u113 Z2632 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3352,(R Z7750 u40 40),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3455,Z7784,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4815 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1867 u68 68),Z5660,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2684,Z7006,Z2684,Z2684⟩⟩,⟨⟨Z263,Z3675,Z263,Z263⟩,⟨(R Z1151 u24 24),Z5125,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2084,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2084,Z2084⟩,⟨(R Z2880 u40 40),(R (R Z7317 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5366,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R Z2212 u47 47),(R (R Z6398 u24 24) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3071,(R (R Z7533 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z691,(R Z4519 u102 102),Z691,Z691⟩,⟨(R Z1653 u88 88),Z5496,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2515 49),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),Z7637,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3525,(R Z7820 u40 40),(R u1 Z39 1)⟩,⟨Z962,Z4861,Z962,Z962⟩,⟨(R Z1920 u102 102),(R Z5720 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2713 49),Z7031,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3729,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1254,Z5151,Z1254,Z1254⟩,⟨Z2130,Z6136,Z2130,Z2130⟩,⟨(R Z2910 u88 88),Z7445,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u76 Z500 76),Z4152,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1464,(R Z5388 u102 102),Z1464,Z1464⟩,⟨(R u48 Z2259 48),Z6556,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,(R (R (R Z7550 u24 24) u40 40) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z712,(R Z4595 u102 102),Z712,Z712⟩,⟨Z1733,(R Z5530 u90 90),Z1733,Z1733⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6843 u68 68) u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3261 127),(R Z7692 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7850,(R u65 Z126 65)⟩,⟨Z1051,Z5077,Z1051,Z1051⟩,⟨(R Z1948 u40 40),Z5768,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2763,(R (R Z7092 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u79 Z341 79),Z3769,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,Z5185,Z1295,Z1295⟩,⟨Z2147,(R (R Z6294 u24 24) u88 88),Z2147,Z2147⟩,⟨Z2961,(R (R Z7501 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z594 76),(R Z4315 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1502,(R Z5424 u90 90),Z1502,Z1502⟩,⟨Z2343,(R Z6632 u40 40),Z2343,Z2343⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7566 u24 24) u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4684,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1787,(R (R Z5554 u90 90) u102 102),Z1787,Z1787⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6936,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3317,Z7731,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1086,Z5096,Z1086,Z1086⟩,⟨Z2024,(R Z5805 u102 102),Z2024,Z2024⟩,⟨(R u63 Z2814 63),(R Z7155 u40 40),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3826,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1363,(R Z5335 u90 90),Z1363,Z1363⟩,⟨Z2170,(R (R Z6364 u24 24) u88 88),Z2170,Z2170⟩,⟨Z3018,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z647 79),(R Z4395 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u126 Z1546 126),Z5458,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),(R (R (R Z6734 u24 24) u68 68) u88 88),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3218 126),(R (R Z7613 u40 40) u108 108),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z755 79),Z4788,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1818,Z5605,Z1818,Z1818⟩,⟨(R u113 Z2636 113),Z6974,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3372,Z7757,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R Z7797 u40 40),(R u65 Z21 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4820 u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1871,(R Z5673 u102 102),Z1871,Z1871⟩,⟨(R u84 Z2688 84),(R Z7011 u108 108),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z272,Z3683,Z272,Z272⟩,⟨Z1168,Z5131,Z1168,Z1168⟩,⟨Z2107,(R Z6016 u68 68),Z2107,Z2107⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7399 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z465,Z3881,Z465,Z465⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5373 u102 102),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2236 u108 108),Z6420,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3086,(R (R Z7537 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z695,Z4527,Z695,Z695⟩,⟨(R Z1657 u88 88),(R Z5510 u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2522 49),(R (R Z6811 u40 40) u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3249 127),Z7641,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3538,(R Z7831 u40 40),(R u65 Z66 65)⟩,⟨(R u84 Z1005 84),(R Z4871 u102 102),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1930,Z5732,Z1930,Z1930⟩,⟨(R u113 Z2727 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3739,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1274,(R Z5159 u102 102),Z1274,Z1274⟩,⟨Z2135,(R Z6152 u108 108),Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z525 15),Z4164,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1471,Z5400,Z1471,Z1471⟩,⟨Z2303,(R Z6576 u40 40),Z2303,Z2303⟩,⟨Z3119,(R (R Z7554 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z716,(R Z4612 u102 102),Z716,Z716⟩,⟨Z1737,(R Z5535 u90 90),Z1737,Z1737⟩,⟨(R u49 Z2544 49),(R (R Z6858 u68 68) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3269 63),Z7697,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1058,Z5081,Z1058,Z1058⟩,⟨Z1990,Z5774,Z1990,Z1990⟩,⟨(R Z2778 u62 62),Z7101,(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨Z349,Z3793,Z349,Z349⟩,⟨Z1304,Z5317,Z1304,Z1304⟩,⟨Z2151,Z6316,Z2151,Z2151⟩,⟨(R Z2987 u62 62),(R (R (R Z7505 u24 24) u40 40) u88 88),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4336 u102 102),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1508,Z5432,Z1508,Z1508⟩,⟨Z2348,Z6660,Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z7590 u40 40),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4724,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1797,(R Z5566 u90 90),Z1797,Z1797⟩,⟨(R u49 Z2596 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3324,Z7739,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3642,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z5103 u90 90),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2029,Z5826,Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z7163 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3831,Z406,Z406⟩,⟨Z1369,Z5342,Z1369,Z1369⟩,⟨Z2180,(R (R (R Z6374 u24 24) u40 40) u88 88),Z2180,Z2180⟩,⟨(R u63 Z3031 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4428,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5466,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6780 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u126 Z3222 126),Z7619,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u15 Z761 15),Z4792,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1826,(R Z5618 u102 102),Z1826,Z1826⟩,⟨Z2658,Z6984,Z2658,Z2658⟩,⟨Z3392,(R Z7761 u108 108),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R Z7801 u40 40),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z4827,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z5690,Z1894,Z1894⟩,⟨(R u84 Z2692 84),(R Z7019 u40 40),(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨Z281,Z3697,Z281,Z281⟩,⟨(R Z1177 u88 88),(R Z5139 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2113,(R (R Z6048 u24 24) u88 88),Z2113,Z2113⟩,⟨Z2896,(R (R Z7403 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z481 u12 12),Z3930,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u84 Z1438 84),Z5377,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2241,Z6444,Z2241,Z2241⟩,⟨Z3092,(R (R Z7542 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨Z703,Z4544,Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5518 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6815 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z7648,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,Z7837,(R u65 Z70 65)⟩,⟨Z1025,Z4884,Z1025,Z1025⟩,⟨Z1934,Z5741,Z1934,Z1934⟩,⟨(R u113 Z2738 113),(R (R Z7084 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3759,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5165,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2139,Z6236,Z2139,Z2139⟩,⟨(R u113 Z2943 113),(R (R Z7493 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4269,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1481,Z5409,Z1481,Z1481⟩,⟨(R Z2318 u47 47),Z6600,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3123 u108 108),(R (R (R Z7558 u24 24) u88 88) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z720,Z4624,Z720,Z720⟩,⟨(R Z1760 u102 102),(R Z5540 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2568 113),(R Z6872 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3273 63),Z7709,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3615,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1070 u81 81),Z5086,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5789 u102 102),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u126 Z2790 126),Z7106,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3800,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1311,(R Z5327 u90 90),Z1311,Z1311⟩,⟨Z2155,Z6336,Z2155,Z2155⟩,⟨(R u126 Z2992 126),(R (R Z7509 u24 24) u88 88),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z618,Z4360,Z618,Z618⟩,⟨Z1517,(R Z5445 u102 102),Z1517,Z1517⟩,⟨Z2353,(R Z6680 u108 108),Z2353,Z2353⟩,⟨(R u126 Z3210 126),Z7602,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z747 79),Z4757,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1801,(R Z5574 u90 90),Z1801,Z1801⟩,⟨(R u113 Z2621 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3328,Z7744,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3651,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1109 82),(R Z5108 u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2075,Z5844,Z2075,Z2075⟩,⟨(R u127 Z2847 127),(R (R Z7309 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3847,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z5353,Z1389,Z1389⟩,⟨(R Z2184 u108 108),(R (R Z6386 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z671,Z4472,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5476 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u126 Z3226 126),(R Z7624 u108 108),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4801,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1833,Z5636,Z1833,Z1833⟩,⟨(R Z2672 u20 20),(R Z6994 u40 40),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3412,Z7765,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34241 ok34241)
