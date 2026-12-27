import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s29195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (node (lf 1319067) (lf 131951865233436) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 1004410480183771174) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 134153707094086) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3408193) (lf 5033271307) (lf 5033271307)) (node (lf 96218878664843) (lf 117659287601196) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027448465) (lf 990896933328093234) (lf 14027448465) (lf 14027448465)) (lf 1974385)) (node (node (lf 936836693155233932) (lf 3342701) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93696104730989123407855638) (lf 9150422830154240180278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956297302) (lf 101164197019656) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 16577781943)) (node (node (lf 14564139169) (lf 9150368766067990708240) (lf 14564139169) (lf 14564139169)) (node (lf 33538661785629) (lf 9298276037806919712880) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 115459861659686) (lf 1827023) (lf 1827023)) (lf 114852675792889672658419772))) (node (node (node (lf 873778601320824964) (lf 3293453) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362346525) (lf 1135001672419213352) (lf 4362346525) (lf 4362346525)) (node (lf 14698537163) (lf 909820589593149482) (lf 14698537163) (lf 14698537163)) (node (lf 1117024664621465828) (lf 127558113624156) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740957921293) (lf 3260747) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234445) (lf 100067235512366) (lf 11611234445) (lf 11611234445)) (node (lf 16309248211) (lf 990899676537126980) (lf 16309248211) (lf 16309248211)) (lf 1990771)) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 136351925076026) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398212635) (lf 93467883945996) (lf 51133398212635) (lf 51133398212635)) (lf 113643749955258445950812216)) (node (node (lf 10537361555) (lf 136349106503696) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730668) (lf 1099000913752653832) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 9445746397716005191840) (lf 118758665027626) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1153060609204125884))) (node (node (node (lf 1613957) (lf 3522845) (lf 1613957) (lf 1613957)) (node (lf 352291) (lf 12885426216) (lf 352291) (lf 352291)) (node (lf 14832672909) (lf 13154902084) (lf 14832672909) (lf 14832672909)) (node (lf 16846250155) (lf 8560136028093227171896) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9298167915131978907694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836757) (lf 990902975072010314) (lf 14832836757) (lf 14832836757)) (lf 2007157)) (node (node (lf 1220741) (lf 548904) (lf 1220741) (lf 1220741)) (node (lf 67624059232299) (lf 119860592590926) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 7969876222341210996748) (lf 53332555816989) (lf 53332555816989)) (lf 9445854497302812360888)) (node (node (lf 51129505521685) (lf 94568469331996) (lf 51129505521685) (lf 51129505521685)) (node (lf 96718788228421268288241696) (lf 1044912086343999500) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 103366441533496) (lf 1990887) (lf 1990887)) (lf 2023663))) (node (node (node (lf 13356032135) (lf 3506479) (lf 13356032135) (lf 13356032135)) (node (lf 100067236438150) (lf 819749693805723692) (lf 100067236438150) (lf 100067236438150)) (node (lf 131405666967755) (lf 15570821224) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 1098981670956924988) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3490145) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 1135009369000722484) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 1004423677678944344) (lf 48934106587159) (lf 48934106587159)) (lf 16980549861)) (node (node (lf 14429642887) (lf 702640709391581200) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 120956211920916) (lf 16980386013) (lf 16980386013)) (lf 16980598971)) (node (node (lf 121508719763613) (lf 7084369465202851627036) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 1004417076045676564) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 118759872987196) (lf 1892455) (lf 1892455)) (lf 8657969217)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 1826977) (lf 8265069172313467502620) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 1004421475300212774) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642343) (lf 115462680232016) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 3522881) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 136350985551916) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948497) (lf 1004413779926663224) (lf 16174948497) (lf 16174948497)) (lf 62129722695761)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 123157516910646) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 114358336749576) (lf 15101272279) (lf 15101272279)) (lf 66528440393833)) (node (node (lf 972878685320429716) (lf 1134986279256490000) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 95509714816837451367415836) (lf 630578720997998600) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332555800609) (lf 11140956198) (lf 53332555800609) (lf 53332555800609)) (lf 139105067245789))) (node (node (node (lf 4630585349) (lf 3490065) (lf 4630585349) (lf 4630585349)) (node (lf 6510092321) (lf 102258474123304) (lf 6510092321) (lf 6510092321)) (node (lf 14698504331) (lf 1004423674591936554) (lf 14698504331) (lf 14698504331)) (node (lf 136355549880548) (lf 134155988795496) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 9887652997286160605188) (lf 3457359) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 8855274920576303972398) (lf 1433647) (lf 1433647)) (node (lf 14832836819) (lf 1099000917779185732) (lf 14832836819) (lf 14832836819)) (lf 7986896947)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 9298276008120105762874) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357895706) (lf 107761535320076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905775456473)) (node (node (lf 12550627475) (lf 85765396955164) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898615964) (lf 9395757068) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 876645) (lf 134151828045866) (lf 876645) (lf 876645)) (lf 1007727))) (node (node (node (lf 2617319431) (lf 3490079) (lf 2617319431) (lf 2617319431)) (node (lf 15302230148) (lf 14630469672) (lf 15302230148) (lf 15302230148)) (node (lf 120959836651660) (lf 13557555274) (lf 120959836651660) (lf 120959836651660)) (node (lf 68726792478765) (lf 8560226100085774745656) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3154239499) (lf 3490139) (lf 3154239499) (lf 3154239499)) (node (lf 32439150206995) (lf 837769590141796404) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443482309) (lf 945870277333106768) (lf 16443482309) (lf 16443482309)) (lf 68727597867061)) (node (node (lf 5838659603) (lf 12885450816) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567305453124927516) (lf 1098955282677858316) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 9445854496202495295672)) (node (node (lf 51131384569877) (lf 8264925057125391384604) (lf 51131384569877) (lf 51131384569877)) (node (lf 141300197728441) (lf 1004393986301149204) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 114361557975096) (lf 7315726437) (lf 7315726437)) (lf 1958079))) (node (node (node (lf 22541129293829) (lf 3375413) (lf 22541129293829) (lf 22541129293829)) (node (lf 1035927981531652230) (lf 1135001672419278892) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8191291231262545068174) (lf 1564780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927727) (lf 972885278900027460) (lf 7449927727) (lf 7449927727))) (node (node (lf 44531361898509) (lf 3195235) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987412501) (lf 14362001460) (lf 64324987412501) (lf 64324987412501)) (node (lf 47834326425623) (lf 120953527591004) (lf 47834326425623) (lf 47834326425623)) (lf 8121147479)) (node (node (lf 14563860629) (lf 8264843985735028801552) (lf 14563860629) (lf 14563860629)) (node (lf 33539064504365) (lf 8043744299713359953998) (lf 33539064504365) (lf 33539064504365)) (node (lf 2072797) (lf 6936777493816350752788) (lf 2072797) (lf 2072797)) (lf 16846250171)) (node (node (lf 8117288054694580748428) (lf 102265050841116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 990896931314827284) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 134153036005436) (lf 7047274535) (lf 7047274535)) (lf 17249050849)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 9298275991627431346204) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 91266713640998) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860044900) (lf 13959528528) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578930204810) (lf 9150593961442522431532) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 63227757748243) (lf 1004417078730031164) (lf 63227757748243) (lf 63227757748243)) (lf 13577380161132188991568)) (node (node (lf 5570256915) (lf 3277173) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925158) (lf 8265069186607118663734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 127552476479496) (lf 16711885015) (lf 16711885015)) (lf 70926621122665)) (node (node (lf 1269787) (lf 105562780467216) (lf 1269787) (lf 1269787)) (node (lf 103916399599773) (lf 12818907144) (lf 103916399599773) (lf 103916399599773)) (node (lf 106390194929471084095471648) (lf 9002893904764476096550) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304224719037))) (node (node (node (lf 9463472261) (lf 3277077) (lf 9463472261) (lf 9463472261)) (node (lf 15100813469) (lf 119852807651368) (lf 15100813469) (lf 15100813469)) (node (lf 14832771275) (lf 12819251250) (lf 14832771275) (lf 14832771275)) (node (lf 7315742795) (lf 8560136024794692288562) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 3162451) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594819598) (lf 117659421818926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832787653) (lf 1004423676470984774) (lf 14832787653) (lf 14832787653)) (lf 16846332147)) (node (node (lf 1243022085866012676) (lf 3383707) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953526455) (lf 123158187999296) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855819) (lf 118756651761676) (lf 138003407855819) (lf 138003407855819)) (lf 136905641238745)) (node (node (lf 14698373275) (lf 10469310492) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 1004400582834143244) (lf 516143) (lf 516143)) (node (lf 942187) (lf 107764085456946) (lf 942187) (lf 942187)) (lf 2105591))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 16912449576) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806791) (lf 13959422032) (lf 61028331806791) (lf 61028331806791)) (node (lf 13429788193594314408036) (lf 8560172059089269456956) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 3277149) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 981884780365135924) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1098999269854691524) (lf 122609506025552) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 13724936101522781798452)) (node (node (lf 10256777044238822162438) (lf 16107044899) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 138001394393243) (lf 136353804124246) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218715) (lf 101165002326036) (lf 139103322218715) (lf 139103322218715)) (lf 8389615707)) (node (node (lf 85837127663781805736280084) (lf 864776894657495068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1153027620231151776) (lf 14966489108) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7315693637) (lf 127555697705016) (lf 7315693637) (lf 7315693637)) (lf 8658067577))) (node (node (node (lf 1188972292932182022) (lf 3424567) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 57728185999369) (lf 9297978762848117375020) (lf 57728185999369) (lf 57728185999369)) (node (lf 1712209) (lf 16376127604) (lf 1712209) (lf 1712209)) (node (lf 16175194319) (lf 7969903275824812474438) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512728588) (lf 3506535) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299797) (lf 16643981364) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748167) (lf 134155384815724) (lf 119311441748167) (lf 119311441748167)) (lf 7986667575)) (node (node (lf 10805747849) (lf 1008885487810969616) (lf 10805747849) (lf 10805747849)) (node (lf 68723570860077) (lf 9150593980134220103758) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 9002857866071852417044) (lf 1826911) (lf 1826911)) (lf 68727732084845)) (node (node (lf 8117414157133615890572) (lf 8043645193033766928412) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613957) (lf 81371108990996) (lf 1613957) (lf 1613957)) (node (lf 108203214782563847118569510) (lf 120959433146436) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 17249018049)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 1564815) (lf 864785690750451752) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 14966669354) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196226605860028456) (lf 120960775323736) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 11677368366) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668770955282) (lf 1004417079266902084) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 140753663541480)) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9150449853951027707962) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 882780301003620360) (lf 16711950553) (lf 16711950553)) (lf 66528305946681)) (node (node (lf 3959644179) (lf 117657408552976) (lf 3959644179) (lf 3959644179)) (node (lf 139101174472877) (lf 1004417075240370184) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345441489) (lf 103365502009386) (lf 141302345441489) (lf 141302345441489)) (lf 1153060609606975676))) (node (node (node (lf 10000375941) (lf 3375389) (lf 10000375941) (lf 10000375941)) (node (lf 12953329809) (lf 12214255656) (lf 12953329809) (lf 12953329809)) (node (lf 14832722061) (lf 14966784056) (lf 14832722061) (lf 14832722061)) (node (lf 7181262891) (lf 8560172053591711318066) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049477) (lf 3342675) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780147877691534) (lf 136351119769646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14161584277) (lf 1004417079669555274) (lf 14161584277) (lf 14161584277)) (lf 16577880243)) (node (node (lf 1220755) (lf 3539327) (lf 1220755) (lf 1220755)) (node (lf 1531963) (lf 9298140903429819285568) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 134149814779916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141303956185273)) (node (node (lf 51129237069845) (lf 1116978477548240924) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564847) (lf 909804096918732812) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 120958225186866) (lf 1925349) (lf 1925349)) (lf 2056439))) (node (node (node (lf 11208351879) (lf 3244331) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 1117015860944044072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100948774286038799349235726) (lf 14765514844) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590572) (lf 9002983988851651575868) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222795) (lf 3375457) (lf 11745222795) (lf 11745222795)) (node (lf 133053122240658) (lf 927843783054671924) (lf 133053122240658) (lf 133053122240658)) (node (lf 1098999269451923604) (lf 1004423677276291154) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 16980549875)) (node (node (lf 1761431) (lf 16912449571) (lf 1761431) (lf 1761431)) (node (lf 9224227824150620029098) (lf 136354072559706) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 111060607123476) (lf 16980353243) (lf 16980353243)) (lf 8255135803)) (node (node (lf 86322065875085) (lf 981870486713958428) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 1004411578487455764) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 108864268189756) (lf 1908965) (lf 1908965)) (lf 8658034801))) (node (node (node (lf 79174032212100) (lf 3522875) (lf 79174032212100) (lf 79174032212100)) (node (lf 90068884478223274941366282) (lf 8265006130714777223212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192721) (lf 1004406082942500914) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 972886378411655238) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817673) (lf 3178861) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772796967) (lf 981902372551442484) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 81372987424776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130743)) (node (node (lf 14563844233) (lf 94567664025616) (lf 14563844233) (lf 14563844233)) (node (lf 68723839311925) (lf 9298167939321234718810) (lf 68723839311925) (lf 68723839311925)) (node (lf 778319) (lf 103365233573926) (lf 778319) (lf 778319)) (lf 68727329366109)) (node (node (lf 221207) (lf 113260167282716) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 12819152934) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 114362497499206) (lf 15638257831) (lf 15638257831)) (lf 9482761497348356702400))))) (node (node (node (node (node (lf 90117) (lf 3227907) (lf 90117) (lf 90117)) (node (lf 1319063) (lf 136349911810076) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 1004413778718703654) (lf 118211393151111) (lf 118211393151111)) (node (lf 15503777959) (lf 114362765934666) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033385995) (lf 3440961) (lf 5033385995) (lf 5033385995)) (node (lf 129204361732267) (lf 119858310889516) (lf 129204361732267) (lf 129204361732267)) (node (lf 132506252353743) (lf 1099000916571226162) (lf 132506252353743) (lf 132506252353743)) (lf 62129856946281)) (node (node (lf 936836693155233928) (lf 3285391) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407757334) (lf 105565330604086) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189122443157590) (lf 103363220307976) (lf 189122443157590) (lf 189122443157590)) (lf 16577650871)) (node (node (lf 14564139145) (lf 819734300642934800) (lf 14564139145) (lf 14564139145)) (node (lf 68723570810925) (lf 122605479125012) (lf 68723570810925) (lf 68723570810925)) (node (lf 1843297) (lf 118758396592166) (lf 1843297) (lf 1843297)) (lf 114852675792889672658288700))) (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (node (lf 6509830173) (lf 11677319208) (lf 6509830173) (lf 6509830173)) (node (lf 15772278987) (lf 1004417077522071594) (lf 15772278987) (lf 15772278987)) (node (lf 131957033582820) (lf 14764834908) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9887652990688889487364) (lf 3293515) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 8264961095818015064110) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 1004423676336767044) (lf 14698569875) (lf 14698569875)) (lf 7852679251)) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (node (lf 50033349713947) (lf 97865930522636) (lf 50033349713947) (lf 50033349713947)) (lf 113643749955258445145505848)) (node (node (lf 10537361547) (lf 138548129792016) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 666609717040283660) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9445746397716005126304) (lf 120957688315946) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1056891))) (node (node (node (lf 1105927) (lf 3359007) (lf 1105927) (lf 1105927)) (node (lf 417827) (lf 1116998268757737512) (lf 417827) (lf 417827)) (node (lf 120960239354052) (lf 13154115652) (lf 120960239354052) (lf 120960239354052)) (node (lf 15772246187) (lf 846777892263657528) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973575) (lf 3277145) (lf 1140973575) (lf 1140973575)) (node (lf 1466419) (lf 9150666020136072118318) (lf 1466419) (lf 1466419)) (node (lf 16443449541) (lf 1044946171204460618) (lf 16443449541) (lf 16443449541)) (lf 68727597867123)) (node (node (lf 10537312389) (lf 426019) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665754) (lf 123159127523406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605853) (lf 7969885229540465754124) (lf 68725718605853) (lf 68725718605853)) (lf 9445854497302812229816)) (node (node (lf 33537319477261) (lf 9297933718055750565916) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806492703664705601568) (lf 76973062479884) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 107764488110136) (lf 1990891) (lf 1990891)) (lf 2023647))) (node (node (node (lf 7305658333200028598407) (lf 3522863) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 126456052433063) (lf 864785690750517292) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912858300559) (lf 15570108511) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 7969885260326791331908) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325255864371) (lf 12885426228) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 118754504335448) (lf 65426915254343) (lf 65426915254343)) (lf 1135043461982863588)) (node (node (lf 14429905047) (lf 702640710196887568) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 136355548954736) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980386013) (lf 127553281785876) (lf 16980386013) (lf 16980386013)) (lf 16846315739)) (node (node (lf 103914386137229) (lf 100066027552796) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 945837291984273428) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 120958896275516) (lf 7449944167) (lf 7449944167)) (lf 8657838145)))) (node (node (node (node (lf 286727) (lf 3326211) (lf 286727) (lf 286727)) (node (lf 1269911) (lf 8855419025868775440412) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 990883183862710310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129454243881) (lf 118761215164496) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476770955) (lf 3547567) (lf 11476770955) (lf 11476770955)) (node (lf 837765199746654346) (lf 138550008840236) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1080987069898670224) (lf 101162318291000) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 13577312605488510992464)) (node (node (lf 3422724115) (lf 3506545) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 131953610063926) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 115457848393736) (lf 16711885015) (lf 16711885015)) (lf 66528440393785)) (node (node (lf 972878684649324680) (lf 100065222246416) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115557187757) (lf 1004379691844468744) (lf 106115557187757) (lf 106115557187757)) (node (lf 106390194929471084095537232) (lf 134151559610406) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 139105067245757))) (node (node (node (lf 1409392645) (lf 3522833) (lf 1409392645) (lf 1409392645)) (node (lf 1319069) (lf 105557411659816) (lf 1319069) (lf 1319069)) (node (lf 15772246155) (lf 93465736896554) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 16375513196) (lf 1925227) (lf 1925227))) (node (node (lf 9731940491) (lf 3490127) (lf 9731940491) (lf 9731940491)) (node (lf 61026049810471) (lf 9150422825756193669166) (lf 61026049810471) (lf 61026049810471)) (node (lf 14564352197) (lf 1004417079401119814) (lf 14564352197) (lf 14564352197)) (lf 8255332435)) (node (node (lf 29139004465171) (lf 3416479) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279119913) (lf 113262583201856) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439179) (lf 108861046964236) (lf 121510733439179) (lf 121510733439179)) (lf 136905775456441)) (node (node (lf 14698111123) (lf 819740897712603164) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 12818939916) (lf 532543) (lf 532543)) (node (lf 942181) (lf 6936804527508742930474) (lf 942181) (lf 942181)) (lf 974959))) (node (node (node (lf 4764803079) (lf 3522847) (lf 4764803079) (lf 4764803079)) (node (lf 1867908) (lf 15033172008) (lf 1867908) (lf 1867908)) (node (lf 120960239304844) (lf 13556768842) (lf 120960239304844) (lf 120960239304844)) (node (lf 68727060930661) (lf 8560235107285029503032) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301723147) (lf 3539291) (lf 5301723147) (lf 5301723147)) (node (lf 63225878454323) (lf 864791188308672564) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832672917) (lf 1004418179583852624) (lf 14832672917) (lf 14832672917)) (lf 13724936103172250681444)) (node (node (lf 3691175943) (lf 14362001443) (lf 3691175943) (lf 3691175943)) (node (lf 138001394393267) (lf 119861129461846) (lf 138001394393267) (lf 138001394393267)) (node (lf 1567320846287716380) (lf 91269397528596) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 2056315)) (node (node (lf 51131384569869) (lf 9150368772665060474908) (lf 51131384569869) (lf 51131384569869)) (node (lf 869299194305118368) (lf 9932627988) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7852597349) (lf 115461069619256) (lf 7852597349) (lf 7852597349)) (lf 1827007))) (node (node (node (lf 1188959098322862084) (lf 3391797) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31338833174537) (lf 7084369473998944649260) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297806) (lf 884831) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 1044942872938086468) (lf 7449731119) (lf 7449731119))) (node (node (lf 18143082815497) (lf 3228003) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538930286613) (lf 14630469684) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151174) (lf 1098999268176199772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121147447)) (node (node (lf 12416376969) (lf 9297861653864642740240) (lf 12416376969) (lf 12416376969)) (node (lf 33539064504349) (lf 8265105228598277226574) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810589) (lf 6936804515414115024916) (lf 1810589) (lf 1810589)) (lf 16846119099)) (node (node (lf 8117414157133615939732) (lf 9150422815860589019164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 990873288258060308) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449927751) (lf 111063828348996) (lf 7449927751) (lf 7449927751)) (lf 17249050817)))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 1106053) (lf 1106053)) (node (lf 1237135) (lf 94561490010152) (lf 1237135) (lf 1237135)) (node (lf 50033081278475) (lf 122606687453222) (lf 50033081278475) (lf 50033081278475)) (node (lf 13282160193960349040680) (lf 134154378182736) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064422538) (lf 9298167914032467279916) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12470512453668972421186) (lf 1004411581708681284) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 132507192074449)) (node (node (lf 5570453523) (lf 3309941) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 9150593966940080570422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 9127690248) (lf 16711950553) (lf 16711950553)) (lf 70926621122617)) (node (node (lf 1946378251) (lf 8265006115321614434320) (lf 1946378251) (lf 1946378251)) (node (lf 139100906021037) (lf 14966390792) (lf 139100906021037) (lf 139100906021037)) (node (lf 106390194929471083827036192) (lf 891803992932794406) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 141304224522429))) (node (node (node (lf 10000343173) (lf 3293461) (lf 10000343173) (lf 10000343173)) (node (lf 1319057) (lf 123151745187880) (lf 1319057) (lf 1319057)) (node (lf 14027415693) (lf 14966734898) (lf 14027415693) (lf 14027415693)) (node (lf 7315742763) (lf 846774593728774194) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940485) (lf 3227987) (lf 9731940485) (lf 9731940485)) (node (lf 96218744414351) (lf 119858445107246) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482323) (lf 108858899685446) (lf 16443482323) (lf 16443482323)) (lf 16443662547)) (node (node (lf 10182836931262867980292) (lf 3441023) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622839) (lf 131954281152576) (lf 16711622839) (lf 16711622839)) (node (lf 120410684874907) (lf 120955675049996) (lf 120410684874907) (lf 120410684874907)) (lf 136905641238713)) (node (node (lf 8043618171440365453450) (lf 927827290380107804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 1004403881369075724) (lf 1581247) (lf 1581247)) (node (lf 942115) (lf 114361155321906) (lf 942115) (lf 942115)) (lf 2105583))) (node (node (node (lf 10134560903) (lf 3326247) (lf 10134560903) (lf 10134560903)) (node (lf 56628003282983) (lf 1117005965339246632) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535523106831) (lf 14966980688) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623630630956) (lf 8560181066288524214332) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9731956871) (lf 3293533) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 1080963973643681844) (lf 102816619585683) (lf 102816619585683)) (node (lf 990910679371776148) (lf 1099000918584492112) (lf 990910679371776148) (lf 990910679371776148)) (lf 13724936103172250566708)) (node (node (lf 1237139) (lf 16107044931) (lf 1237139) (lf 1237139)) (node (lf 102816351084699) (lf 138552827412566) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810651) (lf 103364025614356) (lf 1810651) (lf 1810651)) (lf 8389615675)) (node (node (lf 85837127663781805736280076) (lf 10469408796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231119008) (lf 1004400583371014164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 12348915768) (lf 7852564549) (lf 7852564549)) (lf 8658067569))) (node (node (node (lf 1188972292932182020) (lf 3178809) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1333122668064743462) (lf 102266124582956) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 62128917192783) (lf 16375513183) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194287) (lf 7969930297422576746566) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389081661512728584) (lf 3178857) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11363716799950966136882) (lf 16912449588) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798002144061571270) (lf 76974940848136) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130803)) (node (node (lf 12416458901) (lf 1116971880478474256) (lf 12416458901) (lf 12416458901)) (node (lf 68723570860061) (lf 9298167932724164952142) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 93469628776486) (lf 794719) (lf 794719)) (lf 68727732019293)) (node (node (lf 270363) (lf 8265006121918684200988) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 122605479493652) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 127556503011396) (lf 16040927463) (lf 16040927463)) (lf 17248952545)))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 1138823) (lf 1138823)) (node (lf 1826959) (lf 11543085096) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 1004403883382341674) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136905372803303) (lf 127557845188696) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 981880382318608430) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698602707) (lf 945863680263340100) (lf 14698602707) (lf 14698602707)) (lf 132507124957392)) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 119859250413626) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 81373255860236) (lf 1794139) (lf 1794139)) (lf 70926621024345)) (node (node (lf 6107127827) (lf 119856431841296) (lf 6107127827) (lf 6107127827)) (node (lf 139101174472861) (lf 990866691188293640) (lf 139101174472861) (lf 139101174472861)) (node (lf 123709622460577) (lf 107763548586026) (lf 123709622460577) (lf 123709622460577)) (lf 9445872513900345000124))) (node (node (node (lf 1155205) (lf 3391773) (lf 1155205) (lf 1155205)) (node (lf 15100813457) (lf 1116992771199516712) (lf 15100813457) (lf 15100813457)) (node (lf 14832771269) (lf 12616982588) (lf 14832771269) (lf 14832771269)) (node (lf 16040943819) (lf 990889781804892210) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3424599) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260774) (lf 138550143057966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443400341) (lf 945866978798223434) (lf 16443400341) (lf 16443400341)) (lf 16846315731)) (node (node (lf 10537312403) (lf 3489988643) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 9298239982621621616704) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 801717706734059532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141303956054201)) (node (node (lf 33537051025421) (lf 1134992876326158364) (lf 33537051025421) (lf 33537051025421)) (node (lf 1581121) (lf 945832893937762316) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 127555295051826) (lf 1990885) (lf 1990885)) (lf 2056431))) (node (node (node (lf 13355835527) (lf 3309867) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 1135030259721961512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100949364644900102929465358) (lf 14764728412) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314358828) (lf 990895279363031100) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892706443) (lf 3408225) (lf 13892706443) (lf 13892706443)) (node (lf 133053390676114) (lf 963872580610506804) (lf 133053390676114) (lf 133053390676114)) (node (lf 1098999269854576788) (lf 115455969452114) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 139104933028069)) (node (node (lf 12282159251) (lf 16912449603) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 138553095848026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 114359142055956) (lf 14832853149) (lf 14832853149)) (lf 16980599027)) (node (node (lf 121506572230797) (lf 1008892084880834588) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 909808494965243924) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 111063291478076) (lf 16443547845) (lf 16443547845)) (lf 8658034785))) (node (node (node (lf 1138699) (lf 3326269) (lf 1138699) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 9150449846254446313516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513271052884099088) (lf 1004410480989077554) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040911023) (lf 8117513262709334491216) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3244397) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772698647) (lf 1008926169741606964) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 91268592222216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577880279)) (node (node (lf 14564139157) (lf 8043555114444149587984) (lf 14564139157) (lf 14564139157)) (node (lf 35738221912093) (lf 9298239996915272777818) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843423) (lf 107763280150566) (lf 1843423) (lf 1843423)) (lf 68727329366077)) (node (node (lf 221199) (lf 117658213859356) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 14966636582) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911047) (lf 120959567364166) (lf 16040911047) (lf 16040911047)) (lf 3162371))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 1319055) (lf 138548935098396) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 1004417077253636134) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9076870068535266164902) (lf 13556875338) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033517067) (lf 3473729) (lf 5033517067) (lf 5033517067)) (node (lf 102815948431499) (lf 123156845821996) (lf 102815948431499) (lf 102815948431499)) (node (lf 16175079633) (lf 860290895269298232) (lf 16175079633) (lf 16175079633)) (lf 62129856946257)) (node (node (lf 936836693155217544) (lf 3375473) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101717107957927) (lf 117659958689846) (lf 101717107957927) (lf 101717107957927)) (node (lf 189124053770326) (lf 107761266884616) (lf 189124053770326) (lf 189124053770326)) (lf 9150697582724241866934)) (node (node (lf 828750302433935496) (lf 864770297587728400) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570810909) (lf 122606687084582) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555800657) (lf 120957419880486) (lf 53332555800657) (lf 53332555800657)) (lf 114852675792889672121417788))) (node (node (node (lf 872488965) (lf 3408145) (lf 872488965) (lf 872488965)) (node (lf 4362346513) (lf 1116988373152940072) (lf 4362346513) (lf 4362346513)) (node (lf 13893197963) (lf 1004418177033715754) (lf 13893197963) (lf 13893197963)) (node (lf 136355080093924) (lf 134155183489116) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9887652997286160605194) (lf 3342667) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12684992653) (lf 8855256906177794457646) (lf 12684992653) (lf 12684992653)) (node (lf 133605361377491) (lf 107759388057668) (lf 133605361377491) (lf 133605361377491)) (lf 7852679219)) (node (node (lf 14161436819) (lf 3219847) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 8265069188806141919290) (lf 66524279136297) (lf 66524279136297)) (node (lf 104575551798932480008470554) (lf 101164465455116) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 136905775554793)) (node (node (lf 12550643867) (lf 8265069165716397735952) (lf 12550643867) (lf 12550643867)) (node (lf 9298023808194401632412) (lf 747674510333100044) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9445746397715736690848) (lf 127554758180906) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 1056879))) (node (node (node (lf 1006706695) (lf 3408159) (lf 1006706695) (lf 1006706695)) (node (lf 1409156) (lf 13825065000) (lf 1409156) (lf 1409156)) (node (lf 114362766885004) (lf 14966882372) (lf 114362766885004) (lf 114362766885004)) (node (lf 1126030764498567338) (lf 9002857885863061717048) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 3154255887) (lf 3359067) (lf 3154255887) (lf 3154255887)) (node (lf 32439284441139) (lf 9298239972726016966702) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564237461) (lf 111057922941002) (lf 14564237461) (lf 14564237461)) (lf 66528306159669)) (node (node (lf 1237015) (lf 548916) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 131955220676686) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057693) (lf 8560226075896518934540) (lf 68725987057693) (lf 68725987057693)) (lf 9187586568371679461560)) (node (node (lf 33537050976269) (lf 783712100559470620) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705568800) (lf 1099000914021089292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1089999768121016514) (lf 108863999754296) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 2023615))) (node (node (node (lf 1122313) (lf 3162419) (lf 1122313) (lf 1122313)) (node (lf 126455515504774) (lf 11543150636) (lf 126455515504774) (lf 126455515504774)) (node (lf 131405666967751) (lf 15571083368) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960527) (lf 9002902928456405270596) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 1135012667535654964) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106488855) (lf 122610042896472) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 10134659209) (lf 7084252365015470014480) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026781) (lf 138554572243056) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304989) (lf 9932996628) (lf 15101304989) (lf 15101304989)) (lf 16846315707)) (node (node (lf 121506572181645) (lf 9150404801462079504412) (lf 121506572181645) (lf 121506572181645)) (node (lf 178127595151426) (lf 1004418175557320724) (lf 178127595151426) (lf 178127595151426)) (node (lf 7986815079) (lf 127555966140476) (lf 7986815079) (lf 7986815079)) (lf 17249050873)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 1269903) (lf 8855446047466539712540) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1004423674323501094) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 120960238452816) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064430763) (lf 9298122878036193493036) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1728595) (lf 1099000916973879352) (lf 1728595) (lf 1728595)) (lf 13577380161132323242064)) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 136351656640566) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777879) (lf 118756383326216) (lf 1777879) (lf 1777879)) (lf 66528440295513)) (node (node (lf 972878685320429704) (lf 102264245534736) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115557187741) (lf 666607518017028104) (lf 106115557187741) (lf 106115557187741)) (node (lf 106389051217826615441096736) (lf 6936804525309719674918) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 139105067049149))) (node (node (node (lf 4630618117) (lf 3178773) (lf 4630618117) (lf 4630618117)) (node (lf 10805813393) (lf 426024) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 1099000916034355242) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449976939) (lf 6936804531906789441586) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 3539279) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142112669538808283150) (lf 105564793733166) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16443449555) (lf 1004421477447696454) (lf 16443449555) (lf 16443449555)) (lf 7718199347)) (node (node (lf 1243008891726479364) (lf 3539325) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 66524816023593) (lf 117660629778496) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 114358605185036) (lf 121510733439131) (lf 121510733439131)) (lf 141303956283625)) (node (node (lf 12550627467) (lf 837755296490520604) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 9396019212) (lf 516155) (lf 516155)) (node (lf 876647) (lf 101167015591986) (lf 876647) (lf 876647)) (lf 115457138689183988937637950))) (node (node (node (lf 4764917767) (lf 3162407) (lf 4764917767) (lf 4764917767)) (node (lf 15302230148) (lf 16107044904) (lf 15302230148) (lf 15302230148)) (node (lf 1695823) (lf 14966931530) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1044936275868319800) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5301723143) (lf 3178845) (lf 5301723143) (lf 5301723143)) (node (lf 63225878437907) (lf 12214255668) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443482261) (lf 1004421478118785104) (lf 16443482261) (lf 16443482261)) (lf 13724936103172250681396)) (node (node (lf 5838659591) (lf 15033172003) (lf 5838659591) (lf 5838659591)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305051) (lf 93468420816916) (lf 15101305051) (lf 15101305051)) (lf 8389615731)) (node (node (lf 85835946946058649289785356) (lf 819740897712701468) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620231151800) (lf 12819005460) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 118759604551736) (lf 7047258181) (lf 7047258181)) (lf 9445859000902036996286))) (node (node (node (lf 9740061023700435124228) (lf 3424565) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 8264961094718503436332) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125265038) (lf 1826924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194347) (lf 9003056050843736145988) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361882121) (lf 3260771) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524332597) (lf 15033172020) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215151126) (lf 1099000919389798492) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986896951)) (node (node (lf 14563860617) (lf 79168327188496) (lf 14563860617) (lf 14563860617)) (node (lf 68723570860085) (lf 9298122896727891165262) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353181) (lf 8560117993903508357140) (lf 16980353181) (lf 16980353181)) (lf 9298289549712696230074)) (node (node (lf 8117414157133615939724) (lf 9297996768450533867548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1459221259480481796) (lf 1004423673115541524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798631) (lf 114362363281476) (lf 7986798631) (lf 7986798631)) (lf 17249018097)))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1138821) (lf 1138821)) (node (lf 1564823) (lf 819749693805658152) (lf 1564823) (lf 1564823)) (node (lf 58829174300683) (lf 1099000915765919782) (lf 58829174300683) (lf 58829174300683)) (node (lf 13282196222757368004648) (lf 127557442535506) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624369291) (lf 3293509) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 9298276000423524368428) (lf 1417261) (lf 1417261)) (node (lf 12470404365078690807826) (lf 909834883244310596) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 141303419314385)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 9298276005921082507318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843417) (lf 134149546344456) (lf 1843417) (lf 1843417)) (lf 66528306077785)) (node (node (lf 3959660571) (lf 9298023783451228373008) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 1004400582565707784) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890961617) (lf 97867943788586) (lf 123709890961617) (lf 123709890961617)) (lf 139104664395965))) (node (node (node (lf 1122437) (lf 3326229) (lf 1122437) (lf 1122437)) (node (lf 1581217) (lf 131948911951912) (lf 1581217) (lf 1581217)) (node (lf 14832722117) (lf 12348547128) (lf 14832722117) (lf 14832722117)) (node (lf 7449960523) (lf 9002857882564526833714) (lf 7449960523) (lf 7449960523))) (node (node (lf 10537279629) (lf 3277139) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971431) (lf 123156980039726) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832787605) (lf 122608834936902) (lf 14832787605) (lf 14832787605)) (lf 16443662515)) (node (node (lf 1243022086335799300) (lf 3473791) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 16711688377) (lf 136352327729216) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675210) (lf 127552744914956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 136905641107641)) (node (node (lf 1286173) (lf 981870486713860124) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 882782499154460684) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 115460666966066) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2105567))) (node (node (node (lf 11208302727) (lf 3457321) (lf 11208302727) (lf 11208302727)) (node (lf 56628540203047) (lf 1008926169741606952) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 14094426194) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749317144620) (lf 8560235109484052758588) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745239183) (lf 3342685) (lf 11745239183) (lf 11745239183)) (node (lf 102266796662930) (lf 1135007169977434164) (lf 102266796662930) (lf 102266796662930)) (node (lf 1098999269854691476) (lf 1004421478253002834) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 139104933028083)) (node (node (lf 1237127) (lf 16643981347) (lf 1237127) (lf 1237127)) (node (lf 138001260109995) (lf 123159932829786) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353243) (lf 107762072190996) (lf 16980353243) (lf 16980353243)) (lf 8255332443)) (node (node (lf 85837127663780156267462668) (lf 927827290380206108) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 1004410478975811604) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 134152767569976) (lf 16443580645) (lf 16443580645)) (lf 8658067553))) (node (node (node (lf 9731907719) (lf 3359035) (lf 9731907719) (lf 9731907719)) (node (lf 1400875) (lf 8264979109117012951084) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 16376389748) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943823) (lf 8117504250012521594950) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512712200) (lf 3211625) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11363716799950966136852) (lf 1008919572671742004) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8191327264458147414166) (lf 6936606350433440595976) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130791)) (node (node (lf 14563942549) (lf 6862963493724590800912) (lf 14563942549) (lf 14563942549)) (node (lf 35738221977645) (lf 8265123247394833252438) (lf 35738221977645) (lf 35738221977645)) (node (lf 778331) (lf 97867675353126) (lf 778331) (lf 778331)) (lf 70926889558125)) (node (node (lf 270359) (lf 9150449837458353291292) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 1099000914557960212) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 13154222148) (lf 16577798375) (lf 16577798375)) (lf 17248952513)))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 1204359) (lf 1204359)) (node (lf 8191210140627507527822) (lf 1008900880973791272) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 882798991828877354) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136905372803301) (lf 14496399448) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 15944059559947) (lf 3162443) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723149) (lf 1008901980485484590) (lf 59927477723149) (lf 59927477723149)) (node (lf 16309215443) (lf 1004418178778546244) (lf 16309215443) (lf 16309215443)) (lf 140753663541456)) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 123157785346106) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278219) (lf 91268860657676) (lf 51133398278219) (lf 51133398278219)) (lf 66527500640313)) (node (node (lf 6107127819) (lf 123154966773776) (lf 6107127819) (lf 6107127819)) (node (lf 139100905906333) (lf 1004423672310235144) (lf 139100905906333) (lf 139100905906333)) (node (lf 9445746397716005191888) (lf 111062083518506) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1153060609606779068))) (node (node (node (lf 1220741) (lf 3473693) (lf 1220741) (lf 1220741)) (node (lf 15101075617) (lf 864793387331960872) (lf 15101075617) (lf 15101075617)) (node (lf 14027366541) (lf 12819333180) (lf 14027366541) (lf 14027366541)) (node (lf 16040943787) (lf 7231970454783723536440) (lf 16040943787) (lf 16040943787))) (node (node (lf 11611119757) (lf 3490135) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664260750) (lf 8855446057362144362542) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832836805) (lf 972888576562495562) (lf 14832836805) (lf 14832836805)) (lf 16846315699)) (node (node (lf 10537312389) (lf 4496719912) (lf 10537312389) (lf 10537312389)) (node (lf 67624059232307) (lf 9298276011418640646208) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 6936804511016068513804) (lf 1810525) (lf 1810525)) (lf 136904835801273)) (node (node (lf 51129237069837) (lf 774704901304713244) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806208975238779568160) (lf 972854491702034444) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 11946262578) (lf 1876163) (lf 1876163)) (lf 2056415))) (node (node (node (lf 11208417415) (lf 3359023) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 1117024657037197352) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929432590) (lf 14967079004) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211051) (lf 1044938474891575356) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 1089973376620322962) (lf 981886979388424244) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 1099000918718709842) (lf 1761367) (lf 1761367)) (lf 16980582645)) (node (node (lf 14429642899) (lf 1080977167783411747) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 131956428636256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766813) (lf 115458653700116) (lf 139103053766813) (lf 139103053766813)) (lf 16980599019)) (node (node (lf 121508719730843) (lf 1080949679992504348) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630403) (lf 1004413777510744084) (lf 1630403) (lf 1630403)) (node (lf 2007269) (lf 114361826410556) (lf 2007269) (lf 2007269)) (lf 8658034753))) (node (node (node (lf 1006739467) (lf 3350935) (lf 1006739467) (lf 1006739467)) (node (lf 90068884532267569981440010) (lf 9298023798844391161900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101206735) (lf 909824987639660594) (lf 15101206735) (lf 15101206735)) (node (lf 16040714415) (lf 8560280156475442823248) (lf 16040714415) (lf 16040714415))) (node (node (lf 7674566190327676371080) (lf 3260781) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 65424767508519) (lf 1135026961187029044) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 93467615510536) (lf 1777753) (lf 1777753)) (lf 16577880247)) (node (node (lf 12416458889) (lf 9150359758868735950864) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311917) (lf 9150666047623862812768) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827035) (lf 108862791794726) (lf 1827035) (lf 1827035)) (lf 68727329235005)) (node (node (lf 188431) (lf 119857237147676) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 1004400584578973734) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 127556637229126) (lf 16040911015) (lf 16040911015)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 90119) (lf 90119)) (node (lf 1564833) (lf 7896134290838605381660) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 1004418176765280294) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1908841) (lf 134153975529546) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3506497) (lf 9597722763) (lf 9597722763)) (node (lf 129205167038635) (lf 131952938975276) (lf 129205167038635) (lf 129205167038635)) (node (lf 15101206673) (lf 1004406083345154104) (lf 15101206673) (lf 15101206673)) (lf 70926084186217)) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 119858981978166) (lf 135802102669491) (lf 135802102669491)) (node (lf 189124053827673) (lf 111059801817096) (lf 189124053827673) (lf 189124053827673)) (lf 2039929)) (node (node (lf 972865490509791368) (lf 9664102416) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570745373) (lf 122610042732607) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010313305) (lf 127554489745446) (lf 70925010313305) (lf 70925010313305)) (lf 114852675792886373586534460))) (node (node (node (lf 1409359877) (lf 3457297) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 100059182432296) (lf 6509830161) (lf 6509830161)) (node (lf 15772377291) (lf 1004421475568648234) (lf 15772377291) (lf 15772377291)) (node (lf 136355549880550) (lf 15570141288) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9887652997285959254020) (lf 3359055) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103365704237196) (lf 8264979110216524578862) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929206034056095482002) (lf 122608700719172) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 7986896979)) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 9150566947541339553850) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357961242) (lf 103363488743436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905775554745)) (node (node (lf 14698127515) (lf 8855419019271705673744) (lf 14698127515) (lf 14698127515)) (node (lf 1135011022429847708) (lf 1004393985764278284) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 843877) (lf 11409391658) (lf 843877) (lf 843877)) (lf 1007735))) (node (node (node (lf 1543577607) (lf 3473695) (lf 1543577607) (lf 1543577607)) (node (lf 1867948) (lf 14362001448) (lf 1867948) (lf 1867948)) (node (lf 120960239353996) (lf 14966898758) (lf 120960239353996) (lf 120960239353996)) (node (lf 68727060930667) (lf 8560172056890246201400) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3391835) (lf 5301739535) (lf 5301739535)) (node (lf 30240126951443) (lf 9298276001523035996206) (lf 30240126951443) (lf 30240126951443)) (node (lf 16443449493) (lf 1099000918181838922) (lf 16443449493) (lf 16443449493)) (lf 68727329415221)) (node (node (lf 3691175955) (lf 12885426211) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648939) (lf 136353267253326) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567320846489067610) (lf 990868891083964428) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9445854497302006923448)) (node (node (lf 51129237020685) (lf 95667980976156) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557171361) (lf 747678908379611156) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876069) (lf 111063023042616) (lf 1876069) (lf 1876069)) (lf 1958111))) (node (node (node (lf 22541129293831) (lf 3309875) (lf 22541129293831) (lf 22541129293831)) (node (lf 126456052375686) (lf 1008900880973856812) (lf 126456052375686) (lf 126456052375686)) (node (lf 8781650092566125297862) (lf 884799) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449960495) (lf 7969903274725300846660) (lf 7449960495) (lf 7449960495))) (node (node (lf 9346855575561) (lf 3162467) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299827) (lf 13825065012) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003847) (lf 1099000919121363032) (lf 65426781003847) (lf 65426781003847)) (lf 8121147507)) (node (node (lf 12416376981) (lf 85771570872336) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311931) (lf 138555109113976) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 134150351650836) (lf 139103322218653) (lf 139103322218653)) (lf 16846250203)) (node (node (lf 6936696433977169445004) (lf 7084387479601361141788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 178125514752004) (lf 1004421474092253204) (lf 178125514752004) (lf 178125514752004)) (node (lf 7047274567) (lf 12617351228) (lf 7047274567) (lf 7047274567)) (lf 17249050865)))) (node (node (node (node (lf 286739) (lf 3178761) (lf 286739) (lf 286739)) (node (lf 1564827) (lf 9298239962830412316700) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 1044957720237375526) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 127557308317776) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981860438154) (lf 8265123224305089069100) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 50033618214931) (lf 909830485197799484) (lf 50033618214931) (lf 50033618214931)) (lf 13577380161132323209296)) (node (node (lf 5570224147) (lf 3178869) (lf 5570224147) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 138550679928886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 120955406614536) (lf 15101272279) (lf 15101272279)) (lf 66528440295481)) (node (node (lf 972878685320413320) (lf 8855274904083629555728) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 139101174472891) (lf 1004384089891045384) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095537184) (lf 8560172046994641551398) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 141304224719069))) (node (node (node (lf 4630683653) (lf 3195157) (lf 4630683653) (lf 4630683653)) (node (lf 12953329821) (lf 117653515960360) (lf 12953329821) (lf 12953329821)) (node (lf 14027415749) (lf 11945893938) (lf 14027415749) (lf 14027415749)) (node (lf 8255283307) (lf 8560118010396182773810) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246859) (lf 3244369) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 113261375242286) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14564352149) (lf 990900776048754758) (lf 14564352149) (lf 14564352149)) (lf 16577896691)) (node (node (lf 1243022086335799314) (lf 3359103) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 11511308765289750364200) (lf 119859653066816) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 138003542139083) (lf 115458116829196) (lf 138003542139083) (lf 138003542139083)) (lf 141303956283577)) (node (node (lf 14698111115) (lf 864776894657396764) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 14966423564) (lf 516151) (lf 516151)) (node (lf 942183) (lf 103366038880306) (lf 942183) (lf 942183)) (lf 2105595))) (node (node (node (lf 4765048839) (lf 3211559) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 16643981352) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 13959299135) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792429613) (lf 9003056044246666379320) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5301985295) (lf 3244381) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 927841584031383604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443285653) (lf 990906273606893648) (lf 16443285653) (lf 16443285653)) (lf 13724918087124272316468)) (node (node (lf 5838921751) (lf 15033172035) (lf 5838921751) (lf 5838921751)) (node (lf 138001394393259) (lf 131955757547606) (lf 138001394393259) (lf 138001394393259)) (node (lf 15101305051) (lf 97866467393556) (lf 15101305051) (lf 15101305051)) (lf 8389615723)) (node (node (lf 85837127537679366701088780) (lf 837755296490618908) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9445602264933595545760) (lf 9932890132) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852630117) (lf 120958627840056) (lf 7852630117) (lf 7852630117)) (lf 2105473))) (node (node (node (lf 1188972292462395396) (lf 3359031) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 57727112241161) (lf 9150404810258172526636) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 16375513151) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194343) (lf 1098986069003436100) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389073414974177288) (lf 3309923) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64325255864341) (lf 16107044916) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 127550597431391) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986798647)) (node (node (lf 14564139159) (lf 9664004112) (lf 14564139159) (lf 14564139159)) (node (lf 33539064438813) (lf 8265123242996786741326) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353181) (lf 8560136008302017871892) (lf 16980353181) (lf 16980353181)) (lf 2072701)) (node (node (lf 8117414155484147122316) (lf 105563585773596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1876165) (lf 1044916484390510612) (lf 1876165) (lf 1876165)) (node (lf 6912794663) (lf 118760409858116) (lf 6912794663) (lf 6912794663)) (lf 17249018081)))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1204357) (lf 1204357)) (node (lf 1826967) (lf 837764092583575592) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 12819185706) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13282196226605860044840) (lf 14093746258) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 819750793317351470) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512451469747699730) (lf 1004413780731969604) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1153054011731804368)) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 105565599039546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2040025) (lf 8560136001704948105224) (lf 2040025) (lf 2040025)) (lf 66528306077753)) (node (node (lf 6107144219) (lf 113259361976336) (lf 6107144219) (lf 6107144219)) (node (lf 106115557073053) (lf 1004410478170505224) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709890896033) (lf 101166478721066) (lf 123709890896033) (lf 123709890896033)) (lf 1153060609606975708))) (node (node (node (lf 13221568645) (lf 3326231) (lf 13221568645) (lf 13221568645)) (node (lf 1843361) (lf 138546787024936) (lf 1843361) (lf 1843361)) (node (lf 13624713357) (lf 12819300408) (lf 13624713357) (lf 13624713357)) (node (lf 8255266859) (lf 7969876243231931924530) (lf 8255266859) (lf 8255266859))) (node (node (lf 11611021453) (lf 3293523) (lf 11611021453) (lf 11611021453)) (node (lf 131403384971407) (lf 131953073193006) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443400389) (lf 1099000917913403462) (lf 16443400389) (lf 16443400389)) (lf 16577880275)) (node (node (lf 10537312403) (lf 3506559) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 138551351017536) (lf 136352328261814) (lf 136352328261814)) (node (lf 8191345281055680184474) (lf 9396125708) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141303956185305)) (node (node (lf 15944730714125) (lf 1008892084880736284) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 891789698409218060) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 118759201898546) (lf 1892581) (lf 1892581)) (lf 2105535))) (node (node (node (lf 13355786375) (lf 3162411) (lf 13355786375) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 1135026961187029032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 14966997074) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314407980) (lf 8560262131081817030716) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892722831) (lf 3318163) (lf 13892722831) (lf 13892722831)) (node (lf 133053390700723) (lf 12482723892) (lf 133053390700723) (lf 133053390700723)) (node (lf 1098997070428668052) (lf 990907373118521426) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16712114419)) (node (node (lf 1499287) (lf 16643981379) (lf 1499287) (lf 1499287)) (node (lf 7010609527555859234970) (lf 131956025983066) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853149) (lf 108861583835156) (lf 14832853149) (lf 14832853149)) (lf 8255332411)) (node (node (lf 85837127663781805736230924) (lf 963856087936040988) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 891794096455729172) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 107764756545596) (lf 15638241477) (lf 15638241477)) (lf 8658067521))) (node (node (node (lf 9731907717) (lf 3506491) (lf 9731907717) (lf 9731907717)) (node (lf 32438747504683) (lf 105564659515436) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434513) (lf 1004403883919212594) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943791) (lf 8117540278809540624454) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059465) (lf 3309929) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 1135020364117164084) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 7231754255613330292744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130775)) (node (node (lf 12416360585) (lf 7084324422609508073488) (lf 12416360585) (lf 12416360585)) (node (lf 35738221977629) (lf 8855446081551400173658) (lf 35738221977629) (lf 35738221977629)) (node (lf 778327) (lf 101166210285606) (lf 778327) (lf 778327)) (lf 70926889492573)) (node (node (lf 270351) (lf 9298023790048298139676) (lf 270351) (lf 270351)) (node (lf 12027736550504854511682) (lf 1004396186532397094) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 134153572876356) (lf 15638257863) (lf 15638257863)) (lf 17248821441)))) (node (node (node (node (lf 1204363) (lf 3260685) (lf 1204363) (lf 1204363)) (node (lf 2214830097) (lf 1116987273641295912) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 1004410480452206634) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117024664621465828) (lf 134154915053656) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 15944059559941) (lf 3244363) (lf 15944059559941) (lf 15944059559941)) (node (lf 12684992683) (lf 1135002771930906670) (lf 12684992683) (lf 12684992683)) (node (lf 14430134419) (lf 1004421477313478724) (lf 14430134419) (lf 14430134419)) (lf 140753663492304)) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 131953878499386) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626206978123) (lf 7305658327697637818380) (lf 67626206978123) (lf 67626206978123)) (lf 113643749955258445950943288)) (node (node (lf 6107389979) (lf 131951059927056) (lf 6107389979) (lf 6107389979)) (node (lf 864795044787617948) (lf 74774039224328) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8302034753247350751392) (lf 114360618450986) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548161054572732))) (node (node (node (lf 13221666949) (lf 3490077) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 12482723880) (lf 319523) (lf 319523)) (node (lf 14832771213) (lf 14966816828) (lf 14832771213) (lf 14832771213)) (node (lf 16846250187) (lf 7969840217733447778360) (lf 16846250187) (lf 16846250187))) (node (node (lf 6346382602072256233604) (lf 3178841) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 9150593962542034059310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482329) (lf 1004421477716131914) (lf 16443482329) (lf 16443482329)) (lf 16309182643)) (node (node (lf 1286293) (lf 327715) (lf 1286293) (lf 1286293)) (node (lf 33539064422427) (lf 117661569302606) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057755) (lf 846753703007846412) (lf 68725987057755) (lf 68725987057755)) (lf 9445854497302812360920)) (node (node (lf 18143888187405) (lf 7084324429206577840156) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601592) (lf 990868890211549196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 134152364916786) (lf 1925351) (lf 1925351)) (lf 2056383))) (node (node (node (lf 13355901063) (lf 3457327) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 95669054717996) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300615) (lf 15570108479) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 9003056046445689634876) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3473761) (lf 13892706439) (lf 13892706439)) (node (lf 33538930286643) (lf 1080966172666970164) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 990910671653404760) (lf 48934106587207) (lf 48934106587207)) (lf 16712114405)) (node (node (lf 12282159239) (lf 1135043453861691459) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 136354475212896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843421) (lf 118757188632596) (lf 1843421) (lf 1843421)) (lf 16980599003)) (node (node (lf 121506840682637) (lf 1134992876326256668) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 936830092729516052) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 115461338054716) (lf 1876165) (lf 1876165)) (lf 8657969249))) (node (node (node (lf 2885787659) (lf 3375425) (lf 2885787659) (lf 2885787659)) (node (lf 102816082665643) (lf 113261241024556) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948559) (lf 1004418177570586674) (lf 16174948559) (lf 16174948559)) (node (lf 8855513644349823500462) (lf 1099005860212736104) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 936828446616682632) (lf 3309933) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 1135039055815114804) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769431) (lf 97865662087176) (lf 66526963769431) (lf 66526963769431)) (lf 16577781975)) (node (node (lf 14563942537) (lf 95667175669776) (lf 14563942537) (lf 14563942537)) (node (lf 68723839311901) (lf 9298240000213807661152) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 114360350015526) (lf 1827031) (lf 1827031)) (lf 68726792364093)) (node (node (lf 86441664369572614215221262) (lf 123155772080156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 1004406082137194534) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 13288439878) (lf 16577781959) (lf 16577781959)) (lf 3195139))))))
set_option maxRecDepth 524288 in
private def p29195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168a7e6c3dd1f993f261998fc89fe717740c7439b845e0e6a767c57f1d9d3b761db8edc9fe317543714fef820601641324845908a07fa7f6c02f07d53fae74983ea9fd304347d7483391ae20cc0984fe78baa18847f2c5c10dc53f8e0ac8fa9030d22f647188bc90e324744384fe191e60b3a7efc6730d313f760d281e69fb7098413180130b6e092a7ecc6cf07d63f5e44a89129fab042c7d74fd3866e3f4611a83d09f9f3d544894fcd80c2180c2064fcb81ba036401043eb87aa0faa7e4c3b70df2055c1894fc78ae61f8c2c74fc59ac2378c0e28d329f8700d47cf85b704913f060ca81d09f7f06bc068821c9f7b088c47281d11083222c4204fa784523e9a7ddc23303093c5e3b08358839f3c5c0e745938ae6164a7dcc5f90c493ede337866d0b893ed61db8157061d3ece46e891b923a246a475c5df11d53ec63d887b90f2d3ebe1ea802f02623a4c1f54fad834602b40f34fab8fce1e627d4c57f10a23e7c37f84f89f4f15cc3f1858f1e1a0f0a1adc3b506b53e96100820b03093e8e104821703093e867cc822b041607aa7cfc05504cd3e7630085fd0f993e6e13f8358859f090c1674f99845606127cbc76106b53e56319824105323ba2781c7e71e053e4e2f3804b0c2a3e46037881591ee235c40a4f8f846606327c6c15706293e2e1ee85f708113e262fc82629d7b1a3c42ecebd10b93e1e06282b086bb0ed41ae4f85876a1d841ae4f83834a07b27c0c643012e0a427bfc7d10d921e0a15fc3b9057d3df61d9822f07953dee2ee824c9ef3348469382991a6d3dde11f804904b53dd62e686149ee70aec7b8c67b0cee17127b7c4df0a093db6120807f04f50fb614d83ec87a71fdc1e94f6b9a0203b46924f698fa61e0a7b3cd7b04de37ca7b2c15909ed3ab61ec86391d5a3d821f4c02d07d13d8e100820b030d3d86120808504f53d7e1528f2c9ebb1acc26943ed8ba218cc1ea824100fe00b413d885707d9225646b88949eb70804105818c9eb3177c020824a9eaf17743714f5591ae20ca7a9c03b04893a4e44b883590fa20d2475c041049121662df85c10ed921463018e92904f1fac3ce46ed88f2089c3ef85730cc60ec4062833911b2237c4988909108621744978827120e3d3c15880f101e61a3434782750bd2012403f80250c66172413d885b10b2235c48a880711d6214400885b504b2051c37681ff0f5a06443a5835c9ea31fdc11e83d09e9f198c1d880c5055d0e6e1cd8f4d8fd60f427a5c6630c9a1a327a4c7d707813d1e2b987df08f216427a2c23907a13d0e1ea83e98ba20fa27a0c07f1ddd3ade2e78eb69e7f04144164f3d8e561ce43e64865810a09e2082c92310c903fe082820501fd063e01e824a81fb08cc06b80fc8317062c101818e9e7704942534301875e0c0279cc02907d201ac79bc811111d3cd62ec82489e170eac7854f3380520fa2798c3dd00b603842064f2f860a3a4a796c03b04913cae43f8f2992622172793c5730b22073c792c8db1e4724ac41d4f2182b2063278fc7df0ae6198422e8f1d8d1e3af4453475b8eba1d6c2e24f1b87660f4a78cc5d50e66188278bc1fb01e13c5611c81049e27198c3474f118cc60944158446b8b0203842354f0f8ae608a478585911e1b221c470c8e311c13c2e11483c49e13055c11a833103193c1e3ac819f06853c161da87691e0719b43e64f018afa0ed43b587cc9dff1afc09282d89dfb03540f8c23901f507be0f7820103e13ba62da8ee90cb13bee174810b02653be62f7804f07f9204649288109def19cc34e4ef5809601ba3a4c7610f991d163a487b10e893bce3f387969de31de432c4eef804a03b40514eed8ffa2232775c5b51dd323e449188e69dcf18c432a4ee58c660a6c32a4ee38ef616a2418c22b031120164498805106204b2770c3e90cb23b6e44888fb922a23ea42bcedb10ad3b7e40289110da13b76381816306253b660448ed8913b227476dc92311193b660438ed782e2059410e4ed58ba600bc1f64ed38d7a1dac16d4ed1821a04ca767c70302c613da766c22303fe163c421893111b13b2e1ed86a3021a1262412c0f3125224ac412472d920620c2392c7250e5a1f32764c47f0ce21a72763c673057d3b163af85389d8717641234737811602fa2d2c57b0b491ca639487370f991a7e2fc865b8612195e02e82668b53196c2d486568d371a6c3d9869e9d8318c432c4115822e045410e48f390ca248c487484d8c2a23cc426446b8cfa11aa15ec3b905791e862c0867d08dd1e7e3cf87af0f41214e2c0846a901b20344294ebf8f5a1a3c4978ebd9262241244cc92311391ff63fe88989d772264479c92311e53ae649188569d6f1dec32c4eb582b2087245ac80511693ace2f383fa91eb1854400c80111e93ac630a85af0d953abe38a8d389d5b106c404885a9d57227449188f891471f4c347484f924a213a15cc3b90571202640488a29d53248c4264873909a248c4394ea7922a2162752c5e90c293a8e07a8ea191be3a7e48488269d3b05740b080209d37057c0ad80209d3305540a9802087a30ecc1e84e978ebe069c29c4e95818a03ca749c06104cd3a462be847f084211aa747c8751262249a1e1c3ab07853a3608c82d89d171ad416c4e899bce1a246f24e879b7a1a246dd4e8580b2017410e43e787aa0f9a741c29d05323482740c2290781) (ReplayFast.packedGroup 6 0x1d7c84dc1a720bd42660d3905ca12f02ec0a181e8a0071f7c8018f46a0cb1d7c832509584260612849ce9b0629424618c8184a11f033c22e508d8cb201bc40b8900a11715147785045844215148434ef1844611e40508f47208a237c0fd8e9f01e11bbe3a98195075a15143ea82230ae6236446d88751e46240c1a2834303a2074c3c287831de201fc31986a50216195447c8eb9020a212413c82cf0dde19a44735089846603ea843c479208542160ab8312a07b198481e5083818a42061e1904f01e141fe13f82bca0fb06c429d507b9e46211283cc3df088924b6420892ca0ef067c3ac8344a0eb1b643cb5073833e14a2838c2050426061a837c05504c941b62108536a0d7400c1fe50698bf20992833c2370b45419624d842ca0c7198422d5061832e150c3a88528a0bf108429d50458446411282ec22b027e07a2816c42108d524de3a989370cc609dc4828f2910ea40b4157505b83063c6a82cc42120af06c43b5853a8f4b02dc0804691868a09d415e468b8d221e9434550558442414e3f083c2a0a33d64225504f9052221a826c0d50579412e3f183c2a09300d412550478dc21e5a822cf471e4a074a821c7e3207e0f0a820c18b02ae0cda81fcf0d07f940f6063845aa07717543125039920e1a3a81bcfd707c940d67eb86d2a0671d7c29d490d91122432818c7fb111940be01a8ff6a05b07ec1a2502b80ee0912814c05300f1409e330868ea04b0ff4811c8e11215408633982bca03f19f415e501d846e406280dc515046e404280cc5150b41405e33582b0a02b175c809c5f70c4940462af85a0a01f0a947a9500d81e63e367c6868ea0173a7c41e5009916a224a803c7510a4d4016109818ca0071e14800c90311b53ffe7a38ffd9d4203ca1e9c3b307a53fee44a88469ff300f47fbc5d904953f666e98d971b860fb4692405380a2014c10e4ea388f23a8c7a34fbf83fe23b27cdc0f10d1a3e36415890c9f0f174c7ec4f73896a3b3a7a5c0af00413d2606380f29e8300d41224f398faa15142c74f3399e6344c14d8cfc9e4f34d4713829b1b493c7e483868c9e1f19cc15d487990f22392781c27506893bee09286bf05b53bc63c185cf0f091bb61da86ec9d9b15cc7664ee187aa3b82758c5cb1d613ace1db8f8c9d5b0ee47b94e9584463c9a740c3d51e7124e60138130926f1f4c7a549358b9e3bc2499c3ab1e1d24c62398f1e925f15f47df492b8eba3c0a494c0851d5924961d88f8692470ee47cd491d87563d2248ac3d51e65219631c886492230a6c7a049098fea1a72471c3d71d65235e0178efa878b0eac1e242af87620aba13dc24104f509f6120827c84f3090413c441f87b2107a2c8c2251d290ff62b9859087ef0f5c1fb43af87ae0ff2181c3af0605096611f825884af08fc12b425b847e096a158c3b105610ab61d882ac88370f6420d42d184860b42464c3ab1d010f061d583c0877f0eac1df43bd87560ef2445c02f07cd0f961ea83e4892f0f6c24b43f987ae0fe21fdc3d707f50ffe1eb83fe89270f6c249449587b61252292c5750a4914a62ba852888b715e422d4837911620da444c88b111121e6445887890c7222c431482b911620aa0ffc8e303fd20fe471883e9157238c455487d91c62322414c8e31051054643e8150802321f4008487b90fa21ea411c87d1045205e43e8816900f235c40348d391ae234a410c8d7104122de46b88b6920f242448348a9921222a242fc90910bd2156484885490db247443648bb923a22ea481c92b1251231e49588c690d724ac43548e79262239a405c9311015231649888c4914f24c44534875926221d2437c93110dd23c6481891091a3240c46848c39206230a467c915119d22be48a88ae913f245444f481d922a2072460c9251181212649188488ff7248c3fd48b1924622c23d6c9350f5923be49c87ac91db24dc3d648e992661eb2473c92f0f5917c647885f08b6b23b42da484b91d216d2424c8e70b69211e47785b483ff21240ff4843908e07fa41bc84b03fd202e42181fe82a320dc0a8401190160042403c8070021200e40180108fff1ffc00847fb8ff6004241dc2230ae6164446d892b107606540e889290ea61e0c46c893110ea0ba41a14ff587be3f1e22f844a86870eb41a14345875a0d12293c5750a4d13ae2bb84ea89db15dc27644ef8aee13ba22cc57908b111762bc845c88330f6420c441d87b2107220bc3d9082d12661ed84988b1f15cc2c7458b8ae6162a2c6c5730b193e5e1148fc69e2f0ed478b4ec58afa3b121e9c23d07a53d962bf8f649ec30ed47cb4f2f8c063cba7a3c2271e8d3c2e3f18f0a9e7718e47b04f078d7e3cea76ac3d51da93be61d68f069d8f0f5c77c4e9787723b1a2aec55d1d2d14d601e824485770ee415d42c187720b02237c58108dd10b62be853487bf0f7c21644698b0211a2233c58108cd11b62c0846c86230edc1884315876e0c5218bc3b7062d0d7e1da835e86b30ed41ac4357876a0d5a253c3e1094d102e1ee840a89f715fc27d44f98afe13e227bc57f09ed0c3e1db830e86270edc189440d87ba1032204c3dd081110161ee8404880f0f7420344f38afe13ca27ac57f09e90f361d983cc879f0ecc1e743cb87660f2a2d0c57b0b413a463388e908a7315f429c45378afa14da29dc57d0a75167e2bd859e8b3b15ec2ce45a38af6)) (q (ReplayFast.packedGroup 6 0x487647b921b912a0f9290cc8f111f9485e3ee83c4a42b0ba490a41339fd604ca90ac5d31fa920ce085802f1065435e11290d6901b203444b51db8bee476a848c1292121483690688ff0cb1484e150828aa42318cc32a520f87d63b6c32a520d912a3b52905c3b5076e471a904c6330cb20dcc79d5207876a0edc89a52058e2e1b3a901c63312694806040851d083901b603691ff902a184a8fec0810835216e42d882123852fe65fc83b9076e3f6a8fdc5c305253cde01483eb1e6e01b28fcc2710052479a42bc85707d547de8d2885d124947d638b8af0a3e7170c37151f1809647be8f383eaa3db22541f551eb80fe028a8f4c643012e0a4a8f3c897102e01ba425c84b0c2947963198848a3c718e420d51e182160ba48ea8fcf127147562e582e90d4a47528efc60300c209a21fbc5e707ed47763448654a3b713c48ecc0570815475e04080a6a3ab1c5436751d3802a0a4a8e8c3b5076e049435f82dc85170ed41dc828aa39f1a940858833064a47360988fcf0d9d472e262818ca12308541039090a39308541038184a38f1ad416b51c586ca2b828e1c07f014d470610a8207030d46fe4e889cf06ce277a145c08b051546f62f391bb80960eba8dcc5e71ee946de3568113092d46d63b78867836a0e8a419c2cf1066219a8d9c3b5076e0b5c16a85bb2363005c12551af8d4a1b3a8d6c74102f61cfa8d5c0352353177412551a780aa09828d2c6630d1924761bc891ca3470eb43a988e6a3434684571836715ad46861b68379162d467e1b3814f0de20b1418d8301123a21bc43f519d8fc242061129080932f46744cb8b4308ee26724cbc47908e6265a8cec99f168a11d45ae50d193a62bcc1b98ad68d7b1af486847858ea61e12140c0211f960a028cdc23702b216843d884f8905b20b40985199819e434a8cbc159030d46563d887c10d3144b629f87510faa088c85b8385225902460488087088922a611380c71152164a8c9c23507954646024802900de3cdc1f3518f83621dac29c518d8fca1b743a1512f8faa44ba8c5c0d101a60082871c07721c5462682783c4a30f06543a983429f0b0e4c7c2518587261e728c1c701062d46063ea853f07f945fe11885a0a0231fbc80850ef844e11d4877517d8de2053c181517b8a8a074a8bcc7f11e3545de483883ca2c7458c5b1501988e6280248fc223203107d63749171123e238445e859303ea13b2813c60f204d45d60b184faa2e71d4483551718dd21c8208fc123023e08728b7c7b31e3545b61da81a5043945ae0d2835ca2d326845b18477168d459e2b580bb07e2112a8b2c13f030d458e2398b46a2c319f4070846ca2bf174c1f58fd70d9544860a79120a2bb11e45af5109a2120faa825c229209541ce3ac9072a13b156484e50dd96be268423a8b46a03306543ac8541068a40640e9462991ce4372313c6270b6e18a2855c663018a20e441e8f291d3e241c855515b8b7200548acc3df0891455e85b91559d4203c28a9c0dd04ba0afa8a8c1390282008286fd0df01e1453e01880bea29b126c27b513ba27606ac16a514b809209628a4c67d2245451e1098316a2773bfc89d82d6a28b190414851438cfa1a428a0c7510f0944fe80c81d0a27b0b6c76986bf0a7144ee35e85389153116c45488de9f0702f41c88f82a2730b141a15137858a2c8289ac11905a944ce0b184f8a263056427c512f8b1e44b68008782a25704fc0f5506b8faa41aa894cfcb057d449e2b58397218b02f48625125858a36ba891c0e1057d3d2e2b5820b02aa054c82e90971e9544863788300a23f10a40d7853aa237108488d511d8a1a13e288dc7af0f6614ec88cc20d10a52c9e3a98751164d402e079900b03a124b649681d2a22f154c82c5019907e21da801c54f20313c7e32684790faa3d1c80188df0f523c7a41dc54510750a0614082bca22b0d14294887d10ed212e400884aa183117422d85e7218210727aacf5510b5444e24d8ecea223180c030840a833306641a150b1871642c2887c27f203f038480f510d8146442e4118896900f201c42d51098c2a441e400888ea20b00cc0298020a20740042c7505f8ebe417a880cf2303a543fe0ab8188a08708a482150fd8bba091a83ec28f0516190c83e50fb848a091c00a85b9051d22ee45d88dca1f3231c46d50f7a09e3c2a87ac3c321e7074c878c83f110d43be06380f0a1db16e479650eb8fea3f42874c7bb20fd439e12e82d3004143962ec8624a153065485441a18342068c01050a986e642a2871c0750041438611c8f4c83db069c0f650df9d3e210a86ec9050d19432633180c5115a229c4158863120a3d3c86480f0a1b71ec43dc879ca1b3208c48050d78fae0d9c84050d58df61f32869c66b08b5434635c87cca19f1fd41e850cd8cd60aba865c03d1ef5432614d868ca18f00f412650c5827e07ba861c88711c2164a860c809108d42fe3208292a17b126c29c87b909ed42ee13f907f041a3e1285cc37f0fae0f0a377c3730ddd42de2a290b58faa0ff2859c7eb1fa142c67e890af84fe1ebc3d9835d041a41fa856c8df120e3a7c46c8f29018a198c855cf13124a09bc079504586fe4112854c75306893ad62bf8eb4a14f0f0c3c290a592062202851c6071fbd428609e81370041427e45588ec9e43143c790481b814e1854400881a8d2303040fd8690a13b) (ReplayFast.packedGroup 6 0x90414d863307b649042188c9897db4a0c5f683d50b92090431984c107d2223442485e90bce4aaa5f6c4c1184d281e8838f7492bf2e0c6329283140e257c60f802d185217241f5889311e22fb46518ff31859328e3bc86ca97db1a848f68c251fe61a8c63a495f970631944af86a123da2fb47f98c74993f0ce41f6495f998e281c5c18c650b921ef43da87c31fe61e5c39f895f193e4aa4658495f8c660a6c12085c908ae328c654877912be3ba2663cb83188a31945c184af17da331c2e48c9f0d42131c66e86ad07da320c19c929c998f31942f485e7098e4a9a64fc3d50c66090460d4bed8c6609042e48bed07aa32fc6588cd90d46306e7fd83e897db18cc14d82410b92327422b8c1b1945281e5c18c650b924a0c50384af098e2fb460f8c9d08ae328c6548241053618cc60dc3db0ef21a8c7744beda506103c5f68c2d0e2e05ec60d4bed805a0a6c64f8bed0c660a6c03f802d0b9215ec2b8857d0b023b845f383eb0eee1dcc373888d112e224475c882311f648d413c91c323d6477432a83ad0a861514062868316de427c8694bed97da33b264fc29b005a12bc65f8cd90d462f9a503d28318ca281c38a8c27193e338465fc3d524063b6c1f44bed8c661c1c2e48ee117ce1dbc3508f56940f4a0c63a8c1921960a542ee8c650e0e1724120863317da47b4371876f0cb223e447f889507ca327422b83db140d2fb63508c45005a2f9e31982410b920f541f5888d1122212447d86090ca92e0e2ef818e96f7225c41191ea940f18cc75c8849246a1ab4351833918f64a7c654452396f615045bf441188222f4429184cb005a3112291c52318d9202688580a68a472f442088523099a31d2291cbd11012148c45ec2950a6920263188c4c8c6b4a944474523989a1ed42088bd109961f1c34c8c65096a14f404d821b0af608242c08c4524ae148c344806524e6314a291c0810b920fac92b888d112e22443448899104623ec62b9237083a48ec0538eb70a46031c10f900a84af17a4024826f04ad1626351877b1f2914862e683ea8a3f08a43f183c51e1a3e5a276c6810915104604d8c6504120844951852117da2f740f488090822136a275c04904de01ba208cbf517da2f542e5802d07d6223444c80810136082410881e909fa10442c4841c882332242e5802d07d6224c478888d0ffa0f645c1857f0ae215f428e851f17ca0f847838bd304861a945f387090e22212431a841111da22f450384eb09da01341fd4a078af615fc2c08b6b0a82281a644c57f0b0217a42f38bc917b33f345ec4be78d4a1b2c3bc8bf290132fd463287b50af61f0c4048be70e7e1c546448c93940615045af4c898afa2d62404c5cb09562f943518c8917b2179c4044c898afe160420285e11013003c2c4c63117e5161e2be8581089e2d02290d2a318ba4a6c2c384c50f6a1f0c39f85208b0f3174951929b0b0e12e463284c50b12172c38a8cd50d46319464492ab0bd22022644c5e71013003c3188ce48b1315ec2be8ce719ba14745aa857f0afa13fc5a5458798ca331c2c385210e2e1c54644817b197d161e3da87c3235914862bd857d16b22d7c2a0813f1405138e1379190891f123c1fa87fa801f14741ec92011142202445a8847001e126222bc57f0b0217a42f38c011f9a324a22ac57b0afe15c42be8581168e2d7c5ac8b5108ae11542c485870a42147c27284e31f7d4aae2bf858118123f3465652a98b9a16bc2f485e7254e00b42bf858107d6224c47886cb0ef2304c7e68cb4a54f15fc2c08c151f9a32da8f6c57f0afa47b2658c57f0b0217a42f38c0d1f9a32c2951d2a317a14a964008610a547133c94d52a186763cea94fc6b5253b046416d529b8136112294cc5dd252f00d4126529585364a4e8e1910b1e854a462bd857f169a11cc5a74fcf809e17bc1fd4ed18d463f3c76848039006227c91b528f9f661c8a946c29b23854a2e44e8f42a5130a9493c52878afe16048bf4edf9dbe224a901c29b24054a162e184a6a50715f42c09281812e190c1ef527f8d6a0b6a80cc697203149f6015810d07b620141f45163a2c62d7a273c4e909ce115c22a8fbea4f71cb4066c8931115032e06580cd0ff549e62ee8f2ca4ef15fc2be925ca4eb04c47e7cfcf0da1433606790cca4e703ec2455271a4ce0ff2937c50311832304447526d8fc21984112847724d740e41e252698fbe11e47a39267a0461a3a932c81d1005498e0248e80a4c31f841df5039a072221292fc04900dd47b608d84a691ef47b447b52278d4a042c1f5888d112e224c0828835244d49761f08f06a4b70b84098517f80ae101a2b3c7e90ace45fa92cc76b03620d72853c7d70ea2429a92bc63124ab17449075253846a0cd478d52519f661c8280cd01913f1493e3f687468e931f9c3a44f3f82161a9417481311e7e0b42926d1070c25492e38e826d0c29492639e8624a48f17e491952458b621262921c7c10d2d490677591dca47f0bc40e28ed0a47b1d7c216523b8102028a0c0c18102de087291bc081246d48e62f3804b07f548de318841aa46b18cc14d8f6ca4670c1413352318bd2452a917c5e70c29213e42787fea45b0c1416c51758e0645d2915c285035a0d5a914c7e307f9489e47882d111ae0dcc36850f5844243d2912c1130d5a1262911c00d05a148863198658a43f0f14490c8891241))) (q (q (ReplayFast.packedGroup 6 0x15f42c085dd2352091c0098015053e0af413285bf22b10ebe14f82bc8197032c61c817b17a2043439a808300161ed410483d117b200bc2e683eb112e20d47d7812d187e07141728bb08383020c5f085cd0c0e070427491ab005e47c45c541c197c216242e68607082200ac1f5888f1002185430987d9112e208c40b888d11622264065810d0252020c27e857b041208442c085dd2356091c14a8ef5097e2e740f481c708a226cc4db80a90cc211cc45440cb895a315a041c5dd009b00ec125400f84e246ac5c9400b8c0e13a460980cb180e2f840078c010c0e2fec2e683eb111a01346048083181a12fc60a86a30382300c44b88350ffa0f5c2c48631141e21245fb800b0486238c5fe844f180a10fc2b4856b174e48fc5ff8347053e0e9a0e0cbe107ae16249418bf7141e304a041c00f019604a429e84d917c2003c600860717f617341f5889111f6225c41a888d116222640658c0718522e142b883af1806147424a84990b621aac20e84170106304c09681c109ce1a1c3bb8650875f003c3038c0117f617341f5889710460ebc44888fb111e20042c484330a463014609862b0b72170c34486510c221dbc38386e2875f14f45d381c7075d114628e924524010ebe5d38c1308924a0c9468bf6801f032c603804d1812162426184bd182a30342e586a3075e10f45d3842f1806304c318800e875f032c603804d181212f4606812917c208241088607180a161c6018437174e07a40e387c70f6a15ec2c0901913fd032e0268c09095630042e684ab180215fc2be83e11e0e2ff461484ad17ca3052026cbe10c0e013460084550afe16042088bd1174e12e421b8c071806137c59f844f087a3012026c60709d2181c5fd85cd17c22e141eb85890af615fc2b8858107d6223444b88930ffa22c441a88f11186308c6068c2917da301c26f8497092a252c59f8b4d075e1a9c3aa80cb009a04b47b7871b032e088c0ff880b11da236422883fc97db15fc2be83e11e0e12cc5f64c298afe15f4086810b180e49745fe4c238c0e2fec5f085cd07d6225c41a888d0ffa16242bd857f0afa308c5a58b4d075e1504613c0090259308e29e860717f62f842e683eb112e20d409483e309fa15fc2be84df180e0f847838bfd09b6042c6118c2703924a245ff4c27821604b2611cba7038e04b25fdc02f09d12fb65fe91d51829115627e81290f6a15ec2bf820904221f0c2be860717da303422a8c03086e2e9c0f481c713f627fc4fe84ff0a7e324c50286dd0e7d2fb65f084fd0f6a15fc3e1860709921cfc5fd8b510962137c603445597c22e14094857f041208446068455182a2fb425b8ba703d2301c0e384df13f5115627e87b50f86181c36087150e7e11525f6c437180615fc2be8441181a12dc5f68c06983f042c3528fe123a92fee60a871518112fce13f8f8497db137c28e8b4a97cf16ec1254b8785e22e1a5f2c2e91f5d2f862bf8581188e3f345fd4bdd842e08240c34bd9860a0cda5e9c2ef23e92f2600e82d88b13179c2f08588970f07243be8ed092bb05ec5e848478dba0ea2417c811105d1626623857f0b021012045c08b051d161e28e85868a4715f42c0808d07bd13a65f3803b2352114c5fa845309d231942e58c8917ce148c3e387b50872110421f8bdd17aa2fcc34b8be107b218c434485890afe160411f895d1792113c5ec4589a436211a274c57f0afa1a8c3528be524ba2f4a229cc6517ce148c22985c90b9a110465344538a4612d45f38c650f8e1ed42bd87c30b021304266873f087e1a5c2298cdd19aa332c38a916288a7148c5f3845307b61f0c26687b509821cfc63287c7043615ec2bf82090b0210fc34b84e9080a101c2db85e100ae3d7c86382a10206265c6688cd31922162461144e9995632d465b8cad0d121c545b144538f86148c26687b509821cfc5f381e50a7a31943e38bed09d2137c6738ce5087e1a5c66684530d121c445b1445399ca2e1c63287c70f6a15ec2be85810d2e33343448a01168a2d745ab819708a63b325f6c4110f8e1ed42bd857f0afa16045a889fb167e2d2c5a687db032e3a54238869725212f9e2088bae964f089c7514a0f848217248f2452388221ef43da85230f2e1e742ee8f5f175d148e2088523175e403c6368c3f0efe3172291cbd1082231943e387b50d3214d414a857b0afa2ebc6368c5d054a0a842e48c3f1832283c6268433017a148c6294a0f8c663b0404288f91d72226479d841d06761474619895fa4ee315a291c68908af148c507441197a2319463685c908224a0c5c1895f096a307c22b8c65082231b45c1895f183e2fb459385c9005a0fac4478801112623c494184cd185a1c543658be70b5a3096323861097cf172401683eb112223ec01e92830862308c8ee829504892c9e6328c6d0b9200b42088b8312be2fb41f5889111f6225c411888d1d720f5460f84fd0a7a1ed42b887c30afa090403f829b0c6613345f3923501463b848e1865510921cfc1d68339164e06541b9821f0d061a1c2f281d1108223ba60fc4b50b924a0c2d886a1183e00b41f5888d1d72309435186ad099a320c6168119246a0ce416d4c258b9200b41f5889111f64a0c612829b23ba10c46654bed896a2fb461384c119a9309e35184cd0982339a60fc4b5193a1a8c2668ca897db12d42e4928317da115e60f8457193a) (ReplayFast.packedGroup 6 0x4bee3a881970a86149a43cccad10f242a28f6d1ed06ce0dfc4f551ed94220d9459449bf893a14344df509f8fb647b2800c7db09fe427c2734c058416084c04c8e9883f330140fc8342932b40047bf498588ea2caa12cc995070a2612027c04f04b14be610185a0a2e30dac1b689f6923b1b243e8822506522474490917093e314fc4f852f78452164a920c7bb0f660a943cc40a58fb61ba427f80a48aa315443cb4989809e49024b5c96b06f20dfc4b1496b92d60ddc4c452f5a5622d92979c553094e135a08dc11b09a14bc61b689e8a0eb1eec3d99074a5df134c26d92ed8d663d5a975c36b162d440e2a29102a5d30a1404c52e78bf61032972caf315da14fc57552e393b2276c29f89dea5c3007c16d52a58bf610128b1c20322c519fe2db867e9ad739146b582e91c5907363f081cc967327dc2a08b3887bb0f7495249ed86c60ddc1bc89eca5bf1ad495552dd89fe2ac296dc0b701fd4b66153835b05254b0627f8b2c8cff16e433f50f18dc21dda0e6c22106ee4b0487881cca1e708841bb90f325814b5e1af83a281131ad47ab40878112021c10e52d58026005407152d382420d2416a52d180b61022928c63d051d44861629120a047408c92852cf96c613fc5a752cd85b60c5a955d2ab09ad4b2e2a9842ca577080c95d52c9832e07fa81fc553231d3c462a2903f1e214b1e01d8736a58b09448be52c39156221a960c22106ee0f0295fc22708ea164a95ec5c10b8619fa796c56f0eed0c467968249006a03fa0afc3130622057c13250e18f761ecc87052bb8426040295cc37714ed4ade10083d0a5631f4411192b0a56b1284210842ca56715a43cd52b1870a1514364858d0b1d249e8d1875306e6249c3c1513f996a0dcc0ca913ea55f17cc30f494b8cf2252a956c5170e851276286849c937f0f742e243e1870a26fa0b0c4f709e6058420443dd87c20f7427952ab87c21afc2e252a9950a11cc53f52a78d7e135a952ce9d09f1127624e8f64a547069c0f4491984462592435c2c50dd60bcc435886903f24a8a435c2f310d221ac43a891906861e8c38f52a390de301288ec15922391c860ac850d2299163646e88db1236240c39087a71efd15c62b8858ca537023c147529189121a6a947c56b0895440e88187849fdf41bc7f75265a4ca029a946c7db0b2549ce0b183169f7b3ef41fe503f9e4a163a2b8cf250ae1213e040884e8b3b153c2ce4f97840214e2408c54506fe3e5a3ffc8110ffd23263f1903f1191494e3ef8592a4a31f7c2c5524d8a2a15842d052458ee2239a920c5ef07fd48fe0b18314a3bb04848ee48c7918e22028a0c56b20b907ce0cb892d2281075e39e862683ab07540f981d6a2cb126c8c74fcd8a2a459241dc7d510753cc67e68f31057148c620480dd0571487690e8f74a4373bec18b52058ab21e5a900c1b106bd47de0308264a3eb1b245b151f192421c8a8f6c6c924a2164a8f2c1b1034e0e9a8eec34905b5473e2a9849b09a146b616182f2a33720347605187866a189a8bdc0291edd430e11490c2a2e70d3414851658abe1e928b1c21301f53e5e7cb8f0d1191430e3f190c3119144ce11c8f1aa21317a480550e18ad21e5a869c0491e6d42e608f84a6815315640d940a5a51e164a001c0a90006029285bc0571f15427e7d98592a13710fc07d509781aa0ae2845c201041a03ea843c029112e205c039508380ae102282fc6a5208f042c1685019a49a0faa232c46517d92f2600680a6859f042c1674305860a2f249194917922e1c82808c5bb0b6e0c14919801d05b9402e2e691088a27144c8084fe185de473a0fac4ff03e93dbe2e88ee09e97172c9024ba7844a2e9a651c5cf19453cee29f91729e43198c8fb4f11844645ea783c2031e9524de1b889369da30894841483b86da20ea766c5d107c924ce11389328d4f15043534ec18b9a3fb260fc2e9183d1d261da87489d4700ac91f4ced805a0faa673c56b212d33962b4904699c30e1c8454cd9844e421a66ac3b11e21308e14d8c22999b1fd478d4cc784de48c2287c50f233532d61b991869963088485c4cad844642da655c55920bd329e11b8f20993b156c84d43e987aa0fa2432c24110c923263f188c8992300d479a45a388fa168a229c12908a515762be855c981f002c6074c89840208340804c478b9a2452614c5df1ebd308e03f863304f1304e2e983ea981b1c0c8994c098baa1cc47dc4c078be617d43e64c018aae3002602c6eb0601300e13f92589803126c0d3853897ff08ac8b24bfd80be101a5fdc20b040607a25fbc63b07bd2fb62fd840897cb016c10e4bd9818e11d422c4ba7877a3cac4924b9d8d7a0b6a5c5c58101ae0872273c4ff09cd2e1646788b293670e64870494b8cea17122d1c54f0842446c2d18201040a14ec3dd88529267031423c91551e8d22a63f189328fef031c23b866108b91e9611e87f70b4113b691b8631089a13b432a47778f661eec3cb47558fca1cfa38dc7f124a51aae24080d704721e92353c1970ae1161e11181d08ae3088c0e94523871e0e6416a80170489139e3ed917088ab23944448f0a859f1a9416744518af615f45aa89fd0a8a2d6a007c60709d246ac007444f86620622208c57f0afa070635984a6801f04a40078bdc81971ad4371400f801e130c622400f8382003c065800b010612fc1f187c70436)) (q (ReplayFast.packedGroup 6 0xe649cc53dba71a30329ecc5cd1e6d425e06a9097057a087433d86569e3f0e0c78f41f986da07e29ebc32d1e154f563dd87c70f66301c78c52678fbe487c23c9266a6771f0499d83149cff17442e685d31cfd4f4e2df85b90c414f4660691f7247d4f3e1dc87f30ce61f329e6cfb70d3142de22f90b6a79700ac0e280a6a79317a430953c78e6240ea9e2c32104a235da0e5c1cb1a3607246934f4b87ca3f5c7a553c3848201fc3fd482f826220bc037510da21a24529e0c4df237921a63e387b50d311d5636e875483f30c7c16287530d9207e443482f290df1fd434c41f990de21d40fc53bfa43e3c3498453bd8dbe1b5c2e253bb8bee10129dcc559223d1bee0d786faa76f0e5c86753b18456061a496c92d0f050f2e28a93b0847308e41e5459f896a3d9211dc55f0476167a9dac7b11ec9429685283c2a75f06c43b5835aa75b0cd41e6511992421c7a2cec471275a4ebc88c859d08e24eb49d79119276a1ec42a6914d0406167a9dac5790aee2cfc88c85a3275d1bee0d58020894b1d8c25285c5084e10b2252c4a50df544662b9857922322d0a37dc6fb02c14b2e21392caa2334ebc88c849b0aee15cc5a65119a75e108423893af0aa644629d9c42110a54ebe9d793ad276311c42af938ea75f15d42b98b5489f7119c23487c1042613ea88cc42d0a6e1eec88c53ad8a1a15dc2b9851516991d8e3b187670b894eae33888528c7317d437d85c4817f00ec05f441f805a2eec44e83ea810b15e42ba80850c72107a9d2c2ef1e954e7620b939d0a8d3b8e14e8ee2977b224c1f24bbb8af215d49d24ba397762e8c2578bbca753151c62d53a78aea15dc3518492970b15d42bb86a30a8e2e1424945478aea15cc2a350098aea15dc35190091e85151e3bc8546a013402424944178af215d4318841687ef15e42bb83f6a74b020420c53a3838e12545c28548a743071c2a444958aea15dc0868494a73f10649cec89911990fe602583f8a7371c7430c535b8ade4d6a9ccc7eb07993e3e03a8f8e883b18c420e51f9809247e245dc51100e513be92988bb09dd4e5e3ef83fc8ca71dec2e78652a72b41242db906e919308a44645393806a015403c5391876e1be43e6538d80c24e329c7c2370b3d3a1630e861b0b8909a674282688f4b153428a87a4a71b180c204538b951629949c4c6c915114e1e37f84f8a28b0d3c8a253858d9228b29c1c5bf0b7218929c0c6bd05ad1aee00d80d904ce3a5a35bc6bb0d6e1f32968c29f1d8522be7c585f725a2018474b46b1915e2242357c6b10d5e1f329bfc21f070e02840e952b58ec64ad21afc76106bd4df6112814386fa0f0a09dc13b02863f2a9bdc7ed1ded463628b918ca02f033c80b46f58cd6094449246f38dea1bcc2e2468d8cc211dc3464301844a0c029bcc3331d65462637b850b0e7d0c068c480f2858f0b1c180521f8fbe4de2273c7db0652487c2734cd58fca1e5a42ec60f0fb20314789885d19a94de611384790b2501ce37b84f880e301cc00080708acf3b5499b854a846308c428a8566a5df17fc3e64565980e187a118c2310aca04f428a813f1eb24bba9b4d1a126d14dde70f82e71b6d4dd67b181e8a6e719843318aaea6e3373c0d1cdd30ef2375209ec7ef0a32168209bc13d026e0ee47e5821d034642829b7c0211f96015415f536d95de261c23b8ae6948f291c52841c189b60704269536b844a0f0a9b4cb3706c62c8a9b3d18901e14d960ab8184a6c70dd41c18b36a6c317049684a47948e28b29afc07900a2015c236519d88ee4672523ca47149e25bc48e8a4080b7102c02d8852a6bb015c03c51f1a3e20f129adc39d0f3d4d6610f8387014207ca9abc39921654d563dd87af0d314d4e2b4879ea437058c6068ecf23ee486a9a8c0bd03dd4d3e7448ddc96ef1eec3d7869c8eb7187430d875a8b4b055c18b400f801e319209ac2370a321fbc2d2412f826a001409741cb838e072c6a94b3b8fbe1f5459d4a0d96ee2dfc2a18a0c936f296c2a189b6a69b2d84598837f13fd4d2e01383eaa49b08dc926508f8cd6423a9a4c0291825127637d849ca47f1c0c91f51f78c0647da247c3d7091d482614c9208a6634cc4581d349064a0cb45815349961a0c8459a534796ba2d5c2a08a00a68b1f6c2c746518ca24d0e76d83e496f700b45bd83eaa6834c0c38c871d1c514cfe38a9034a67b1504597533b80aa4c6299cc20b0a714cde4678890a66b025429981b2a06b174c0179034a667035407d45fd8bfa098a812c7df204a1a32998ca41149e0c8c51c532f9a0237441378d76a65b17cc2ec8622a5534aa4543532b94ee22a45425329948222a452553279432287c1918a14a64b17649575323984636a2990d163030d4c16829890d2609478e04291e2a06b40d41f5531f8ba63eba98ec02924ad4c6e196832514d54c662fe8264a62f1a2468953158d4a1b4270dc6a30da134366868e1b04de360a2b8c2230ae14c2e1b2930aa4e31f7c9385313949e292c27f8a46a4a30ad492853119d320632843d0871229347e02580491a3d364e02580491b254c3e0178f86a61b012c0248d7c81fb120407e4e839b320a6c6f34297852e3a0c6d350398fc240e482a530b832a43d2984c7e107894c1e69a87171a714c163f0868ca607373470d87171c3d4c0611487e30b263c3482552ff921a414a97ec0b70889) (ReplayFast.packedGroup 6 0xa3aa47c22b1f4a079aa46c24f1f3a17e4007548b81be0082a44c37b2085519e2ab81a728cd14a60cb82230a513ffe23c82271ffd000600080090261521e2fc85f700c600821a8c351074522de45b88fea90b1a64a41c7c10f661d02a40d011049551fe2a685090b42080c8a6547d873a07ba30cc5dd236249fa30bc6190b4e185aa00c29f11d54bbe013806e8bf717ec97740198032500236ac0190da9471600c91c4a2530064894524b8032492a9dec0192779129600c84a48ec700643b14639803218e237dc0190df54dbe00c936e8277006409d41a1803206823adc0190eb51bce00c86f2826f006409b50938032424a742c0191d094c4600c9310980b0064602494b8032252a871c01921c50a0600c8280a31700648c550a1803242828a8c01922a13dc600c8f709e0f006478350e78032439a882c01922093ede00c8fb69d5b00647564e9b80323a6a74cc0191d313a7600c8e9c8043006401045c580321712a3dc56b1f0551e600c87250c824ef2a3bc7790b51486635192032432328aa3ac663174d51ce2af938ea8e33b141d1546f8ba23a022b3c1c70acd440e1119102a5bf16ec96f4f1184463c42a2cc7d728b150ce331943293cf0eec4f350bb872642eaa36c02d07cd4f961bf93e4a7ab1f249ea52058ebe48129dfc229277d0b1e0a382c6a2e3037c8b841f7824207da9f4c33127d13e3e0aa8f8ea79f089498452b58af64f3a59dc7e316752f7e2a992b48b3b16745ef4c518b3a3142667c59d199d33262ce8cc89f9700647e5458d8fa216327dec2231f79440e3ea9102a5bf170496f486b863e21aa9a0c319268107d63ed81f49e63407c7984f2ba0963cac158546b8c8e2122a34c1a70aae4172a33c22b2255519601691c2a8c71b246f441ed845e07b2a30c60f0d1d22ee0ac88ba9f1b1f7c3308f8d21dd0d7e1af839ea8bf031c180545d8a8a410aa2dc32d0c1e49aa982c225260951661b3936aa8af11c422347818fa619343c054558fba0c02a29c5f91f3d514627891109fc300bc2e98fe0a89f2d844ff854316a9309611f85e9184a2122402c02f100951363e087b30e7d201640283eaa897145c5ff4fc5806e01e23b4c0190eca1da474241cb83963f124c9c2230442087c4c953f389364fca935c7e124d551263f68fde88ab1f8c22a5447887e079aa22c89923c5510e37c8314a0f7031483d937ea88300a48f7543f8ec20e4c7d54f559eaa04c23ffc7ff00dd3aee91c8ebb245d4bde11581e688ab115497b543d8b9a3b042f38ffaa49b1fa4926537d8fd644ca7fec2271ff93c363ea937d1e1a4afa7e0c3731f81401e0cd9006a8771fbc2d052c5863a4b12982c661260950e611581e7286f082c0c454358a0e23041f354338fc21a3aa18c7510fae1e0aa17c21f227d43d605090f4a85b1d1457849ed834a0d5a4f3c9e713d93b4e769842c8ddb1bb423c90ac9e231f5478843cd8fe20f32a15c4d70f2a134aa14c4cd08913b6e2e8829b0caa3b6c48a45ef8f721ebc3a1404f8bde013aa13c7b90f31507e0ac941ea2ab089c8aa83fca84b1ecc80d54238ad21122806c7d9018e11dc330860f201950861858266a80f08d41988157280e0c4aa0fc50d09e94ade1c086a68b7b0e3c85940198b7a006412546ef995a20ec3774f618fd60e3c95b8f60a83b08dc289413d846e04f2a0dc3730f09119e33884668f4303843d053cda4fe3bec0908ec4a38b16dc2e0861b279943fe19990fea2db08ac8b649e786fe279a4f6c9e713da47127e3cfc70891506611a87f506623c6a951c22b2545505e00b801503ba06ca358c56909b111ee358847a9fbb0e447ee5415902226c28ecc5ff0e064762974c1ad25d1504e4d8883b147d504651f81f914a1503e11185411f7950362868f64a8171514111906aa81302541ef45318a6213629fad3f507a1501e3d88f1aa3e716e48f946dba28a0f243e6415d82ba4fe236ac6d50db617127bec3971ef9501623c883aa807108c4295401845604dc0c453ff87460a9a9fec29f1e814fee2b484daa7f31bdc27b53f78e2a3642925c5c324954fd610282bea03317342f49018a5e74bcc26d527ba4f604c2921c7b12485488e19d922304f54b9e33892e6a7e7056437b851109ed149e0cb8526a7e3088c2a083fca51b089c94653ef8fce3f7a9c7c515271d4fb60ab86569fd73fac097429786c20a5c7bc52738e0649ca503ca07188d216e42d9234a7d738ac69c829b1b514fa611a9364a4970a0c75645618ac21fa42d051bd8bd2492a248c04b07b61ff43fd849123794eb622f938c8c3f17042dd861ea593117c204468d818e08841d58579261249b444392c90d194de637c93788d1b22144838887115620a43f082250d1a198406385c908b603c431880a1013a1964755841ca09f413c0774ebd9d7a3d3a3c3c3850d921e1a82ac36520a946fe0ca837303a507ce2a181f2a2e319c4201846ca1f31fc49d64527844615049cb90f90a4d3d767ae86e293cf46fc4f6917113cd416e11a905aa1ab15fc86a53e78b8216ec31250cf8732433a81fc49b207d4c1623b9304a76f08bc9db51cd8d4604348e641ab8356128c29b41f786920b7207acd971b5a0cec6e040ef81de07dc07a53e58fae065c2a190f4a33b031c8ce452987fa43e42944931818e24c29f1c26b04de1c8a9f0c7f507994f7e3b08826a7bb)))) (q (q (q (ReplayFast.packedGroup 6 0x4f4c83c41038f8e1ef43da86070d2e086c10487351e82040a39ac7bd001e0a943e387b50c0e1a5c10d820902021cd23dec60703e21f1c3da86990306002c62e821b0af608242c0909b0915185614f83472022091a027d19b009d13a600584bd18b908460058c5d099a12fc4ae400f88a6002c62e8b95001e12cc93b8c82801f114c6198b95105a1ef41088c3f001e0d74274902f0bb23d64761824b171e0a54009801700762e6493f8cb717ea33745e28c2d174232a41eb804b021a07149e1881928c913a63de8211001e0d7461f8b950c2a026c27482a711d513a6274802b038a1f0c632861919ba30b45d08ca907b60434120807f295240c462347c3a3563d647a08c2d19520a549498cf08c2b2e543e187bd0422003c1ae8b950016317430a88eb08820a9a30acc650b1207c430c8cdd178a30b45d08ca907b600ec623948119e2223460a8ea9141e09bc8a586a105ee0b5a007cb95105a2e5c30a8c750d6a46ac2ee800f047e13a463292831eb2092c5c7801705b20bdc5c98c57175e3134a548cc707b604344274615972a20b430a4b9785423d4a5cac41105e230fa0f8c1f1187125768d58bdc88a7104417484530f8746ac63a4453882204a40058c5d042e082422982e918e918568178c750016317410b820908a712fc0c34411905a2f420f8c1f1205e0c64229800b18ba085c104841088a70c6410b8c9703e11046260818c850f004c13241f189d20bbc63a8319042e114c1048189001612fc62e400b850e2e5c22981f1042e0824098800b18890a1e4ae8b970f8607c43da874118ea2e5c2748bd318c904c626181888017002c0178b9709d1002e5cb8c650b9a0fac44b883507c62f540f8853d042e1ed42bd82110f8615f422984e9050e002c007874109b204c493b8c8318ee2e5418987171f862d648648c92850f2e5c274845318ca17341f58897106a0f8c0f8853d049e0a1c26c92771f464a1c098861518ed04c60f8810b02620b841748c8c850f07c43e18217062a2e5c2748c650b9a0fac44b883507c610440e381c9050e2ecc5d84287972e114c29e857f0afa497414384d2976331e49448bb0850f17740f887c3042e0c545cb87c70afe08442c086b505b20b5c00b801d1ef6101c30285c5050e3e1428b80ca882304b4083810b021a10447458c7e97672e5c2748c650b9a0fac44b883503e2042c7d7812d05c20b940e38c8725122eca30ac88f10022234754858904da185438b8c83196e0be40274bd5972e2f542744c998216496a5eac209042e01940f8812903092bee57d85450a7e27625cbcff919312e3e5cb802f00522e3a5cbcbd5004e2e5a64cc1f1042e325e1048c7ba05e06125ccc57f0b022e625f0c5f904cd2e662fb840c92bb07c461c44158bf2188a0f8c1f11eb2105429e84db105b3fe422941f183e2093c5cc800e8f9716c47b74451a50a0f7a20ac18303e252343e5853d0f8e1ef43da857b0afa160420a84c5095620b421b843d0d2e1e5c22880b5132e334c6658cb919a214743bc8b5a905b14f4104821103d214f43de87b50f2e114220ac415291a07c43e5895d0a7a04a426c9277186631942e68c7507ca224c4788897106a0ba435288d70da206d43b78450882b523463281f1049e2f843e58ca9172e172c025845309d232640138c7b04860ba408586a5105a0f5c2c4857d0b021ff43fd884911c601ec315841507be325aa46c1f10e7a46c62ec8fb88f97093c3e587bd0f6a52349e3800ea30b324c5ac49b58a7e26d27f5c02f1fd5456e1e8833688a315ec2be944f08a2150429f8a0498a703b488647358af6160439a4c0f89fe2d4a434c6d10b623ada081c1030af6160462947358916314a0f8c53d0f7a085c3da857f0f8615f40f88b9908a6303c2ee8f59049621a400b81c122b21cd418b8089230a49fa607c1f10f86085c5cc845319320c5c60791598a2e0cda64cc53d0afe15f492e8f5909b1303e29e8b9908a63d6426d41f183e22e667fc85d90a7a15fc2be85811eb2092c00a80170076070439e938322b107c660784530a7a15fc2be8f5903e2136c0e085dd236107c67ac8869030607c2434cf590a7a15f42c08247048a3d4c8ad41f198ca086c2bd858110d207c424589971932138c5cc41f1816e07c2629c99718a552c63998626a95f012497754ada3f2311a272c8e103fe13942c94f9b818e19843268f9aa957006c03c54a98092012c5f04a5994b61b2452c52ad8ad21b747d845318a5e14c2911c7af0f724ab2487c6a50b9e1dec31986d1121e3ae40829222a94f036c06f9150a39b0bbc8e654a5821a125aa51c5d30ef23b7c7a154a18baa1ccc065549f8e2a0f94a4ec893111e23c44008eb095f7276c2a18afa8ee7221448387d30cc611e482291a50ee61a3a8abc0a122ad526e0d390c8a86f1c6c57850c9817a450282ec22b20ba04fca1b508d844e03c27ffc7df0d1d22b60628ffe9057089c06287df0cc622b445390c910c620ac4828f4f056203cc07891a50d1e012401286330b9209bc846481b893613d23b9c64b0c9a198c11380c50fbe15cc1d8888710fe23844148f29243e0ff407980f11e9e0ac43b9802504de01fc2f488e70e1a206aa4ccf2326fd525e3f9901aa92b3a640c34be580be2f929acc54326b1524e194822524d508b60509080834308b405a856b034207a2a48c0970c86) (ReplayFast.packedGroup 6 0x43c62e893430ca941d68789074a97b093c13187c797f21f1a83ad0751f6d430e53b90c3150952eea278de2a97314eca27d44f183228142a08b5aa96f29445258545136152d660a8cd09d371bec29b40998416026474d49d1870627441be89dea96729441be8a408c23173447b86109373490c3a346358b9a18d41f249ab937226ac19189ae80bf017c0ac840ca953045408f84d6a93b1d04261874680db09bc0364287848e09142db8286a91b025437d83dea90b024c66851cd804e4732328c5d10ef21942a40c50b080951e674c8021022a0622a37c4cb088d5196520930114955086520845514954f6e9ed92729ef314348cb4e839bca340c1378d78852f0a5c7418f788d7717d4382428d8d760a324fbcd35053a389a1c1c37507020e0c4fb54159b3634a414d8df4a81f17342e48df4881317842f485e7081235f29c8cd971ba60a6c6924ccd846a33329c0c6fd21091a7e109869f057d4dbe0ca8fbca28f451c19b5173812645ca8a3d1471d2d4d2e37e8316a67b14540c552cb97ea4222956c82f1e314a4e7dc9182a50f1f643914b7f8fb61f445bf52858baa1abc3714a0b8bb2431a35bc6af0d6e135a22bc4570a8a14fc50544878f821ecc3a1423b890e08ea3dec5d91ebd1d963de8764a4ef1ee493b5283852a3d024f8c54513e10d3e320834ea4ef191437e52018ed6480292dc7e70d31181630285c4869f0d3c146519b884a214a818cb3715c61b2459a4b1d963a2c248188aeca2db1fb4a425163840e086407d514ba196062a882cb0b03f22d8a876c05d04c139663c68e58a1ab1bf420850b980b2099a772c01b1dc91d569568754a13745440c350978016101a184c3c706114256018892aa0f34c4c5208a51282a292a7ceca412186292a1a6c245048e004c7ce40b3846603541dc834d05120874059807722c5416e0ab82b3062d1bce33983b90fda1bcc20847658eca1712772c0131dc9413686a86ff0b8940c60fc8b5e83eb2bc457481f515d940a682687b32265404636a94829f871f949024e598f26104237ec7010dfa1712144c3b905120d3474c821c9caf1bec29d4e3f8cf619dc9de944c8c7f18fc20847278e4e1cbc20847199c7e396472f87191cad396638b871d1cb13e8e05089ee82d305a40ba821c9c7f391472087151c7d3e762db82669e7b1804a104f058fca1e62772c01d26dd3b66285911099a71ee43d7874083bf077c66989ee83bf0df41bd8a0483b7077c0ed821c9daf4d2c40288970012205c9774ea5a67a27ba23dc47b188d3a4e1158eb482b74d2438a815b111d33c63f593f499bb1c54a4e934899a70e1c59b406d809217a40364cd182fe05b410e4ccb82320082188c489062217649484cb98ef21dfc6f4492d832e1d444964cb7834a07a2418ce991061323664689788ec71d8c2164ca98f621f0434e4c9786723bea649c1b3043932366468a7e98db31b41084c8d88ea2a12643cdcf038e3492641c5b10c56126428d83de98ff230c2804c798f8a1edc3a141618dee058263bc57f15e108469de821098eb1fd482d4c6d8cda1a72632c6bd05b1317675993790bea189262bc63f07bd314e3bf85a8930b26144c84c4d93462d2423a8b608ed30ed43b48410988b3bec82b925c8157462c01084a701561bec2148098987f0ecc3fa882e987310443cb83b50745068609f81a0986710a429b4c2d95de2b9c2398aec95032a2454084ff150930662a2853f13f930560d68c07835200820adc8010c2d049e0ad812697eb081484a4be5876e055c10e4bdd81b603442454bd58466035410e4bd18a1a30325e2c49b25952ece1a38efa97631434889405d80ba016410e4125824a1afc9164baf854249e25d0c02918a52e76025827125dd2e662e58ea4859f0ba416748d791ae3a4c60945118dee14443a1479b8ec20e3c3cd430987660c2c18486db172b024c10e400b80162f922fdc00b0bf52e4e0059478971f002c9c04b05801645b236dc00b0db5006600580188e53002c3944181801606024afc00b212d25760058b9c8acb002c2b24137801604da043c00b010d1ade00586b68d5f002c3574269801609a2495c00b205123ce0059390909f002c76b482f8016301a3a4c00b0e911af600586bc823f002c08f482d80164412029c00b00a51f36005892a8f8f002c7ce47c380163cf2392c00b0e491ef60058f048f6b002c76c411580160452208c00b0f990876005821c842f002c35b90b884231bcc3a1400f80162f942044005801a0014051400b8822003c10b802f0016043493d400b842231d40058c5d0966315a108c21112be30cc90a82168423085c2e982108e6b1a2477246ada7ce1b8a2c4c37f119116062e085bb0c4515fe57684ff15d115f627f92dd04a22c122bdc04b28dd0b4635682d089d3065ca0744538d4a0be416788f32749086e086882e81170a84876808a842f3d646224211801e3fa2104c6a3141d07c6086931e82071cf40c3400f801e20b45e8821108a615fc2be8c751866497462b83db0d46040c5c9902f27fa3d6463281f118d9040e081882d042e0824032818683e307c42c48a0f183107c64468ec11889040e0f8800f0016317410d857b041216040818c650e7a060c76184e9052a0a9407d873509161a04218882d171e31b4626925718891cd62ec824b002a003c76182a50f8e1ed42be85810d3a)) (q (ReplayFast.packedGroup 6 0x26d62a289b48c273334309954d232a493ca9c8dcc8c2755349aa91950c26093c5fc8f5b1c9a3334802818b147255348ca924f2a8647b4339907f17ce42149984e4d8fe608dc95a94c894733334802818b2a9a184caa18e4d1fbe19cc83f87e7027e0e8c51c4e4d8d0247dc6e18d011ba2371401485e71fe64c0c3084a39a3423702309d54d232a493c6668eb32662401474b954d232a3acc9978681144628e46e18d011aee374412a8e4d005201247c886128b8b1b6437085c4aa9f292c52089b11492150445442818ce60a02aa6cff90315550601d8ff6a25319cc8945539aa82290451693d18652293a8f6d33127a25504989405b80b64eea292d1ed0a494c9e00e953894f729ec993554b92de02844d855498c821db2aa3ca4d0c9a2942a64c7c729910c569c68314a85304fc0c5428985120e9a73dc4cf285139d673a84df1cf5287e50f8a15063e284aaa2ca4f14720c7c5165005840a4012517ca2f15e213fc51955438a6a062aaa0d4c3166a0cac571553f84e227da537c32b063a29ba7b5c2e315e12ff67b58dc88a7314e494045ff905e171218ad23f080a2ff42ff8314aa7b19f407082c0aa77267405089feaa73006c0d9805caa6f37d46eb829d1a5110562ec8414aa6b37dc6aa8f3f1b61057e0af8f88aa6700a40354e4d8b9a17447264c7f8c9a2d82369c8930e2a31fa366c6d30b561b32a98c6c7109154be2f48a06aa57195c8884b3d8622261a32bcecf10a213cc27a86010cad2ca694882da96330dac1c28b288a4b149458c837316791cbea958b37070a27ba393c72f0d5e1c9a297c44b088a14bc62b552d966a183c599552b86f20ddc50253698ad2112a973cb37166214fc59751a1a3424da457946059ee20b0414186fd0c0927d62db8f9e8d2f4b9c34b47278eda1c9a214c429091114968f689f483c3065c29241dd83c2077410e5521aa423742a85c4db2a16135aa94c6891ac9549e3e287b70e7d49de3e092769fcb16dc7f252bd85b64af44ae55259aa637a41748daeaa47356c1788e12a523047494855218d12374aa8fc7c50f6e1d1a600c7b91801504651c9411149d54763e287b70e810d261a481dd0745546e5798ad710f2274aa8cca1b1512183c54355178f121d7c62b8448aa2b358c71482e91b75544e8ee82db2a230d4c153550fa0ae3bea953d2a7181a0b62a86caf1145a183c577550b8a5a129aa84cd511baa0ba46d651d7a3ae3562649c3b3078e0e2c6495507a52a365aa82c7e50e81530601a8ff7209217743a2463f8fd6530231dc63b0c7d28d61cb81ec92db25b451a84791465540e1788e28aa0316e48244d579aae38041788dd8a5c34b84017802d1a3547ee1c3837b15c9270e4e18a76a1ab0edc86a4fe1aa0237cc7148d631fc236ea16ec35323f60b72a80c26d1aea35ec6a58fe11b154a9e95392f288cb015c2324c1f983e36baa7fcb8b01a253baa7ec55f09b553ee10682bc9b6b46bc36786a31b694d0610381e6a6074d049818dd10e2a3752a7cc7b107a14b86694802b1aa90a068a982809e63136c26b854d094d180e8fb86031e614b7e31890f0a59b378470f82f11abd115e2c184568ed31fb43b447358b921cd2229c2ef08a508b61bd822c8a53150429452c782ae4b327c6c2e7121d0f862398f8c826f08ac09b438387060f8246bc02f11ad20ae23c882aa49716e49255295805a4a5279cc5c325bd2f9e01e8be698670a849634b7f8fb22dfa5e2c2231e711d9e3b38bc4835f06bc6194bd587722f523cdc7eb0f3540f623b903ca21b0d1c2dd829f0b724b8414847c7849e1f1a612c5c9184941ee10f907a8d1b11dc3464f4b8ba63d2a76dc02922191b6e1d986da8b6718cc76d44918b6612424afc3b912bd1636364858ca04f1f6481350f586f643d242dc29b10b51e1e3e88786a73709c49cd521b8e06486a273c22909cd4dd61159374a4f700bc93d54f79bc238746db8e1f121e3682a7ac08f0126213aa79d1e9088953c600b892aa9df11141ef94ed8aa6112aa55c015295553ae4f391a1166d53a63fd94e7911a0faa949d2930c494a768188b2f13de44b459b4be797ce4a72a15c3931df650aaa72c29f25ad4a46090821c919352dc52588c914810c469488310a9c748ec86c8ee6a52340bc94854e1936229441bf8a4093c327d419289e0a9af35e41368de4954f274c551d4d714052a765608aa3157e2a740fc8aa6a9bf1f44364871e963b2c745b054dd9d3a13daa6dc49b0a6d53663ad87331f5547163f391c50d3219b436a944ca9af27a450281f913c553565018b6710762c82269cab904a22c32244c4d3023e0702188c48906214b6e4e98ae306fe2bca188d2db0621534e53b8a8906522992a62c379144103e607c80f70439430e53b94c521854136826841090230f8440854d18eb61f0a53ec7ed238926f63f3869c87c326f41f08a7ca2070dcc8814a6785e237da408c81114cd1e763f3879ca99f2a2454292b113815336542845514ed532e33985fca9930174132412789521304093434b86962572a63c3a91b8153164e0837714c9530e193832d15e153063af8410a97f1ba49f1901694d31eec3ce49c395160dfc4e049bd86f20ddc4e143bf8fba0efa0d4c1a921c520465318a69102226f2a5acbe523ba3ed21afc35f07514c6e5f2809521c529ee98d8a7b064229ba9a1c3b52969) (ReplayFast.packedGroup 6 0x136422480958246025429984508a5f1114297949106b94ba68a88188a26b0b6c974807500ee332c98d8095226a0ed44275471a31e51c2acac18d098a0612732c5cb1cc9555e09c81412aad3a967529595268d43b61d9908b1dfa43b2acdd59108aa54b2accc8a9166d399638a86ca925f0ea41cf85690ec233521a4c23307460d24169918b17c9127e8e8892e835b01dc119849f181a462c8718eb5035a024c732921a925f497411984a3125e438a0d4c1ad0351565e0ab8186ab2b27fc55a8b310cc640e2ac9d3132b232d743078b5eab1f461427f89fb0a822d2a922c683248956366fa8e2b1b7a235c6b2558b9bee366c6d88f8d1be956266ba8d891b163e346b9558784de38a2ac2ccff19f22ce690a8d1493e327c459c558399fa340c68a8f8d19fd56061069020aaff007c24f94dca82717341f248119a3634e41748d2287070e0c4084c65a8263192abecd8b1a960ba46ba557b9ac236e41748e24aaab408485c82ba962b34140768d28962709bc6c04b0199e609bc68e49e593ca2c4c580883b16292dae2b985770af22daa603c3572456301a642c3b72aaa4cc464255779ad62bc2a7ad4f522a120264048cec9f371f4c7cd49bfa2ae26faa6bc26d2aed51f62b6947ca93f0a7c87d42dd81260b721a5c7af06953e3614c8f8c96ff160c5bf463f876618fa0a1c7d702850ade31e82b68ddb1f7c37644e58ae6139283dc3b120f552062fb9480a63708cc98d492d8a8624b27cdc4771f3550f61eb943ca90b535c6e0434b8f760d2a8fdc08f2909274632e865f1091204640889d123f620425c0cdc31a4a365c6808dd51702372204cc09906254a6e2e5949e856f0adc94d55778e2e2e62abacf710579455e3d89156901300b44044919844e24626b5d5772ae92ff65fe8d6aa5f31ec497c55799b8237541738dacaaef55dc6b382eb1bd155de17682ef1aa555d66e08dd505e2354299ad33515dd55ce1378d4aa91721443d0948aaae3036c4a58852aadf33f469080ed1b3d55b668780ed1a653abe7578d34aad7529c23654f19bca1c546f442d5a5a653c416a5563aac60cdaa93c3b72a4e0cdaab4c017246748b42e09232a43b173490e556781b611b2a09c3b505a9466e01080db23354d866f98d631c5248546dd435187460ed41a850979716425a993d08b00162e2c2868406a4630f243fc44d1a64e09921a8c21d06a2104208dc4d10236129a7e5c4d90a123112732d01f26c24e342db92309b2339947638d908c7318e4898411b8236136a58cc0131fed018e031802094232944a098a4a85733f2c15c49eb963228441b689eaaacb088c2c9552f9df613629bbd3771bc1426e11b8515213552566818de51af209bca97510ba216311a850c0071db52b5e05680b904564284a4a436595ae2b8c1b289d2935b444476791de86c70d8c4d6529da53a2b8aab1c6fd0b494d8680f938d1d5a4d8415c552f9bca340c6eb952f1af1548ea918ddc901b20346635561a42a37a2aafd2b525e33a0c9784e3f9c7e55767e582bcaab74ba41d15557a3164222978cd791a0646446eb50d1a1a2555c9788a04aaaf0e141b58b22aaab0ecc1da94eaaa972ccc5b2837f140154ee5b38385140553165b28b6108e62d22a45d1f704c217f402c846ea61325bc5268479149543162b590c491db198c4764b818ba64c225bfcb7f0faa1f7c5c040db81b6522aa3ec13f28f94fde1b189e88b4b169419b5335930e11e45764d8fa7ee363a984c07f174124364869308a09b1ec482651d38c1e1a2a826c7b90f8241328e4c12326692436486868aa2af1ee43e087c520993e8e09f8f98826f09740ab81371f3125ae51489a906ca28aa309c96b0a2e184a4f0c029009247ba4d5c9e113553c365af832916613a969808ea4919353844644f01a6624cba4f0c9e1065a0c844f24e97844e455a71acfa3208654ea6b8d54b143525ae4b58ccd232a3acc998896b0d36184c2428471199a13f4a624d6994822944525896f14363c345224c5d85be0bb46df4bfd97fa0bbc1718d6897fb35c41708e3492d733342ec8c5d266225ac76186812aad25ae7fc8bfd27063b0c3498bf51d2e25ac87285f50e9255047fb91d3054d25ae4b585d918b925ae5fe8ccd266247243498695250a2fd474b861327ce4e0c76182950d02143435d95411fee0a9c00a801705263c04253896b09b1523e2a98448a5b7130422549bd9f6e26f2745cd271bba03b46814bfd97fa3334aad933097fb5504761955b0d023fdc7fc8015002e3e945fa91c91d2e2ff4a47829f1b864b6c6e94bfd96ee32a45fe8ccd0d02370c6e995550622370412c87cd1f563a2c96c40639d32018aaadcca91d65556600b82da972b3a647cc4a6f811e2e5250fca1f14de2bc41928a60817702ec0578e98a39b04644ae49c38e2e172c8e641df83be270aa62d32f28414a4600e80e3252140463a4866d0cde4042a59d4b31426531450c5447a88e07aa7d1cfa3132155261aa9548aaaf0a5480791ed853e47b2aaac29f25b525ae218896aaaa737a46f387791bc5554667e8d051c9a33caa64cd1b01da356a98ecd651a9a0a6c68d52db9a0234942d98d9692d7370c6808dd3263a371a12cc96b04b2259295ac72f25b547b66e18dd31a4a39346cb4f91805a4952726c02d147318cc92a4985930a2cc204cc213013104ee102813b03d1))) (q (q (ReplayFast.packedGroup 6 0x2ac7ac8233079246ac82493310b7604041538c3729e904060c4815325e503f607c83110a2e42243138077015601d49a1816d02f203ec7ac823304720a9c8d590490b7604041db8b2923f60c4c87187b10f72047c3cc94eb17fa543407e41018a1a422405580f9209216dc2dd85b9235608cc0808471054e03ec11c83110a2e189c03b8075268605b40bc851509fa3d649988f9f05ae049c5ea91490a664d4c25481ad2a1a07c2093c29323f64d4c64240f9a0564222055c23b015502ce18783130c023fba055c249015603ec059834901f206a411983b3043a01dc0808e991d6a213c7ac8127053e30121a4c0750466084c1d240f9816603ec11980f90f8a1edc3e487bf042a06241a88ce5031d03e61198101015602cc124807700ea06a407d8f59109e3ad4a3c80f92ab6049e218842881f315a42149422816709240d480fb02da2f5405980f922661ec49ca8eb281f3092403b81a9046602cc5f2918b035209240b683b701f201dc7ac936908960d2409340b3835209240b68f59046602cc1d9857c8167092428b850d01563d64059821901a203dc06b828986224da497e94ef0ff216fc2e187050c7502ce1198101049206a466887bf02f23d648d58289086202cc26c911f0946438a144c249035233443e487b70f8a05b47ac82330af502ce7ac8c410f7e1edc0b681790a1a13643cb849f289e2fa46759215190102ae2c0824900ea03ec11984810166092403b80fb046603dc9be80ab051240a2055c1a901660ecc12480f900ee160411980f71d6a054c42780751eb24a64a4f80ab09ad160605983b3049206a47ac823302da15f666880f917160344a8094ee816709240d48f5901660edc0ab867e81671aac059824900ea03ec119848182024aec1d2c0d125d102ce3558249035203ec7ac8233062203dc05988470e8a31e4a548581109e3ad497940b3849203dc355807700ea06a407d8f5904660c4424080f91d6a15f44af8e990166025ca1183a48afb189c13093311b9a37446bb93132b2615f426946ab849206a47ac816d090219fe07c9369075112061da839e849303ecaab92ca815709242dd80aa87cf564452541a9835208ee28a823a8793145ca6041a9a1163d046448471209216ec8ee829f0b7240bc8d581a900ee01d4105819106c203ec7ac823306221204a46942308920e8c29e871b226640a4a0387cf272a0f240948aa71f7a2c721e4c18909fa12a450883c92a1a3f840f8ce471c9e392c0f88d6c879306b4195831d13c906b60d68e4f1ada0ba471741ad954e37f458e41238a2e1d1207dc0fb02d6048c7ac8183235608cc824902f0b721aaca9383c8824703ec0bb8f59030646ac26b812321c6024c0d682a71e8106b607d8183047603ec82485b91eb246ac0b58233035a0f9c33f83a30d570ecc1e4467f9eb2060c0bb93fa87cf06b407d90490b723d640b58233076a0f2610e80f929fd06b607d90490b7616dc7a08295205e0d847ac818302ee46ac26d853d09ae01dc03a831101ca0644106820f191206a437d812323ba11c487184a700f613740d68f9f07920cd44d986ab21062c745538b7f1f7a088c1fe88db1e46074c01580a31032207c41187fd11e2225c1f38d910cfe54346f9467fa9aa0ba43628f131c72399471b43c987920cda2bdd42306a10f260bb8f590306135c26d816b0466549c10e852d07921e4c0d483a288a3472422443c989ae549ca269189042d03eeaab80fa87071ec43dc90db099a1e621add111058254f495240fb846603ec990416f8ba63b7a07ecd6f1ca2397c7188e5502264c7a07dc16f0a2e14347ac823301f60e0c14a80fd07660cc478a89b31e8a43b484587af212e422c188862701ca4bc4868835b1dfe022426c843108a20c4497080e52a1a503c1e4857b0cfe33cc5808d1f27b119fe1f48897104648ec00181c51ab115ee5338d54879337d46c492631a2503f628b8f5901f6145427e831901fa15ec07f84710622189c0728539256a0f2495a8e5c8af745641db823302de4c9a29cd59b284103f67ac838301f603f49a984ad23520054153908b26a6508c2b495170a710e0e07d85170a2a13f418c83831dfa43f487d9353052e2a2ca678a64870703ec07f82450026143412385b7081643f476185170a2a13f418c8f5906220394238935307063e74acd8e5d0793394468b857b1ca503ee0b785170a2a143427e83191eb208cc18880fb266603fc8b1908b08e2425c1e4867f06620e2c5538b1d04462dfc2c988df120e37f475290792562535283ccaf1014a2ba2789c6c929a928465088a2c9d4b2d947898aba9bfb543450894d50c1e4bd233fc3110c4e03fc23880e520f2566c228cd111be637f42bd8e26879308cc28a80fb211603fc238933306223d641b0851709fa0c641c993570ad2189c1e484ad28e2553cacd8ea51c410f26188862701fe11c418c84d91df63e74acd936081f705bc28b85150a1a3d6411983111d860f241d483a7246203ec8b1908b06623bf419c80d7212e0d34123824521fa19fc2e38017004631949b095352a1a5614abe930d04de47ba1e4cf590466091c12290fd0b72005422883c901f6481406b83df28451146122850d002e005487e8ec306c205bc28b851509fa0c641cf87611eb20c4407e93690ad2508c238853309b211447ce8bd520fa566c79390c28a67) (ReplayFast.packedGroup 6 0x1a94a86823320620f542f381cd1c4900ce7f9804305420a9404d9193006602a45f38ff9017a04dc1ae8f85244603d209bc2a5054202f47fc803323263fcc021809b1eb6145c9a980f5a56a1492054c0391fee3fcc0918033054a464c7f980430542078c04d80a902ea149429980f5009a16dc09b83590f3e1d740f28559210a25ac2688f0086b302f4a75413793da3c5c95a40f58a6600e41ac8af10a66464c09b933101ea3744514860f15bd04de7da9085026e1d74a75453398ba55e2292cd031b8237946f482710e2e297452189731d121f84768919d144a407c5294359980e037449140a9854a3fcc981919315e254e4abc4033a72605e4152919301525304a9c803281533ed40f180b1017a05c40bc82a523263fcc1508039013613e449580a91fee1d1498183590a4a48042994359a90a36bc6e08d7905f228ea021c2a1054a38f402193e10eae4d541ac8ff322da3eac05e861102f24e4c3ce94850e32293a3ced3030a4918463ab869b087a010c71e9195210a0a84309861100b240847ed461184ce16dc02644058fda1d0a021c2a51c7a0a847fc869b007202f421f8433087a05dc7fc817b26aa0d64875879d29d61a6c23f848508e20c643408ff3031e23242db85c71bc2378ca278e570086473c20281011bae3794a788dd91d0201a43084e3d85420a947fc869b26aa43ac7f98be71f5649648b58485087e38f2720cf590c2538f695a94ba83c7078c8d992131c7a30c461e8c171f1a31a271ecff318e1078e8d982a503c5213610a820723951d5e01c8ff683c70a2c10783b303c60d7a355c6330d550b360cf911483b309bc4268cc683331d5c1668198806740bc04d8119006630dc0bc816502e2021c41681d91fe6403c5f394c126064d4c8c981b10a6538de3bd929a826700bc0994e319b1235cc68e92951af50ade6d88d5505d237da05cc0b91d31023e04782b69c5f06948a08e2d00ea08ac0d283b5212918462f3861095af4ec40aa822b15ae3f72716c5171a7920b641693109c4b18cc77592109bfb001c0218279055209926d5cf590bb240bc68b4d918dba15b426a4c658f620c1c6324923a1d2248a6c6c7dd065a47c2594c20504262ca26b7d04d09e535b61028213031134f609f8f072761347e4d0899909fe267268bc6271f72184a678c2ef263d33ae03a89a080ab015465cc03100f1322602a807890cf0ce44334b19963241a2036c0ed00d920762ec85f72491029e03f8ea7103a23ec91a80a706e64882642c33722ea3bec9394c818f621fd42d24c79a7122a2a62bc75306e6502a60fd04f279d1d763d894268d5f1d7414945fb841e4d021cec39d017a4d6c7f985fa8bff1e3c3c486af0bfd30163ee871e97fb1d6c9aa45fd8bfa3e2434c435b86b61e825f4c47d25012f5699b83ea971f374c69295071b852e2e6698796856f451415b841096b3470c86c92208a27144c2454b2980660622182c5bb0b6e0c1258ec03526b92a9e344920e87b73bfc8c7913a84130f6c1044a6b846a45e2534cb2905b6007c0714a678d8a173c7744a1188fa51ca4d9c0c11d21257e37c83332319213e23e8134903f13fc94648198c6609ea3fcd2ff28651e663d98a688efb0e64678473f9d4203ba382d3bd0e7d1bee00d801500f301d403c46bd8bee4b222d0c54d093651fc2d087b91f2d1ae62088307171d1aae3bf86588cff26840508a028c030ba482f45fb8ade07ba2dfca8712f211e454244f9802e007403c40e380a2038a200c40109f1167e20089be819f2d0c0678ab48b0306b46f2457d983e37a22bdc56f0f3d14ce5018b3516b24f945b344a7966628045ab93e516c901b6344806c83b7136c26b94a90aae076c74e84a68a5f1df465c8e2a893f388c3bd8e2489031af4aa4841086af4a041ab4429804a00ac67c43cf8b9e172471443a5874a508a1e4d4e507510e969028c570f2d0e0e3d3871e86eb0ecc8d5952686cb17ec20540f786ca03dc1bb93f686a33ecc94343499b92383c1368d7e861f2d943078b6685132d643078b5684931d84782423b9ac655cc67c423981021072119c9b11406183c50041f18ef606a20d6cda51c5236ec7c68e26835318cc06b41a180c200820a9c011114a106a054c79f1e2e02a2093cb3326022d7205acb6126022cda049c327063a29aa03bc9ff260227ba03ac0b500ee01d40d08092816b049c05a8092824f024c845914081a70cc47da8eb30f621ae4a5a83ce8127024c05b80d28203560c68940fb9cfe03ec73685cf1cd503ee2e480fa81fb1ecc7e940fb8b9639ba07bd2eb13dd035e2e7920c816702cc95c89c081ab1b749a940d39ea6024a068d547143502ce1ba838113dd02ae28681590311024e11980fb0156024c10980d101a603548a88fbb00ee03dc87180d701660b4c12282a701f3540414940d78126084c07d80ab01a603448a882330312145c7dd80d70a1a145407b80d5043208347ac823905124da42979331024d024e05580fb046603f47c7908900ee03e408083b717ca51e404982a6820303ec05591930201049ea758dc0820342241888f5901f602ac07e8f8f01f204041198159031204e48a8849d226a454491591ab298205647d486272662049c64294eb1c86363471e8d3d1c5a390472283e929ea36ac2f483d50d4a283c44641278706167c3cf410181f2422407d80fd1f1e)) (q (ReplayFast.packedGroup 6 0x5c76195410bb20ef47158789a4fe0e4ca5043bd98ba06dc73081c51a9106de2d086b529421e3c3c484111f6e4ab2084d541021204ae0e28d368213379c6de902f1a263fdc009801724664b4476180232a823d6469b8cf7036e0c6410f80e718d637d46338da71b123b541ea8049111a4f0c084812b021a07fc70b88871df60ef41c58ae299ef37d46c485d324c5339e2e9922699ab0f5402594e8999b09bc5cc4c9d89fe4d12649c77b267d322634480ed29c531d62f1862d1dd1319614e863101023adc86c93ca98bb31740e481c51a8d317669f81c71cb530fe3078a50985b38cc0e28d3a980f0a744344b3d8056009c0178cf695bf088490b48698ef6173c4344a5d8e2a361a4f6c9ed0b62035a529d58b1bad05be0b78c129487071461e4a359c521a946dd4a258c1e267a4f6c5cf0da23f5c1f447cb81da009440b882300d6001c77746db9aa60a646a6428985122922158c6630561196e3ec946087070edc38187cc83bb1e8c1c141db8bf23ab20ecc3ef1aaa171c81b865b201e196c01d81dd07de357c2e38d650e2a1b042dd8bcd1aa61dec36686cb1ad616bc3518d5d1dfe049417b8d4b03b233e403c817d0662006c02881db27f61cba32dcd651abe1c541f78d550b8e346c970865b1aa61dec14e87cb0d95196e1f78d551aca346c1f4889710464b840ee82c3221a27b46a6931d0ef20fb494a942f23d507761f78d551abe171c6b287150d820f542dc85b71a9e1a948d78e6519460b9c17195090ede35846a9900f1a364b841f4888d111e3ae44008c251a96196c0ee8295053e353431983ed1bfa0b249e141dd979a0d341228287061600541548c231a9a0acc15a9173228a077436d83c893db44346a683ef1aaa357c2e38d650e2a1b2c3518d5d1df60ce41f6900f1a3525ce01b8c88924701d49c94919803a005c03c48c980fe17445d083d50c6606fc0db80251ede495448a8edb0fa622340738eb91846198c347890b03fe042402393c2859b042c352927482bb057476782d884331d64166408f8432023a1adc0e106b5034e11a80d290df005cabf47b583c61ed2204c7e9081116863e08c64871f0e3c9ef44018dfe100216ec5090b41048609082dc86971efc1a5426184ce17042db957504c11fd6114807512311bb611386ec8f3b0e5c64945578242544a02dc5f700b5036e0d38557193a10843df81ab01b608ac3abcf070439036e1028ce701b515462ad80bd146914c636a8cd488a31b7466a44098ebe15420fbcbb12581060611b900280bf2bb45738c2d08ea2cf2007cf5900be33340bb8c75001e08d41d98311006a46ac82485bb09f2542c495405fa83214c443794cb0fea3f7c8758409201e527c02f82951eb21a04464897280bf5064298886f299610248758ccd201e1fd487e8f590ce2091402f817b07660c447ef92d50302091c2dd81f726c22c04340949f0eae0054970823b0cda4d5467291e507be1124a0b83392a6a3cfcac28dbd0b663652204cccd00be05ec00794190a6221bca6586710fea3f7c38d90eb046a1a047ac900f293e4a942288245002610244f644518e3608d4a0c845121d5017e7ac853110de19bc11a879d0ce2061c02f81552832532c3fa8fdf0e3643ac3408923144a290ca4f886f0ce21a048078409a5c23ccc793930d00de503c20491fe9487403ca4f8f331e4e09bc5808a3b853635ca512c68113da403ca4f88c9aaa22324506c26f160235cc7268d7a93db114450d49239c4e344c6c98d891aca503c13793c9102a4bba3ced4190a6221bca6587f51fbe1c6c8758681201e063c29a8f591fe60a7c2dd838b05ae1e746868757124625ce7138d1304de36223abcd150eae34e2491c9231a2233ec38a84d29247248c464c8c91a69248e13787151aea2c3489b8af0919336942d98df28f3b08d4a0c90eb0e3614d4228c38b219e0dba007c53110de1a6c0ac800f08a211942868bfe88a314c48ca911c801f14c4437869b232a43ac11a800f0716143489884650a6a3de2007c53110de19c4337869b232a43ac11a83b30a1a503489884651ef212e425a800f201e11423b6d0e10d3914c629893571d851d5e6d48df70b6638aa298c7570d2643ac2ec824707163d643fa818f201e1c6c1d9928527ce4e0c3128c3f0eda14c4a4747578fea1a74337871b21c91c662688a6486df5044516427784ee0dbc48f40a99ba2373c6e986890151184668880ed1c1d14be29785598fb61f74598452f96be1f8c59a4525966211e459944d1930e02844e9445780560fac44b883508ae202224fc02b2796071422bc00d02590d7602485d106b309bca2041e58b9a0792189c0071e6d084e138871d1f2507968508f36839b00dc03c41ad8e521f0caa141a1889a51120b3cee500f104de07690d28203170437e91830e920b6a07ec213062642e207ad0690c2502a622b8a0c80bb554c297849e806700cc7a940439b5e37a41718dc0806700cc0bd8ff905420a9401c8139008601747ed8e3f01fa557202ec033031e16ec0218e8d054a3fcc7ac81771ff20a8408092f12b12562c8c8826f0359010e1528ff3006604fc9a98f5902ee3fe4198955f00660cc419982a51fe6078c0b9803902ce04fc9a9808722a204e40c785c71eb23fe418c804305420a5404d8129060a068402e8191256a36bc6f28de71bd236646eb8dd90486) (ReplayFast.packedGroup 6 0x208c47d82091d060a7c67e929507da28e461191eb24421cd410f81c70ea63da4062882484133d6468283e9112e208c41a90fd052a127a0f8cd111eb23414360826d047607c400b803b1602344c1f48209112216c435086a50d4623ec67f8d0b05b60ce41f68cfd17663a0c1dac29d1d6d082668886c104da08ec0f8803b160233ec7ac8d050b9a0f542f4823f07d222344498891020a283c42488f111f633f43188d0704123e0412383390c0233fc8868e8305e2301a104c295076907c67ac8d05048a0a54689820919e60a841528cfd03e23a0a104ccfb1a22344c12282951eb234141ea85e907d22234449889111e223ec1048a0f19fa0ed614f8e8305e221a2104c2451a263d6468283e9111a224c478889111f6082468582950b621a9475b8cff1d063bec14f833907da33f2136ccfb1a2209b49978f591a0a0ecc29a82951a26168458083e9111a224c44888f111f60824685817b076a16c449a84b51a1d082614a8d110b9633ec2f486a3041233f414f8e830ef61b2c30785a8876b33ec6888f591a0a00b41ea85cb0bd208fc686871528da18d48af946b11190ece68a95871b150dee6ba8cff04de36ea1bac021050a0932182c30504950d6638a8d668677174442b8864816702cc5328ae306f6274a02dc67100b6119a145d519046602846b88a250cfd085603a8996841f0ec447640438a66010a103ce0f0bce37e20f3cd131c4e38ac70b89c31ac9078e062908c82671c5c6b3413187b202044014103826230dc0818c6103c631c42e5813311d60a540f38b910bbe1efc3e487b70f8a0ecc1038f5f053e31a45d58c17004a083c62c8c390ef206d45ac420f826612f426591c0840f078c0988c370206079c3df83b50f6e0ecc61e8207256653aa103c133040e083c10a84c5097a07aa10ac21517fd078e0988c370206079c09984c3099e4702098c13103c62f32098c1330262318481783191099078e0988c61205e4242098c3b5076e04c461891c70c0e04c46189207179a0c641454131826604c42678607063231c4a8e87171ed504c6303831902661edc3e28bcd293a04c45e98c7082630c640998215040e04c2099cbf9076a0edc0998359186e0dd48d98bab1862078c90982f9179a305c170845318e24a2461e833b15910dd60998bf906b230dc6208375295a2e421bac359186e04cc30383b707660dd499881792a3d0dd61ac8c3706ea31c49058c31026631042e68bcd05c23f521bacc41005a0d6461b81330b9a2fe447b94d685170a2c63843598266181c0f38bf9026631042e68b9100920d62145d51d17a5079e0c18374837f01d42454133837e04cc103820f18c230f460b83b9051631a45d5829d1ff2079a1dccff90206085410385fb077206222fdc0bd0bf50ee603a8c3d07721e246198baa877330dc5e6807507720ed48f48c49076e0ecc6198c69175626ac632873118e106fe6348275026606fc0f182a7052e432c9038c61187a31c461881030a66243a0f3c1e713821e265218bcc837f06fc0818c60837f08541038c7b18c104ce3c78bcd18c20d845fc824f076e205403a81bf026630c40818c37205e0b8417c8b910c261e240768982826731041da83b323a2482c62a8c71021a174c76a889311e2209c09991b51c35209e1778103186d06fe40a8bcd188231a40df882723a249f462a482798622f3440a81bf17f208541db8103186e0b8417c89cd205e3e6240ac7bd17551e3e7fc8c608207085410383b707663fe48178103066d1e261db83b907662a5c56587f915a517e605e928e82bf17e40af477da3d6028c03e82ae8d5f0b8c8d746ad8e2e09c491746039a6e03b470845aba2ae5372095c04925de1c5409545a180ea00ca15ec04d054d04be03a896e816f02dc019412b902a3332084c1091eb237d2084cff7002e3b0c2ec82bd0e7a16ac8d985a1021206dc93f94a10f121e643a486268213550469b8ec3052a04ac9688e2b0ba604246d3807f101104ae6f3812b021238ac76a82f1112e20d409745ab857a1cf42ec8fb9057a1cf42ec862727061ab215ec1091eb23fe415e85ab2b1a3b0c2ec87330d5e180c1cc93832ac51abe3998ec31fee0054aa08f591ff2176415386af0f1e1df4ab1478f8e663fe481791c10bb23d647618ff7002a550415386af0bfe32047e8477d8ad247ca357cf5d0f32436c2d288270efa3d8435745ab8b5604ac7618ff7002e1e3c14a8e2b0f12379ca368897106a208c24f478f8b5604ac0848ec3052a174c22b45abaa8234da15ec12b02123fdc00995411ff240bc2fc8be1248e41a417b878f1a76235c08588051a9216ac78c88330ce60b9469f92d120e20af23c7cec31fee008c084812b052a222c44b883510462f2409645ff8bb21ccc2ff41099ff204246b2412b9ff23592084c109025638ac25f95411a6e071c7114657ab020f22095cec32a82195c14f812a8caf195c084881d1fee008caa08f591bea34dc6d38dff0ba6071c120807f19aa388c08684a91c2d1ab600795628caf40bc68941099eb240bc08486570d5a485468c46ad85d2042c49c872d11264d246fa46578cae1ab22ffcfe727aa4f4c2ff46adaa8204ae0958de68caf550469b81c71c56180c3ca8e228c071ccc2ec86ac877b195c3014109aa82176408483bd1b7e34ec6168733038e38ec3ca86ac877b3fe481791c11fee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25e453f8477018e409c1f0890b150a20a4078821f0462270214bc103257a007c948425384a62a1a142ca73014227a212cd00f048a00541d2423d847a14542b042538142280211dc23b06663b0c091423b8a2e0ccc8a586df252d07c61d48e2f0741076621087a083630ccc37c87ef027a146411b90ff099a1d0a0d6c2e505ce359a0b8d52d1481059608181ac82431ee43b2401982ae006207cc5450b11038e2cb859b09b5024628586f72299022e19c8f6c80fb19e49de4005800a01f4048808a815307646b14091a09216ec7a091ab02fa060c01a807509f2059c15c87c10f6651349fe827f258e456a045c07d2292001401a8075012213e4894808a8123001403e8035284a059a03ecf59000a3d04090823b000a02a4152829f00fa11c404881790e8a4c0c0718fb502ca4cc47be80f882cb03ec6e88d771baa370c6928dad1ba6365c11f85e907aa00b41f586a50c663fea07ccaf126620c741e9935707162792071c103031e16ec0b8803500ea07c2048c005006a02a415281210476094c12585bb0aae0244081807501c501f608180a9054a048411d8005006a01d403e8253049616ec2ab809101c705fc495409180ea4d7427c92a680fb024411d812100fa001401a807502f205940b8874526064d7c8b78284812308ec1a4812100fa001403a809102f2038a048c23b069202a4152812100fa001401a807504a6092c2dd85570122038e3a2930322d10246081807519a2024407140a98206001401a823b024201d412c80f90692464c03e94ab26ba13e403c8e9900a20a5c142930302fe33441558353034a06c423495670f664cec92084391606419c0544353800a00d403a935d29563a6427c8033232652140c482ab2ace02f492094ea855714540454297800a01d414b425981f20964a7982a6852f520c09a935f01150a161a4800500ea45a49af933b0555096611d800523260484142810304760484002803500ea0d4a07cc103000a08ec090803500ea03e412c829706a705fc0bc82532a2224aa14bc25901f2001411d919302420a163a29303052e0a147da82ab89a62c0c6bb4285820605c401a8119054e0d4c142882c852f048411d93030e8a55da12cc00500ea08eca42812100fa00cc6b5809b08e2464c03a8065017a10fc02e879f04b22b9457f84db0a2e530c60f40f98476464ca42812101f202f421f879f29d503e6153800500ea52ac07c425b884211ba045c0750916265c1a4407d847601f4090916d000a00d403a803326ba4654759808b001e1a049988dd11aee37546e18d511ba6365c6e2823f0c6650f426986510d464c0c6e784a91b9504868d5800480fb001411d807d024246ac129cfe11baa370c6a892151b5904867da800f0d0205e47f993030e8a14d45789331052a47b4021407d847601f40c791950b763acc746407d800a46ac007823b006a01d49ae84f900fa4c0c3a284d715722cd435f93c5161a2f44979407d8206001401a807900a246ac007823b19a245b48ca8eb302424b4ca4282a7052e29ec6ea8dc31a4a354403e8dd283b307646b3423b8206001482485bb030605dc7ac91ab1e8205ac0be803500ea52ac9ae84f900f224ac028823b09b6135ca85852d07ba1e74a7c423b820605f401a8075125613e49ae90490b763d648d581832a16303445d8336841344c4a8541f1a3ba24aa083c10719e1070e007833680fb0bc43bd89ec800b07c47ac8f670412001469a900f172e00ec7a98e271d0636948d482950c660ecc3bd80b701ae08ea002c2091c4e094c74181f10412361c0248c5f18c63d647b380290ba20a741f4888d112e224c4488ea9106a208c47888fb014e127c11d818f1fe616ec1d9877b180e3adc2d482e70b5a16c4316862f1b761b2c74687d905ee096c00280ed1d7900164118003000a1df405181bb0386218442f807d03fe1eb4374815084a7026c1048c5f18c6361c0f88f591ece389c1f4888d020a094c29a823b06f6369479382aa86f7091400a82470b7214d411d90fd04124434148837b146a545419c90468557232494a425387d2224447d88971046223475c85d1009208fc62f8c6300520f5414a829f1b4a24441f68633184628e491093c306721d4c15582530fa6041c75f88490d521a8416d8dba841307c47ac8f6704de1734623888d112e224c4488eb9104623c447d8209047614d47f982951b120ecc1db8b0107b23a0c14f83b91ae638c45068005197e24441f68c2324421a1c07590ab1f810f663bd8eb70b5216c430786ca876f08242d0823a841307c47ac8f67188e224447d826f076e0ecc1048d1d201e2e5c7a98d891d0635cc14a877b05e218cc81a860f0ca508261db83b303e23d647b38c47112e208c40b888d0b9a09bc1ec8e831b12114c03392151aea115c086820917663bec64f8d7288af00a41ea83b92786115c12344539b12114c1dc8247242a54cc6ba8007221a28ec76d4457a21a35ca229c0092a650f662e682f1038a3faa1dbc1f11eb23d9c6238897104622342e6826f0bba43f40268b01076e360408683b91d06071440243b9852a00a41ea829f1ae64f0c03391ea876f07c42ee804d160243f414a8f591ece1734137826d09663612136c1c708ad08265898e1483e3344c68881f11a2a46a401d8b0121fa0a540118ff304763d6468285cd07d2223444b88911d72) (ReplayFast.packedGroup 6 0x11fc02a84bb020e15d45b7918f164a1d9c2638ecf1622101c8ab93550571101e02a85790ae61b7c3708af516e207e45b943f98af215d42bb857316ea120c5b441078862314204bcbad00aa310c26780970b3a01542ba8573099212dc66793a31991025e02a84cf087610bc25b80970aea15cc6608bdb274632ea04bcbbb114222d45e78407092a335a04ac7af0571021e1d98624810b15e42ba847d1681015602a8097010a2f0c6288c73087610bc5df939d1771021602a843d18a10156204808700aa00a4393807500661024043805500521c9c03a8c5118e615d42b98095020e140c1fc889911624e9c21987291daa33146748893010a23446158549036a30ca083c08700aa00a463985d329cd02566398beb0e4a2fc2043c40918a2025c0438c7280ab1024628809718e60154043cbb5194a32849ce84331929015620b807508120154043803317d5021e2048ce918a200bc20f876480ab105c6398501005e1c945cf8055012a338a02acc73005e1c940438cef00aa3044094810719661d5c27841078812476c26c4087806231cc01787250d721afc6718cb300ae05b40c1817f010e322c08380208a03105c03a850100662fc2280cc730ba6151c4688bbc882f31cc03a840918a2025c5e18bbf17122e142a38727119a00bc3fe8899082e2ee49c98ba509e22e8c5db8501216e2f023b2c43319811c962e9872487f30fe43abceed1da91ca663985d307d6224c4688c51083e151c66b8cc1195e002c66f472798e6174c04b8bc3177e1c965ea85468a0715dc2b9926f2691107e94584168813314404b843f1759025e6288c7318d6173c04b802d20120fac20f889311a2151c2048cbb0862335a204cc7318d6025c01685cf07d6224c4688547118622343fe84090e4a10c42bb85730a06337a392c00b086232bc1fc84f11736248c60544098b9e107c625409798d631cc3948097081210bc21d8cc10ef2151c46888d311fa244c9018c210e4a01042558cbd0e4e3fdc66147278e2a47543668c7d05e22ecc64747258e52025c217840909722f6a204c0970e5231ac639840919764e9c45988cf0a8e10ec6604409885e025e3948c7318d632543938729192a31ac04d8c730af215dc3928ca10ef2151c46888fd2406307404b8be90812108424d8b6c812f025c210864389362daa04bc0970c8615d42bb85731fea2dd45bc8fb122391c9639487248e4f326c5c287268e5331cc6358c43087615e491b88a111a24ea2392c431192913c62bc85771311101e04085790aea4e7c392409598e615dc2b9926f1825002e278845f080e2dac04a859b00151c9e2188ca08a0315dc2b987150a022304a0946b98aee15cc35c47258aea15cc9d046d38ba6304c7c3888f0b5e23d235fcc1307ef3bb41fb46b98da6304a1fcc5790aee0fe235bc687227e3f04352883910921794922446da0e211b21c6c1a5071a07aa33cc2251b19194e82093b08ca34f3c96187f68c7708949b346358c0e0012300c7dd22322b7a2ffc25f230517ee4c38ae315de46745734597832a0d0a2c4c98715ce2b8c9368aee836f359c38b8d628207040c0db4565820617fa2b0c10314dd15460818d6e8a9f040c534453382061ae21b2c10306c91206081848085ab040c16a452d82064732269c1030e4d13360818b928913040c31d44698206534222bc1030911114e0818e588823040c35b4169820605a21eec1031d25085e08182168017040c00543d982061ca21e9c10312b90ee60818564810f040c0434269820609a21dbc10312550ece081882e823f040c08f40538206014a1d2c1030f850dee0818724822b040c08a43678206104210ec10304390d4e23c930086931fcc242854f20cd0c3e08187e70ebe20ba15cd14d09364ce2155c1031de61f342e240f59fee3d6400980f483db015c65c419f87ce294452682ab00ea25bc9848227061e067c51f81ed272e0ae478f8a2c83db0e340d2822f0a7a44aa0cfc30f07ce01d44b7822726120aac5288b7f033e026c0f6918107fa292429e909883db1d4c5278a4d07ce236c48181ed2a320dc49c2878083db236c4818753149a0e5c9c281ed1ed20db451641ed8a7a14fc0f68a48861f01d4984896f0556293c5268a5107ce2dfc2b98233296e338465688d911b6240c15c8a3f075a1d4c1b987850f061c2492242b99436250449f90b107161bb451142ab80ea29045268a5107ce25bc984904504660ae404d82ab147e0d9c66c813f0a7a14fc9518a48855708ac15542b9949a294452083e712de411411993090456067c51f82ab855654e499442ab94a214f429f8a49207e4164a3d93131ad1067e0818a4d14a20f9c18e8233033e29041b3807512de336486b94650a7e03049898a49034e3a4a0cfc3e714a20c741198a4d033e288c49b8a1b0aa20a2429f8933025d067e03a83e714a20c74119822f0ea625bc11382ab09160ae42a8901f051209d40cf918111b2543443a836d06890ae608180e107ce089c528831d04665464aa383711e7629240d38756855725bc1138a4d14a20ae4155954706e23e6c79d8a45205a292215cc6272162383c1f382b914a20d2451f42b9a1620c3c15c8349863a08cc05e8d2c863b15141118cad1e4a46fa15ccb210c1e2c7a155c62714362a14a8c8a8b0556351433e80e1276611ac21c8a830a7e39f2155ca89150e)) (q (ReplayFast.packedGroup 6 0x98400242d3a0463ffa14bc73f251902d67a99541017a121421f8471052e1fb434c944d09fa29f49aa866d0a62003c95a80b5054a017214bca7d0fda1a6433693bc85231d0466986f929790a365f68f8b0d3108f61468290840b55ac23640cb803a032a08ec23717c9033e23f93aa80a72bc44ed84ff13ad007e4b5801f135e0dac51e401f86ee0d8a00ec5dd003a091c7f98f592855007603a86b521fa0e4c16d80170dc21ad43c587910f2a4a2400e8449019e1524225801f1f6e154200fc6b523ba1e542568ec525120074224878b0f22033c2a492810912112c047825921aa0c1c029811d091608f42cd801f073d0476309817f1e1e153a029c795251200742248791019e1e2c86a842b04b20c1c35a91dd0a92122422582d300421544309817f00a5033e8e383931ef5007e9258296803b130c35a855b05ae007c12c801d05b6005c2ed824d053e151c93b401d8f221ad42ad82d70f16176c00f82590e020c3447985331df63b3c1dc856f05b6047400e8795279a4a7c047840d249a06240c582350916265c1028065073e18147058c770a5e347c2b68e75230a563c0678b311e1a51522b6cb51165a2cfc194945e803f15bc35a855b05b6007c3ca93cd0ad90ee62b785db0f221e2c36e83b88adf1ad42ad85db0f221e2c7db825905ae1c047db88f30c4a1a622b6c5db2512252c5fb8551088d15760e38d5a8ab70e4c47544898f221e2c3e3830d091217122a8d24d091515264a5842321a9151e21186fc8a073a8490f408f873a43f4047400b80161ada107c00b041d140600588c889e3002c7df44e7801618a2264c00b20f512960058ebe892b002c49344838016468a20fc00b21bd105e00588e88813002c42243ff8016210a0ffc00b03fd0fe6005880a8737002c41b439580161eb21aec00b11dd0a1600588e684b31e443c58366825701248f34093a9a60d7411d809314320c6c50a408f827e0e7476182850af60e541ce839b011e1ec43d987e50f26403c1228247002a005c2dc85bb05220b6c793931d27d62f4c9c885a504560a1ca7d81e8811f15bc1ce8245002e15ec1ca82470b760b6c00a85b9052216dc00988eb0256023c5fd8fb1062e099480f825882570e747a9408f9e5a0a142bd839d073608c41fc878d07fe023c7a9800506c206d4793931d27d63d044758f331c62112c238812b28c9023e3dc834f011e0afa1ffc39d06990fe62b7879687ef2ff447942858af60e541ce83f7050a0fe438383ff142e08ec761951511d63d041a68a152afa0b142f48db1140e33fa1ffc2470b6e09140098ec3000a08ec13343f98af60e5477d82850a2e3642142c57b072a0d841ce80750736534c142897d12ee25d41df83f910fe0b0c77d88750aba3be44bd42858af60e541b0839d073608c41428a7914ea2a4411287dd07860fe443f82c31df621d42ae8ef9151d0a161cd839d050a29da1fcc39d07ee15b42bd83950736534c1fc83371f62055c18b8ec3050e54549f79518850b0e742b68fb111d60e6c1ce857b072a0fdca69856d07f208c426d84d909fa3bec22a85a5050a11c4143945122c10fe6a8488eb2a5d0fde1ce8a6486bb298c50994d3064208ec53042dd88f2474a15cc76722ad0a166468311255105864c98e3529122cdc4c88cad1d2e236c0fd91008287077c188944f02862d844ce89ff16622a1405087d7210203040638e911685050ea2781df0622050c2a28a8b13462cdc05087e3210203040638e911691050e0ef944f138227bc50287d50fea050c443882902c214f418883a913a60ae411d89d30622259c1ed89e3275e449414242b9940a513c33f86c909ce27ec5d8903f15450586188896721de42044d989f8820f2d844ce89ff16622a143eb822d03f643d2066c5f702c24eea02ac5cd05d607247f5400b8016020c02a409789fa062a042c235232d002e0668c5108620ae40058085012a0fe415c408598a2021415c400b975a025c2ba857318b60b7408381c70a92233446888b1112612541f480cd18a232cc0058cda820f0ae462880cd020e025c5eb845f275a10245e38bf1171a0d745f7850927750b765d68097020e015416e83ff17de2fc41f483f711190ffe5d68097005a15e42ba85770ae6071c2a488cd11aa23443fe8835112633b42d38c2707fd102662882b9019a117c284917e87ef1ff42788c09178d0b7604b85cd175a00b41fb83ea819b2eb40668bbb11322234a368096819b0b740838097175a15d42b98cc117b6071c2a488d101990b762af82b98aea15cc5aa855308120c4434082b9020e314404b8bad0af215d42bb857308fe28244d280a105ba105c1f48f91111a16c4458849317c6071c66b44178812314423f8642881301d4628809707c6122c210844885bb041c5d68bf1038e33a215cc56b0572025c1f185750ae611242108b5485730ae42ba85730af22dbc0838c5108624a8a15cc5750ae615e45b781a716d6156ca6d4107820e39ec02a410798a2015425d82b9020e117ca0f410798a2015425d84c7020e0ae40df93b52035025616e87b10129101e27992f909e90ae615c83f998a215e42bb847d167d0ae62ba85770ae62dac2108b74820f314408383f9057210845b542b9890a3142083cc51090a015426384bb020e31442bc85750ae611fc5b787670572175425285f70aa10ae62b9857918a2) (ReplayFast.packedGroup 6 0x23c0cf45499ee24c622a3c337046e565a28fceaf1a610e7e1d0808f073d12f61c59192891f2cd41bb8a02886b122c4cb800a882718f432083a486871014a24407da89a19d403e430d96c2147c59b43078dca490c303860085931574424426598021c82108c14122a204e410842138fae4294a1842078ea60b141b6834282df17042dd8265269505760ca9138824b01d42df4099a4ee0262091c035007a062a086c48b084a11ba05bcb6716be280c6708b62809f062ca1c8031106101060d58ed280173d64005401d92460012005c00b016e013a005c01d0016383a00ec041003a02dc709810d1b661ad40c58733060e189a086cded2a8234b430380411ab63424627810b1d860a5470885d124f6201417285011bba4b446cf40b79eb201046ad801d1c1637b401780b7006a40bc70787150a4210ac4478db31002048c1828d7f000a2e6205bcded0ba601046ad86c1189e34240059349242a383c4468db31d7202dc6bf92631fee3b0c01d82951a5a0434a9192d11b3e156c708410d852a01046ad8feb1fd2071404e8e091bba3bec5d983391b3e206470840b7803a01046ad92151b663fdc0099247031501065c1804100163fe470740419fe605dc6e4902f1c1e384400e8e0b1c261c5402082ed1bba15cca008c291b3e34b4a3784b9086a382490c8e0c80830074705902f1c1e384c38a83192859007600e80b70016383c02084a92a82414205bc4ab008301040868e1280831b0400e80410016383c2cd8d5b0982282c05b844a808301047fb801d1a1213146ad8027097a38347048e0f0b9641445c38c291bb904362ee804d0b4d00760c1801d009f46ac709401d82f2356c81781231c1d002e6848ded0c0e00746ad800b1b66013c6e4830d024a311c8fc8d7f111e200444988c311e2173431186ad0e2e382c2bc8df8809f00f46f68c470c0e00a41828d7f000a04aa005c01d1ab637b4684804f1b92043400581259fe6384a005c2431ab637b4623889311e2225c411888d0b9a00a41ea8c4f0d4a0b9c6ee8e1102f6382c38a8e65194614d48078295053e34b46cf92950b660fb4319800b23d50436623889311e217340148ff31c261a94367816f0e2a15d43028e0a809f00746ad8ded1a12311c44688b10b9a181c014830d23f235fc02785ef1c26131c25d8e0b1c12084c8db85771bf1013e6f68c4723f2090c4468eb900520f5462782e305be384c6ee90cb0a9e4a2414a8e111b3e34b40f292950b660fb4611809d01d6039c15882c9032a1fec430804703fd00760948643025237b46848c47112e205c41a85cd0c0e00a40278dc9061a47e45ce806f1afe37e40048001222233c440282eb1c26377435a9289003a15242a38e0d0966142c0ae404f9bda311c44888fb112e205c2e68607021a18a4705804f1bf23cbc6bf8005295d013e623888d0ffa013c9e08e08821b04a4623888d11621ff430380291c2618e46fc8207009646ec471804f1c123b2c351810d047e09044a18d7f1b3e1854a91410d821a1134458848f287a01ec2098c831c05013e3038eff024a0bdc6bf8005009d18a625f86288c87190c7098d5b1b66042c1218ded1a12311c44888fb111a17341ea8faf100a0b946ee92891a5a152470890fd052a0a7c6cf85b307da0b2c9108687141e274424ac5e50929190e6ad8db3242a37b231ccc47112e205c01486071e5e35fc002925e8c5318a46ee928920a118a670685a724f22ebc70882950d56367a311c7171d6215d4302c4c11c1915ce6f681231ab637242e6807502f24e4c0198e0b1afe34b4016857282473724360860702462f4a2f7c7170da5176e4068c468b4f12fc261844a8b3b0074a50459b9c12384c2cd8e13021a40bc6848ded005e0f5476185d9103a01346fc8d2d1daa012c4468897278620d46cf8ea3053e37722cdcded1c1204346788dc88af7176480945798a0a15de26e911087ff0ffc42f82ae8aeb1de47084573a37a441c290456fa2ba2d8a2b6c7f5132627ca2b0c1df298d01b601285c900d91576373874d0d861f44142891683b30764245455b8a024a522a8c2371ef1153e14f90ca812b153404a45498aba34b22a3cd5b05de0b8470980891b6514ce115813f1ef114c60ac850d21791206240876b07a513365fd8f98895b1cec91844898ce24d7a015c02b004e33d2208c0672785101639e80fc84231584aae416781b245446b641659b5603f633987ed2892186c30e81670422059437c88f30ed2101432090211e1e186407e41678e36512476194490ce60e94395876908d24dec05a87ed02ce4ffc3208e851eb23fe42084167a89219cc34f902f28950596a24861d0c3619ccaaa84cd0bde1bcc141816528a6059c59482be8277083409d446d86fe5172227c9730009002e10f800a8767218c1ae438d80ea25e211ec22f071905963f6861d0c360594aaa81210c8208f212dc6230bee0ecc12d885884c7098c002442b8d4a0ba498742bb85760a7c9fa440d9c561c5c7134409a20210221ecc75b07b10ee64df85f70c710d8e11a8157089d0c3670782711a110c1e7f885d513790b568d582d485af01d498442d5860e08d478d87b1232601d47a0838b05aa3acc842906f0b8213e416d42d5a3263d041c582350e360b5416b95452a110c1e11a8f1b0f663b9401a807885ab01d416a42d7a05e41244fa800484c3))) (q (q (ReplayFast.packedGroup 6 0xfc421385aa8aeb01d44cf452b95de0ddc500447b81ca154c2bb42c9870a2bba057c683059100ce0578075007600cc5ca42c98c8e0b221abc02d221107464b38479140103fe07f81831bc205dc18291ab0aea5494a788af081ff0c146d780ff052a14d487e95611aa503fe6818de5188e0c146d7889111f62234458853d005a026c0e8840f0a5610c4005934f0d363a2c07f87350b9611ec34f862b089a0d5a295c51b0a5648946ef41d19bca340c2e48c47112223ec6ed802d111a2264644800b0abe0742279c22509e50f7e0028a4c806f292c52094b729c2410a018c56b06221cec1ef867126be00c401b844a87bf002c18894ab2506525c6468f5907bd1cee18894ab1eb211fc7a083df817a4264224950107bd1cde11390f71e911ccea9c942085272cd41498b5e8e63003ca9c424da21a0932155c56905551cae09f87b5229d03d604285f302ca46ac07a46ff8c0e1a6a0adccdd0c9a056a228c5f30dfd049e03a83bb133e2d741138aef08a22804717808f027e08ac58f91a116ca049c82184fd0a7e43fc5ab8b0b27e6467c5a7445196ba06d41bb90430a7a15149a38b650ebe114230ac9670c2a266a394c08f166d0ffe1d883fe8e4f01d44c342938526517450144f18fd211f483342fb818a0d74278886305f62492266c13f09991c9610f822513dd1c7e23f800a8e270e14274470b92ce26444d1864313351bfe817818a8d7710ec00545ab89fa4b3c24d85aa8d3f263c10c89a68caf0fbc4df44ed853e195a0edc34327ce048487285d9053e076a0eacb31133a2d7c576891d1699074603a84ec832707440ea81931ddd09261c982488bdf17bc06a4623862a477a27ac2e519cd13ce97f868a892331fc542441da216000a168c51b136e26d42a089ba84d326b42798ecf09ea1bfc10582688227044c16843d78c62179c1eb85c91092012c1eb88990ff61244803841c8bab228c8bb8fc08b3f042c2cf45c38e161c4c38b84a48b3f01fc4038c22893b12742cf894b28051676a84856585de0b8c6a743b984fe48021d7c7450c450e0e0ff886105610c3e3af93b882bf133c94f80850be6184c0b2815e82df1f6c38f8fb307f9040e6028921242d02fe05f859d024102fe0078733066e055c2ea9292810b1ccca5880bf010a3d5c3ca8120810b52c42ea8733010a0cdc0ab91a9002e02fc08185f31ff246ac83880131d86170c0b781210ce60eba05fcf590baa17cc7fc87331eba52c40428337017e0e0c1dc40bf8e661754a588f590be63fe47ae91ab1ec646a400b81c1061e1a7c81940858be63fe48d590711eb21ccc042800f27d208d42b293250c3e3f9c35d863f08ad023604680be8dab031c35bc6611e3a418a2f9d02f0e62175426186271a2e17cc09045c1838e170234ec51726610fde3a186f91f110dee3f385d50d6e1d6c1bd43d99df61692043c0870fce1a74336866f07b21b5481d43d9810e1f9c3b6410181fa1a4c0e1815727063fdc87280170201021e07e8dab01fa4e0c3f381211d863fdc2ec8399002e3ee4043834b2ac503f634987e717fa0fdc1ec80fd08d240bc1bd87971f1210ec30947018b9e1702379c5c921811bbe88784348dcf103c1f98bd8880b101437746e38f461ea434746c3955a115455a46bfa9e252521b2c05706c91a1623b8f4883bf04fc9ba4161849e18d20a1c6850ee20d72083c1df0286041c9958161115227ba34ac075086919eea6a8b5e8adf15bc4d0467780ea4cd231bc13f04563eb40274575a0920ccc4fa455799f233fc17490fd1a29121e3ee832921e5059e18c851720b9037628b848720fe03740b344878cee121c33d93bc89030e2c87c441380ca38b2202c5450ae90f4e04d946886ab08842a0922885774c5c6884293966a0dfc501401b8026006c12e909284f741ac62b863704f504867fb80152a820f4c2ec8f591ff240bc76182bb0e7a186c153841305263a140908f631e724b6215dd54107a62c642ec8ff9205e0aec761831127064f9c3718355080a558c2ab92f7256a3a2c4d1898728c62682202c3d306aa17649f38fb712110d5687285f527063fdc00a9541163217647618695054e021c1498355001e16921e9c2bb1d8619cc20283d30d2a4e0c7fb85d921ca550400b8fb9010e17d415393f50902558a1e9c3d3080a46c21e9cec31dee42bc20293e71fee556464042bb9d8653649f387e71fee17648729541002a005c7db80871f7217d41538761217e0f4c15d91468d731cac3b446b78f16021a35ad1911b0d1ab603a873684131ec410446ab8e8a293a182c305002655a234fc4270b890c0e138826f060519fe77d93da8ceb0cb4307945b078a1eac88c411d9eb6401408e46439962231c8304641813e1ffa2f9c731278e3f942fa85f304b118f627e8d3c8c7308c459846298f7210b2311c0052606293a30ac1a70a610b0606081fb1e060b02302c2f11a9d06b60d695248c03117c2244357a8120d5a0aec36b02b90ee628683b883c711e40f141218f5e0482284c6dd1f8502562848094839f028410f81ce820316dc08045ef908e24ba2e5c5cd154d170614d8b58814f0a6405345bf8b06563a2d3c7e51715166e9678b5c816f02dc4d045798b82099c2e186b5270115de2388997084215dc1f784428aef10840d58bdf2ae20fc422145759d2e32b40fd949911b515cea4591488abb) (ReplayFast.packedGroup 6 0x2bbc0878a0101e2004409880db070a0e3c5b240db81d2036c093810f268e00446f1413181d2036c093810f268e28040088b1f06d6378a074c0db16ae043c5008197024e2d74111934701e20d8403a899f046a052412983990716051c5b28b1f15de03a41d6814b196a44fc43b812903fe0514098414b81e201d44cf810f0292094c577838b163e0b0c16294071615052606d810f024e4d1c0088149150e0a94699414995de049c5ae8075133e036c5ab810f14020d84353883d1d3e43bc5a28839118a21d40789347002205245b2838f163e1d6448f827702ba3be48398275156e2c2c161840f06623b741ad414981b62d5c0878a0106c2049c5ae86a71e46236c41c88c5044600448c0906108e2103c7ac8442828f043c50080f1024e2d741cc838b16ca2c7c41d8aee821f043c0478b64821f049c5ae8075133e089c0878a8701e208bc008813f1e0e08f458f837115de04c60938b5d01b62d5c29f875101e204c40c484fd0a2e47d48974131866a0cc4882410f81e208bc008812716ba036c5ab83971f062c7c577808f16ca14fc1b68de281e303c4047812716ba2ccc06d8a01268e03c4008810f15de026c1bb904308e24142078c0db01e2129c04d813081e32d94599830f024e2d7406d8b570a7e03c403a8b330452004410990431f4e3d64360847109fa17e4225872b09b503c6078812716ba2ccc00880db16ae2d9429f814702620c3c7d384fd03bd051e0938b5d01b62d5c5b2853f1666026c25380bd150e0df431e8fa68263049c5ae80db16ae2d9429f8b3300222804aa586432086103ca2b40f180ea267c0938b5d1666004406d80f1011e28049a38aef06ee55b4821410f81e2049c00880db268e34ca078c075133e049c5ae8b330fc6036c5ab809b011e28049a380f1032e43d49858b63150e2c7c36e824881e3049c59980db16ae28049a38197090e2bba008c075024e2d744cf82270ad22d943ea853d01b62d5c2b58a01032e004459984a72a9643d4321809d214e084c82186310b9e11d47738eab0835004606d8b570ad628040cb80f1024e2d744cf82270ad22d943ea853d12a2254c005899700222a1c129838726fe4d644968f11107220fc327864909fa231483092fb081e1234351846b156e13240a2810f09c2052424b8b4f117222d427d93f909ee05442da83f316c61b9412a86690e2a17c2008c1270ad22d944cf80f10ad62804005899701b62d5c0cb8b5d044e1f5429e829502622adc00883b1018a051c83092fb029624b42048f1103e6173c351810f09c23b9c45b8496829728042b482c916c9051e11388cb10820b240e94131a16211ac80f8b1f081e09d41b98218802315a45b2899f01e215ac500800b01d2027c04e8295024e2d7423a899701b62d5c0cb8227156e0ec40088bc509fa04c41cd88cb20c24bec207848d028e08d47b282690f82214ca53814c8263049c5ae856b140215a45b2899f044e03c40058475052a027404f80e9156e00445e28131028f1c6c2cd4131846a049c5ae856b140215a45b2899f044e03c40058475052a027404f80e9156e00445e284fd029205144cb895112a613740988b0b028e1fec44688bf28da14140a5941f09ee09a420187c1029a04e40a0919a829b08d4055918707bd052e27e8131046a12d425984b1030e02ac8d39187149a09446c74149829a052c5a78b0b02633dcc1b140118762036c5ab856b1402065c0938b5d0ad22d943ea853d12a2254c46c88db1e5223141fc890320c24bec087848d002205340a58b4f1616507c2868f6523b23c22008c1310022506c45289290836199c15740f1824e2d744cf822701b62d5c2b48b650ea21f5429e895112a611c424591810ad6113446c88db11be23945008f29118a3c8c74f8889032e4dfc294840525f632c45438b1f12522ccc8588ab707620314156839b01e203cc1578049021e027404f866702a5049e1b28fcd166608c45008221283a2d8c06d8b570a860dfc10986c915dd036e06d8095169e15342ba85a3168a031c0938a01043e0ae41e18b65030a2cccaa583ab0fae32c4443887f030214541e5882911561ebc840822d1e92026c129809d013e01940a4840f0a76112421684b91ec5052643a895112a6466422c845b156e0fd43328c03163e065485483f904f2052440343c3a49a036a15cc0db05720d969268b6485730d842ba812701b6168c5a280c70a9a1dbc0c28b330fae4dac441888710da22ac09e83cb16c6420412983a306c2415c577840f06521b248cc8ab7235a0ee20c2c7a501b5049e11880db8aea039421a8553024e2d942ba8b5d08f625444a980db20b228042028b1e824f15d423d800b024e2ccc3f5875f19ca0ae41e1820d041608042aa857501ca122c5ef8421129648f4237849b06ca06142578f5a8573049c59987eb0ebe15542ba8b5d08f6089c07283190a121e5c21a8b630d821b8436c894b200218fc15c8b4e878715d40728cab08690c3e1bc8aee824f049c1b094670a55049e2ba8b5d08f64c04821853d061e0f0c5b28421247a126c093859a87870c3c2ba8b5d044e1f8c1e1888711c211ec65680db14010c3e2ba8b5d044e1f8c1e188871052238423d8b4521de026c1878b65195a51a4500430f96ba15d411387e30786221c4148b4521de026c072848b08f6410c29e9301061e53b4284844707de)) (q (ReplayFast.packedGroup 6 0x2cc438f8b2b21de028453b856d017d033e59a956527e213f49609113165d02fe02d8b2b13de01d44c88a410016033c556866b017e1f043dd86930cde0014127892510c2238465682ab166d02fe02d8333001602fc074925b23620402074cae306662cd407489ee819f016c5718333166a27bc3399153017e033c074cb37253a32b42a281f70b19033e3398b350fce496c85d828d0c0e02948d88c85165902fe1b092b50242496a044c0751322002c7a4814480b7002c24280890666033c18c805b0776002c03a899d129a253c4ff8b5f0a5e2bb41128adf1106221c440891b1156240c05f8b6108fe2d0c063863b01fa02740e38146817f0224199805b077614bc03a899d001611fc5a180bf0a1a054205fc05b019e27fc03a899d01120ccc1dd852f00162d7c18c8adf110e11fc5a180c7045a2a142b490750fce1dbc1128829029a055c5a680e90dd202fc07c8fb1236250fc27e831707b214b426a40cf801611fc03a805b046226741dd8089066614bc0ab83191686517c0328bff09fa033c28681d4819f08c40478b60811303941dd81490e0e54e43ee80cf00b6002c03a8eb3210a041c1278225242e220c443887f1102246c4558f29120612144a6894f13fe1c7c5a180c7202e18ec55a809d04be054c9f78b610112068c0a38aec82a71c1c872414d9e92002c23f8b428293033c02d800b0292052e28b87ed0e8e40bc3f68180819f016c00580750df2041c0678149890a2d7a083c4851339033e072800b08fe033a072c15701c9033e1dd86f92a72089490b88830fba1c0c3d886e500b60eac005848514962d0c5a689ff018e517c1168065019e03e427e818b0252050409c8aed0502052c07ec86d16c24d3436482f481f321fc794888312361f741dd95390e46428c0a4405b81f2115427e805b0016057407c8455115214f402d80fd011e41d427e87e700161d241b3875f0b7e3b3c23f867e81fb1f8c07c8455115214f402d876f0b0601d43e090db0e063ec41bd80e91a3d03e602d83bb00160c64a9c808f01fa1be4927901109fa03dc980405b820e055c02d831901cb00c47d1405b82ae041c03a87e30452160c00583c508aa03e444384fd11c22ffc032805b1a3e517c23f814c80b7041c0ab845509fa2ffc03a87e300b622a429f853d01f204fc2c1800b181a03940f692a308fe2d02083c10700ea1f8c02d846d0b060eeca9c82931152115427f8c1909fa444c4fd41078776160c01b80750fc6016c23680f9064e274a07cc00b016a1fb403a87e300b608a42c183bb078a22a407c8455110614f427e887102a642649f98037020e259c4fd847f13f2517c032815f0df20ccc0c0d54d0e8d057e4e989e307b6467c96289e90772271a0a9c45509fa22a42c18c19027e08ac87f815325c9016e02d89a282a708a43f183c510fe21d4454853f18322c1c71791411636064410340e582b201d4226848b0fc613f41dd95391152054c072805b28be01945ff8c1910364534457919482a722a429e8075134603e429f861481cb0394226848b09fa057c0ae83bb2a7222a429e84fd02b2054c1f99131270e1f047d8903b24b5057e072844d091613f411283bb00b605640af9539078a517c45480f910fe019429f8f2917fe27f401b89c717621bd44f1415f82b2089445d83f302be0c641e2945f01f2221c03288ab17fe423c4e3415f8dee1fb428887470d2640bc3b4815f0315057607e91c482a7056406384fd044a0eeca9c83c528be22a444380650a7a23844558bff211e11644e3840f06aa41945594151877654e411283c50fce292c0a88ab51fbe22bc0b28c0d0385054643f8f29110e22ac84786f507e63034584414d968e2d0c40f8b3e81d303a402d414b818e15a483a887f1e52221c45587e709fe1ba455a866b23320abc37a8285081e09d4584874b0c8a339486a4149877654e422a87330d862d7ca5f8b4c819f2a04a66405b8622016c3f680cf001604d47648c4c819f016c05a847108fe12145a48b61019e052439b84551152019427e853d03be513a0a4c14914a1033e2388a5108fe2d242428b6100b602d49f980cf02930c9c57940cf96a6031c11283ab078a22a431d88870a7a22ac84c8a05037a07fc272814f17b22c3c2078fc9188a010202dc225077654e45b383c5110e238445580cf00b611c423f848516922d8495f88a909fa303c29e81590e42126c40d87b90dce10b202dcb67044a05241a48b5300160c445b08c4d193a3a44210853d01be016c233911b0d2d0526005831106923134748820d0aa614c2067c225077654e41e2888710fa20fc5b3831116b6525c5b08149061a22a427e8c0f08e231340ac9171029628140cb8151019e04a495a8586819f19c41029071093a033c1f7814c82a30c44a558fc519724544222814d881e07842468f6509ae1b04183414b82962ffa0a4d497077654e4a2781490a6601940a5847108fe517c5a4414b8622002c8b3848918990526a4b8b61077654e45b38a5116a6303c37484550cf211c437f414786ee1e1c3648f7f04261ea43a6874f0de60772093c2270c721c92078cb37166a0c444c895391662089c3e89001020e2cb409380f122aa1d4404d9469165d051623f8b2a82632cd407887510e422cba093c53d22ca4b9a087d2e701e3265485a40e9a4b619bc8ca93550555036e3d581028023) (ReplayFast.packedGroup 6 0x30e05c81c3017600741168fdf215e0dba05dc0b903860074475834d0c2502e600787ed0172030c34c4031806202ea061c5170cda19bc3e080b90fda1c1205cc0b90066030c33686931eb23fdc00a94ee8187145c7ac80f5205e030c30940f59d86145c81786b9074a11a41a180f50066086207acd3d0745030e3f6816501ea0fda05cc7ed1d9102d6238805a815b030c0794033803a00ca043c4391b3900ceaa082690066145c01980b50fda26e401980b50fda187430d8c6c80671cc4019803b01621cc401980ad1ba6340404386811d32525c05c8dc3088210dcaca843d1b9e08045bb94b881730a542e8802924ae0fac51c8dc71122365c21c88fb0546373c6298dc0815b3e8c05680b88067003c04380330ac102ee0d2830301761332181c1a51f450bfe00e8d0085fb40bc22740cb8e0e032a168d10d048d0b3638a93491182141a164c13d096a4fe2162c1e903bd066602480a78c6601fc012806f0ffe203c4098eb91092029c0cc88188573499c92987ab06a107f623c84ff0dd213bc0fe825483b719cc13f907f003a3c3c1538bf5060a076c9aa84ec855f1eac93542ad8dba169a155cd1505e233e2149c6ed07f908be0698dc0819b08bc066404f827e013a146c02f09e90a2e09f8ad684ef04fc7d04127844a049a12dc56309e108bea409014825709bc09542078b9231d20f5c13f0ca5041e17482cc81b716ec2bc40d1834a08c434a808f027e189c0eb8e2f0e7240bc99685d920e2096a03ec1a5063201f404782310aba0b5c52680d1265207ac528853d0a7e02f484c8a4881a3293c1188639045e041c5199493044a036a03ec1a5011e01f40f894b301a2379a03ec1a504620b5c18c80bd040e508411881a5037e023c7ac8e2f027e13f42b5946909b601f4224842309a5081e11882d7001507ae00880d1148204bc0cf94b309e506962b5813f034a07bc043812126a209da0d2c1eb0666069405e8f59089611c410341eb801e45640d280bd003a077a0d2c1a5001e0e7a0f4c0bb17fd069609f822b034a07ac0f483911ea50a060a7830284ef0a0413b428583a6017c36481ec850304fc00783a10456069413481e884ef04fc0f782698d3611c405a8206821b2f74086425f87620bf417f838284ab11e4281908c816f4e2c36480b684a7108474d425188f23ff490f424d9d2a07ec8aa424982ba1fd44ff423d8a4a052a104c2091ac503a60748041aa1e0102117ca59146508b67ed8e4084330a9c10c90be826704cc6a84117876203141cd4021827e332c010811725ad086600a8ff68427131496d420d8656183c32d87ab29bd0826a94800a840f016c0e14205872e194a0e8cd6306b2357a03ac07503a107de03a870a83e701d49b641ed80ea31320f0c0750add02de03a80b6811b01d404641d980ea1bba0eac0750e31074e03a90dc837b01d4289410d80ea04320cac07503b1061e03a8588830b01d42fd418180ea0a2a0bfc075130905f603a84d082db01d468f416b80ea25b20afc0751865057603a899282a701d44b0415180ea25da0a6c0751319052e03a8990829301d44d1414780ea262a0a2c075133504c603a897e825b01d44ce410f80ea2662083c07512e1040603a898081fb01d44b140f980ea2592078c07512d103a61688a57136a2952069cde504e2340a03cc5d90c4101ce017812d0e5a224c7608f431c4d014614f824c803b01cc0c18035124601e4028824501d2034c9ee801d23260e2c38d836e81d340bc4918005006a092c2dd91ab00f20144039816d02fe060c27e892300ea03a491f94431d6652d43ae8a4681d328b401a824b0b7646ac03a84f900e6060c07482d92a121a74039401da05e0072039c0f101fa03a401a8075235641247ac817d00e62c7427c85bb076e03e410483d081f303e419b40fd81fa5304039c0e9006a01d48d590491eb205f40b584f9163a16ec1db80732a1503f60748035124601d40788f41235641248178f5902fa2c7427c85bb000a0edc07c833707160e641b740f9981a542a078c923205e46ac1d740e9a05e3fcc491800502ee05e498186aa815f0fa4446802d0b9a0f54120829b147206a430480ae81cb1a2400840cf87aa306a060c6a9050902fe19393d0810f15a405f8ef3010e4d5205fd2890f32550492d4089a1fa38aa02dc00b090a016c18c800f01d254e202dc05b011202fc9db8729011202fc9db805b01ca2b8c1998b350a5e01d44c8812716621dbc3649001165a03042c9909f11b2237c3d388751d3e14340728333045604fc02d93b700ea2644093800b0ca6303403281ed08ca03cc7ee8b1723421a4490d40c180ea26440938b31166a2b8c3649001165a1c0c3b7822b027e13f43298c0d176207b49738fdd234204c205fc05b001e01d44c881271662022411d8b35017e2cb4800808f206102fe02d800f14ee02245718157047602fc58b8369166a01d44c881271662002c06083dd034e2cbc3ac808f021e2cda060c22b027e023c10683a1288d02fe5718a77011e2c149b19031018203c2044c00f00b62cc44f780891d3e237c05f852f019d02fe02d8cad12be2cda044c0bf011203a637c814a81131c7c05f831500b601d45988b2b0ada02242978bd100b627bc06788d91e52237448d8b3514824b0459686e9200202949f18607202e2ab49f79030817f016c4f780751322)))) (q (q (q (ReplayFast.packedGroup 6 0x6fa02fc9eb15e100fe00786948067003c041803f00be01842d082a52a8235ac1828005149a00cc0058f59000e0a8414a809b017a10fc219805d09b63f2c020807b14b626ec27e80e914ae0bc40cb857080c3003c15285a11ad63d6400e9541060a001452680330016001c15082951bd236a46fb8633055610fc02e917a80bf3d64041805f000e0a842d0829500c2359c3bd807b9a9a18cc6aa8f6f0052007467c4061810600fc02f800705420a9414a806100f636a46fb85d1005e28e47a1888d11223ae444c88fb017a10fc21c855f0016381c8f1847308ee4824078407b801e0a5415282a1010600fc02f8061000e1dec03d8d9b0c6610fc21c855f1d6e002c6f588f903425312040c005146d01ee0038083007e017c3bd8295054a0a8403080d70c6618c40434061800e01842d886331b3636a46d1802f294501862d084d900ba001c0308df70ba200bc7704061800e173c06b8df103921964480887b192e0e2202fc2a500be55046f2405f800e0a941508d990c6616846a98295003a340c013805f1bae172c005843f000e01747b7405f801e181c21e934f002100fe003808305420a942d082951eb20134aa08a530b02016c01f84db015253dc21c802f0a42223475c805f1bd253c42158dae80bf324c6d48dbf2542381a02dd525035a18146df403f801e0a9415080832a82160428b950c8067001c23886891d12540c10440318b42084a003c007003a344a003c0071fe600cc00380311c4e38ac2068715007e374a019c0070b4234dc012803d0062389c6338f591bea503c623888d1126223c75c88f1100200cc6e98271295a402c8dc86171b1216b42d785e50bc637fc030805b1c5602046de8ccb00be01ec6d386cb0fa6421c0768f2109ce1d4c13e408180b638ac7ac80311c4e37d462380331ba6224c478940f0d5d017e02d8e2b000e168469b80251eb237d40188e270066374c138900b0b5e00f40288de705da3d2a02dc0311c4e3d646fa80331ba652b46c48c47111e200413891b91bfe018400385a11a6e009480585e30bca16b430b888d020a3ae401e8c670976432c2ee8e17052a079430180ed00b6153c6f3805f1b7a04641ba929e80bf0b7c5788113079a0cf457187e109cd016e00390cb052a17742d08d37007a369c03f82791eda0aa419c91df0c464a7c22f80988067001c0198ff31c5500ce7ac80311c4e37d4623888f1002001c6668d890a6a0c146de8033007f05ec70e40338d4a0a540188e271eb237d4623889311e2225c411888d1d72503c00385a11a6e009436786cb05ce379c14f8da716f601fc8e180ed01d60b342a2827a8063003c0188df50212374c20a8d8904d64642018c00f000e131470e85d7007e181c0328c670022133c25c84cb1c56385c71186a3006234dc0198471085e1a2c702890b0102147402d81bf089a106402f88a116aa051445a822701ce124c24c84e1022207fa02fc253035614dc0d7876301be082ca43405b800e12e470b84cb1c46131470e8031006610bc702851d08fa0164066943b1bfe101c10084df0a6e2d2a02cc00f0c4d00ce00586030b0a51cc09640318b42001e01080070212389a003cf59003a181c6fa80211a26001c6de83051b1200148c840079eb237d46b28007242a38aa003cf59281e00746fa8d651fda223401883d50042344c01386c1000e18d4033808901060c1414a8d370c0636f413682430216388c3fd808108623812003cf59281e00746fa8d651fda225c40b8d13004e001c2758d88800f1b047ac940f003a37d46b28fed112e208c40b8d13004e020c0448d37052a3bd4037826d1bfe001c71193cb1bce0a7c25f84b3077900c67ac8df50042359401883051b7a00cc69b8083201e38ac1468de68067008400e8d131eb200c41828dbd281e37d46b28fed112e208c019807f1b4e48540448295053e10740e28de6806735947ac8df5003a344c01380a3052a485404440319eb2503c00e86071bea344c6c4800521a50086007801d1a26374c010827104d6389c20a8d88804300c470e8d65003a344c6e98027006637d4010888d112e223c458881710023bd40378dff001201246788d891c5617cc2ee8e27281e17cc71394512222385c26e8fe9236e52941758dbd0b5e379c0658f748067003c6b2801d1a26009c0198e270be638ac20a84ab05de362470b8049043500ce303801d0956130c0f34031803a025a010cdf51aca3b5471585f31d82389a007c0b900b646c4061800f017236ac018805b004202d42fe4031804202e46d58fde804302ec018805b00661ebc3d987e707520e8c02f827f20fe076c02c80d90282008202fc01d00bd00c62b5803080bf02e46d580b50459016e02d801d1c81016e0618ec3001e030c05c93e7038602ec02d839300be4b1c00b8ff680bf1f9c06180b903864e0c3dc8ce50df9016e05c81c300b611c465480b90386016c23880331eb2111420780c301a2017c21081f701760e8c14a86810b4a0d1c00e8ff7021255bc58a80231471017e00580b90176525c06180d10492181c18c8361006605fc0f681d300be0a143ee83c11106220448d890303ba3dfc29e9050818702e405a81c2817702e405d81211b5502ee05d80b5816a1a6a05dc0b9038636ac05d87e70172070c00e8fdf045902ee05d80c30172070c9f0801d045a3f7c85791a1045d) (ReplayFast.packedGroup 6 0x34a2022c0991a5e33cc69a80b7096e1acc2ee8d3119e6009c5d48d290b9a148444988c3008a34948d48305000e004c87e8f3d0a92348c14a810b100a3ebc1728d27053e096469092ed0c661c1c25985071a6615147b74045804e148444788011126230c44b88170b9a1c74138939b0a0e4bbc0388ed70fbe088c022804708f2107c0dc9154816f34c469a80271a72147c8f08d23060a34947ac82ef04e21b4c69440999eb234a41ea8d3502524b84290888d112623c44478801013234e444b88170ffa12346988d35235633cc9e08d2b2a5602d600294af1a39026669886a30e2a47549d28e651a4634940038c25060a347204bc00f01c90236714877b1bc9021e01988ea80db1a24003405d9a2a1de4687404d9c021de46fd4003800e0d840068d6b00b6173c3bd82f1060a346c0268d4b053a358c001801d05560174214806d0016021c32c88ff085e20848eb40878c6210bc6ac4003801a0bc41b08d6b009a358c02d83051a9617a411f80071a360a740028bcb0ef6173c9708d55010e0f541f58f6f20321b140e887110e12081c7ca888d112e18bc1ae81831d52208c43182ab00ba095c7a7800280bb001c006805b03960aac17883051a36352c026805c810f402c6aa405d80ba358a026cf5900990176271806d0d763552028d24d11d6014429a86b080a34d4c807805d27f615a4028405da84615a4225805d095e021c08d85bb218d021e7d8803f08be447202ec5350aaa023c02e88eb02be136c028c051089501762aa88eb00ba37c400685550a36023c3b784d9056e126c01780071df6311407d8339011a4b8404b8d2880bb15543cf92050fd60e7c8c784a3094200349008eff05ee026400383390a361dbc1f18087005e003400383e3201e017469a8f41245a33cc2718d1c813335841778dcf1d863d0491688eb1c42343c6c285db1be1025e0438d550b82366a043c3ed0ace3532035c0871a9901460078515005e1a54028808f0d62508c231842100d61434007802f24ba54540c0881080d715a47d8877726a654142f7850b0fca0f1c10b4051801e004423884fd000e003424887df00a214f42b585530b16236c7918517001e4e2c05b814916b6281405092b680a3003c006800708e2143434a84d90892118c210846100a2497402d84ad0b390146007869508421364008849109fa1434006925d042e016c2ce85652af60f1c22a92e6805f181c817802f058601446b5900f0112001c970800d00ba0eb403582ef1aaa33e498e8d1b00f300d46a6406ba72201aa039c29b0ab501ae6808d511b8634946cb8501171d01767ec82ef1aaa346c1f68d4c80a300bc2ec8ff71d86005c02882bd0696003c99683a50c4d0146006804d05e23b0c14a8ff7002e005401783050212550413a829f1bae35e41ea8ed5111a225c3fe805100ba01ac87892df0c56376c0398d571f9e113421894ee80e717642fb881d255501ae00686c702121dc43ba823f05e25504693902f1a0630ec2e78ec3052a181c32389d1109217b43e584a480a3003c0068ed5112223ec44988f1111a3aa43fe902f05e2340c61d85cf01ae16a42d685b10c5e18b436587070fb2187c03c82d90bee0bdc6ab8f771f9e3b1c86686e90765013600681090b9e3b0c14a8ff70046004c01783052a820b0c8178d5519f2346c6a583e90092223444b889311221ff440b88f111f600d46a6829f1aa63b8c1da877b0b6218c40358d591a36181c00680ed01ce532435e8d570d963f3c3ec86b6806b0fa444888fb112e208c4468eb90b9e32fc5bd923523864884075913e805f40bc303800d00b60adc2ce87bd25a20f542e98ec302124b84408829507d2223444b88911d72208c47d802f19f2353c6a685b304861a9465f8b7b246a470c910891113a203ac2ea402f85d233fc617855b1b2900367ac8df7009a38a42e68035005e35ac02d8de9060a362c00680331e82278468a400d800e38a46b38df70b9a34e414e81c510120034039402f800e0264161805106c23d646fb804d1c5217346b3900f1b5218cc6fb802f1a724fac04b807f1ede49544048753038e32d47478f68813301446d482411eb237dc0268e290b9a359c0178dbf000e18cc04c8295006634e404b807f1ede495416588090fa61a0c06781c7092902660288da91ace001c3198f591bee013471485cd005e3d4c69c93eb012e01fc7b7833910121dbc0da83a6812f37dc1f68d3880a3359c0448dbf05c201446ea4089853e0b42028c0351eb237dc0268e290b9a4ff468a805113c2362a028d3fd1a2a0a7c01a8f591bee013471485cd1ace3d4c1a68287060a09141238d390616416c15a80150b720c248a2917306ce025c76b40359eb237dc0268e290b9a359c0178005006a016c6df900f05c2042c69c80071baa0fa44468eb901123454028829f21f60914123834d05660ad400a85b906160c248a2917306ce01cc04bc05b1ace06d40e383c90f2655ea028c0071a720fa444683d527d636a42088b7a806b01340028e291eb237dc1828d6b1baa403c1388d39000e34541f48035272a223402882a91d724c8a026c6071eb237dc6378d670bb240bc68a804d1d8634e414a800707d2156c44b8da9106a208c14f849f1bd10226182939527fa0aa46118da9010f48546ca40839b0629746c5403380660a9401d856900f746a43cf4061801e)) (q (ReplayFast.packedGroup 6 0x359c0db806e821b0a540328c9102b5035e98e8089000e0c6406b8d63037204cc0a78d6700df159403740d786322fd498e80891a9e041c02482952362352c7da82f902c6035c9c1857b0c4a0afc2fa834f051e0d9c2cc810c82c733e4a64814682b70074003829519f23ccc68890cb0112053c68a8cff0e2e0b8c0374001829e0004799808902b500067ac8b3d029e001c1e7810702c60fa444b88351932000479380891b750006094827117a65104006800082c734d45e98d3882b72ce467f414f9eb2041c6f994151bee022438b8f6b1b61041e28b804880df173c024806f12262254041c3e907d600a4679406f8b9e46bc3668db50ef212a46dc4049852a3b0c14a81bd003a06fc475800700920bdc0ab8f0921fa14d4122824717fe3d8c00a80a9029e0a74037830506164d842be83a906be494422984da80df06fc0038295037a012487e8535048e02a40a7829d0666001404194f1149d012614a90fd052a0d34002801d11d6001c0de80fb117a4b840419537031a0fac44b881700de01240cb8d7881070014003829511d600740de81c3010602249f58f2702b63cca041d2e101f600140039361038a041c6c580832afa1b4a083c3eb111e20049e4864d02c646440838d14838b33fc8c88d74838750546fb8d051be6355404491e11b6106fe00e818b052a432c981874515e2001c0288148837b34c400382950292023c0ea805103730a5487e41ad803a33ca0cbc007053a27dc71b8d38831b33cc14e8d0282c7359c67c8d6302b635520a7c2951e823b0c0224149822e19340084137a01e057c36d411d8a3205641648550822f00e45b08057166e045c08e81b1161e0c6c579411d80ae2cdc08b8b6706522bca08bc01100ae2cdc0a493cf110e20a408b803916c208c4502821f029e2d4c09b8b0f0a2a51cc08e847d00ca1a145a4414f994e019417f413780ae2cdc01c8b61046228140a48011029e1a340c69472822f004402b8b370fc200e45b08231140a256c0a4895906324f3c4418871026e2d9c0b1800b032e045c3078b0f0dd62bcc95a82c708fa2d24328945f233a012c04e8640832f058c0058057166e0524008831900722d84936818d88fa2d220b1c03907962d8209bc039283a2d8208bc011066630fc5b3405780723f345b04041a03e00fa01cc0570a2e007401c8b0f008204dc0b181e900ae2bcc29e8583140a513c9f9811716a5058e020853d00ae160ca148f5b0316513c01f842120da14ec25d9222826f010429e858303be513c7ac844b023302c42244117829e015c0a4801106320cd459b8f0b0d1a220c5a4887120b24484591404180ae0524008847900820c6419a959880830524113801108f24e5c46f8e9f11b63c8c02b87df2852062c5028129039e2a2c020848121f22c8c1b0936e80832a2c00887df029211e4113858312b6256459b904306c253ac0ca8293157500e602b85830292004423c815706663f240c48a05022e2d6c09b8b3702c6080400e818b1eb200e402092b52085010629e804129da02c621080608073015c7e4811902522cdc502811716b64de411d80110fbe052423c809b0072093429e92b5227a02c476890e71575058e1998157003a063209bc33314d5015e0088149044e2d9c0d6819709fa303c0b18ecf181a126c5ad8117140a04fc5ff818906c6019402b80d100fa40340e68cb9026e2d220d6cb67161e06b418f8af2835b2c3c5b38149002211e41138a510c1e217415c8abb09fa303c0ac81ad00ca3ea48069149169106b60ac814900222ffc502811716b6453440d87c107e6214489189311691065e0a4801108f22d9c1138197187e0ae20cbcb6714a20cac5794117802205242a081171de20e0457941178292004423c87df27e2236443a81b50b06256c4ac8a8b014e2aec01f867d01c2407c83f82751646434483b40a788f21f7c9f888df120e3a7c46c88751e5223940cb8541044e198c062811705623d3c0f188ad215a469493480470bd2172405341378ad63f1a082c0331ea5025e3078cea8013021c008800700761684019802d0016548415d82090d1237cc2e89441001233c47bd8e28805b002c0038097005a3d646f9402d800e002c2e881ad037206f46888915111a04147a98137005a061a0dec00b000e1a240c341b9852a00cc0d78186826f344469a81371b0d06be00385d100161a2415d8d350c220c4c5d041ad800e002c00280231e86223444b810500221a2415d802d052a00cc3e58d34805b0c140058e87000e1a2429a834d21fa082417b82cf1c51008e011802d005209140198cf2831308ac09f818881bf28ac06f846d135106ae51f89b106d628b2007c00f0479069600781d680eb003c03a4011801e00420d0c00f03e5067e00781e0832b003c0ec4187801e29320c2c00f150d06060078b3282ff003c0de410d801e04320b8c00f032905ae007818682cb003c0c2412d801e067a092c00f0249048600781808237003c1444113801e1052088c00f07cd0426007853881eb003c11940f1801e05c2076c00f2a3103ae007867681d3003c16b40e5801e543206fc00f02d503660078b3a81af003c95740cd801e0852065c00f13b9030e0078ac28177003c55440b9801e2af205bc00f154902d60078b7c8133003c5624063822a018a038c01d008b34d46798045016a205c44b8c471eb2) (ReplayFast.packedGroup 6 0x108491e849b0afe03dc1a94025803e142457885690ede006400d8ae315da004402f844d004a018404d84471532103c4159198804b031c3ef863b04aa1c741f0401f80222bb400d8ae3003e006400d802515c6032c0088aed004e2a7c05e90c528d20d8454d853f19b1009e01280cb004e0d848624027818a0044331801b15c62bb4113805f20a61fe479587730c0e093c04040258032006c5718aed044e00443ef805f138a277c3b9936b279e53ac012877f0a7a2bec8d29057121622ac013401b81964d5c02b8aed044e00443ef805f0002001c325806f0cc601ec00d8545195a012449988ad11b242b47948875127a24ec7a789250bd2066200dc01100de198c57687df00be26a400d8861121624940b0868e80f7449c065406f80322a6200dc05f15da238465689d28033032c00c801b224e01bc576854513a501be00d80cb00de0e6402b406f8196006c02a8275224e42c4576805f26ae546a013c40f0842028200fd0450071006e0088ae300322bb400d801f208a150401c850915d5007e065804b0032007c9718019019602f4571801b0022017c01393cf0166221a029c0bd027608ac09f8e2d1e0e0afc7ac90ff1f52115a013c53d02cd007e4e981a72192032a00dc01b01962bb4113801915c6004457880270ede14f43ef805f0002007c1b0839306a6414c27e84ff10fe221443a8907145a183ca2d867505ba1b8c32e86c10b9e19647d888ff11fa225446988f107ca1b4498a86a100de014c437805905b63d6471c405395da2bc427f80530a822be2037c51b0e42152c2cb8ada803f2bb4113801915c60044578801b004e14f406587df00be1e7c86d86c10cea26a42a08a3118061c8400f8a2f06a5009e1ce80ca8037006c00c80cb017a51a4972401b95e20044571801915da089c3ef805f0036183ca618675121a1de408b401b95da037c51b4019819600445768f4711ca2224037807b15c633649e783610032530c86294e08033032c576801100f62b8c66c83611e8e2394444802700de4f3c18c80d70df2006c57189e70a2e006203dc027046a0cc48b79153046a055c1988211003a4d92037c02715da00447a388e51112032c019806f27ba2b8c66c93cf06c20354a61947d003e2fcc100801d26ca3d6c0a084c100f501be065802715da00447a388e511120c649e78ae321620e6402a8f4d0506080c9a985c50c3217fa013c0cb004e01bc56a9357004e2bb40088f4711ca22240378ad5011e27340658ae319b241541b080d7159101be57680111e8e009c0088a2711ca222446f890711b22314065805f15da01bc578902727ae2b3c57191492916449c2078421139a4184568406f81960044576806f010e2732037ce2f224e01bc564402795da004402f810715c63364454831906460d8457880d50196037401385170c6d041e065810726ae2bb40088f4711be241c02f8a37021a042c57b410d8022032c8588ae115da3d1c46c88c50ae6103c839842115f9041e065912721622bb40088f4711b2231446f8107139e04344ea8573081e108483989d8821b26a4483805f0215041e06590b115da00447a388df120e236446282a900be03f4514810715b2042e8139436820f15cc207842120c22b7207ecf4711b6240c79188d910ea089c3ef91bf28363f0443c8cb5013e042c7aa8c2281d715a424684d480970e744e94025a72e236479488e10cc6409493887df126622b48568f4f124a009442d833f0682083c025870f065e21cc6634087a08a021a056c0670159035e13f805481a71bac192860f250d032e0008a6481672bb43ef822711c24b941fe40a181fa032c81e89d48123198c2c8943304de2492043c71b15c501de24d8091041614da037d45915c5017e1e580ea80ab00cc153404b8cc603141d8825f05f50126331854524d100ee0028dd11aee0d5c692402d879230541d14027a9d643e402f4009801601b46f94001852a14d40dc801d052a23ac14a80011ea60122000c007052a3b0c0008d630292023c09b81070242346a000c29500123b0c0168471000e0f3c00080271bee00347f485170a1a14540fa4027852a0024761802d08e2001c0008149004e3b5444687fd011e004427e82950a2e143428a805115e22ba401f8aed02fa1c9c2268227052e029491c81fc804f001c0a482951d8637cc28b805101c9002699e80011b863e946ea8d51000e00fc90a81491b5a32ac286925d0d610006000900f004e00740008007052a00ec0698009029210fc93c879e8077000401d82951e69009e000803b052a3cd400080070532007401d8295004e012c67e40278002001c14c803b052a009c6d2804b8d5a023c0a440278002001c14c8087003a09c4004843f004e057c36d8d9b00aa368a013c31904ed0006003800100de009c06b804b1a4e0c6414a8149011e4e64059404b800e012400e818d021a13f418c829d1bca17247ac9537295a00440a490871af21a24047939901424e3412d8076804f001c000813300de009c025829d0359012e013801d1a05009e024800700960434013815b1bca17247c98717029e37a20adc027021a012c0248007053a27dc2e48f93260e053ea2084c32a6d04ce6a9829d1a350436032953f01a5035e695829d1bb10006000806f852a3b0a000c01d00de06e4000406f800e4c74044810d01ae17642ef85dd1aaa))) (q (q (ReplayFast.packedGroup 6 0x440078131009a01749df8039138d0176007805d144501360078a23009a01761938018809b003c098847908da160c01f93bf115214f42a08abb156614242108ab920ca4b72024cdcd004e354201ecf59005d00866a880211b9e34946cb81a3190e1c02018c59d0019009e0bd8515098a168400e80310982009c01f8049281e113401e8707055a045c263800700ba01349b882711d7500f601f84c10b421314225844908c605a4058813f084a05d408a81b3032200c400380110d0e11c427e8129098e00f4a9c8108807b00048c9879b07160d84a278a851f7a2702018c17902f6009c6e88031098a37cc2d08471000e17440418893112223c447d84c1004e388462f8001095e131c70a8e29126a1a8c65194770c5e18b42e140278982131400e8113006200f42d08515007e009c2248463084a05d40314053855e040a027c001046254e409294cd150a00e600884fd001e08a42c1804f0072043c0b6808f022e04fc1158e2f21fe053402981468073013c27e8583001e1f8c1148001027e08ac132815901560c640a2838d078a0e74443803911c2460423880cd017a15ac22584470802108c32b404f801e1f8c23c8061009e0c649e788a9110e21fc29e882910ea04fc11582650a66019460f83010e6e164404d81ef196e0d8404780390a7e2acc58d8b410ea6450a027c4fd009e003a030c4fd08f2003c0278319115214f416280d100fa0c6409f800f00ca246460f809b28d20bf40e0404fa852018437d853d009e0d8466c4061a852062482e81551971014e8cf80188093009c225400f80ce2cbc03d809d00d2006436b86df12961b04037800f00ce02040a5822700c2036402484fd148200049738a77007200441fe912d215a27bc556856b00a501a6037800f00ce018404080771eb201a203bc0d9025204fc00c8b2f00721c4c4f7406980de003c03380810296089c03080d9009213f426d84d70a7a15ac24683fd11b2231401c8b2f25f627ba033c06100f6019ca33949b03e1019e4f7814b00c202040378a41007e445c0078039195a151411380d900222c5c856940501f9018603d806100f6023c024808100de00040078a7701aa13f41c9801101aa0d8436e87df13de2c5c2748759025203ac2934049809201ec047808100ce27bc2a085690a2e3862033c07b009201862848b2e8093019c597801100f6145c04a806f00921134030800a8093012404f808101b201bc034824900ce27c42c788df1d3e290404a814b015a028444d87fd113e22340058a41012a020406c806f00d2092403389f10b1e237c48380771c3210ec21f843107ca399c73492371d9a3502050c3fb11c617ac1694049813e01bc03482490102036404a806713e2163c0a588d9114e1fdc05080a71cee39e4739843b087e191c2188e631a8639c40248ecc814f145c03d40a19482020403780690492052c06c806713e2163c46c88a70fee0254856807b01423b64595914915590286520808100de01a4124814b01b2019c4f8858f11b2229c3fb809f012a42b44628b2b13de2ab497d848d2a56452204fc0390101027604e806f00c10276005809580de003a034c06f001e06d4033808101b201ec5208001029600444a38949024e29dc01c92e7165e487c3a888d911be42b443a8e9f155a02b400580610cfa038404a8069008241fc13a8b1723420d1204ac14b0022104c593406983f606740cd825100d2499203bc60d0c961a2a033c08100de29040008077029629dca4d822701b2003c0088593215a2ab446d8f2311b221d401c8949128e019c03489ef012a065458b40958a8a440c7e08879196a167c18e407780ee27bc037800f012a020406c82270b26237c74f83d301dd025603b800102a2526c07c4077829601bc007811700de057403d808101b2164c46f8e9f01e6031400580b100c203640ae859311b221d40da8aad0cfa05c42a9911700ee2c5ca7591110ea60b02043d4ed0aa60462040c06f166101ee0378b31029601ec23c818080f72cd40a582270032290419580f1014a016403d8011165a021c15c8e4909fa0cdc8898080810f03c40a58019166a01ec29e822714820cac052806f165a02040588721093618a2040c00114ee01bc59792e70a8200cca3e89ee80f7089c520832b00de156400083fd11ba237c48d8907000e00444a3894924d208343d5865d0cbe299c0b7406f846200449268a4100de14f409e901d271e03c43e784710296045c4f78b350a862cbc23e809516562cb433086d5204e1ba4207890520ae120c58b406fa83a0164078855f1c41017e02c8d1080af0164002404b8abe143a024c89d23f9009e3008060804b030c04c80bb03f202da00fc83b0031006e19493be8033006400d8fcd15c5006e393801100be006c11283bb0032493400f802512862b9c33080c70462274c95a8cb120724c140b28887013e0274414887d11561a14831845d1dea203c44c83d70a8608e2012c019249a045a00fca110031006e00d94c3064200640d88acc8037006c00f80250022068439380190fc24f3c4418ae710e2517c032826f023a06c4574917d1599009600c884f0035007e00c801b109e0eec0b5401b8776039400c8a1102d50066393801b003e0064065801100022bb454c894512862bac053804a8037007c2b4801b15c60044576850915e20094573909d20b2) (ReplayFast.packedGroup 6 0xac00580110012016400f80050c1e0c1401a80211bae0b9c6d840218022007c307803500320084015800900b2255c4aa860b02ee001c1e78295004600ba01ac0210032002c0048de9027e54ec859848e803f002400c800700221a0c010800b149e04fc07a801f0d9200b69a98116803f04bc10f8021004e00cc0048059149e147c09f8f59005605dc005805504ea001c1e78df71bd23454a2081ab0376039c02383ff003d00ae01080270032002c004805900864c0c00e8be7149e4d4c14584bd0e5e08ba010c0190016002402c8d6b00b600740198f59060a000c35f802b2599002e008800900b20a5400e8033053e001c1e7800b025200647ac80211be638a469a8d111b4a0f540118083006a09043198cbf111a1a948bd8e2113a21b2401b40218042002c00c8141000e0044004805900da1a0c09f8039000a183c675802d07320e2c7e6867a805b0c141278319053e0d840048337001e2e9c0208069249a00b43d7901a8073004400386870d06008418c800b00323d640138129001201641e7829f006600741b08295149e24fc304851f007236a46fb8c6f05ea345470f863310da1c348bd80cf0e9a105a01cc7150d8a37bc0308da08043002c0c785b7004e0a7c00e83610022002402c83af2606093c67590051eb64fb410e8237046a0104007953928e9002e0038033003a0d84008800900b200647ac800d00e601b4005820501ea4feca7e84d7010e045c088848d02361dc4293400b8022002402c8361000e002c7ac807300da0064006831909fa00843078515009604441cc839707165352010c4fd0012293c36481170a2a4d5c025400b800e0a7c019801d06c2004400480591eb24b84039806d00160064006818b00f213f461a80211aa234947ec8d971b8601342ca8339015e0e647be867a805f3b3404b802f111900de0048ceb002214f4934855f16bd00ae0d2801d000635e47ac80031aa600ac0038d03079e375c0318914801300247f98009006e021422840378022002436e81170fa61b0400e80330bba145c38d8019031641c400780071eb2092c18c833307560de43258647002601cc9308683110621fc43682f505e60114121803700720984305829f019e375a01cc3330e36002436e8707128201f442580390bc2179c2f4811d04ce102c6be40378e9a0302004c037004e00647fc8745031e16ec1998e8d027e05cc19a944d1eb205040088139007600f40048db102fe1d54173884f1bae00e414f800500ee01ea01ec03d007600dc01380191ff21d1419a800f027e0c647ac80fb003a04a400880070e0e0a5401183e5286a025c44b82291e160de43bc8823110e22a441f807503260aea01ec03b006e009c00c8ff90e8a063c2dd83331d1a0cd47ac80fb020a007400880070e0e0a546f78d3126ee008c14f80970eaa3684323807e807700dc0138ff90e8a0cd4007813f06323d64082801d00221c1c7148df71c3e01b401194350b0622a43aa8087289d00de00c8011000e00ec00e8105004a3d64001807300da145c01e83351a7a1d54a7e8036807b00647ac800700760094082800300e64b8400680110e0e0a54002860b060a0adc408805b07aa0fa404b829f111a1b1c507806a807700640038707052a00f46b58f590e8a0074082829f09fa01e49708b810092370c01d804d00ba020204bcf6f0b62457a04ac5f30079022e14a81af001101fe03f83e9101222340da8eb901160e8a047c0071b8635dc2e889e081032e3c0408431190d02060038dc31b2e0cec6e3407980660c6414a8f59001a35ac97082ef05c60a7c67c8d1b00f23552026cdc31aa2001c14a8dd51ad60a7c0268d970ede06a2039c033003a317c6f2829f00e501360198f591ad60a7c5c788671fb100a638a83b125360f9490e87710eea225c44885ad0bca178c2f48395104623ec32a8cfb1a3a217c014804c80e737cc69a8d631a2201cc6d2405d8552017200fc0d7003d0106020801e80f7557400f407785523f6a037c2bf003d01a612e801e80cf02fc00740618c66033a025c04b0022018408440658022003c95a81171bca044407a812d208a025a031cde50256340a030c60f033d017e26b80e3023e3cc2026c04d056101763f88290809b031406480a2809703a4a10403981d200da017c6472a6100960428f591ff200bc00c401f8072288c00f8065004a00147ed8f09004e4fa2012c0390e36016200fc04d0072017400c839707160e640258a230e36007400f832b1a020cc4012860f00bd007e061810113962aac5638479003d017601c800714461c6c8c990b30662006402e801d1a063454155877b158e02643078ff91a2101760428fe504c5012e02e803907320e2c0258fcd0071012e00c8039144602e40258abf153a183c195833100b2374202ec0390e3600e47a880b914462afc3078f51224e464c85989c9158200641c286c91bca02146f4404d8002297a025c71b007304c40088039001e288c55a924d157601340328231138e32c41bf888310e2012c09a884f023a06c4238937315622a8481c86f10501012e0078039156a493455d8a230462271c6588889044a00443f083ab00b22ae4002860f065a47dc936804b155e2ac423e80070dd2002c0a18102809b00e455a924d1576003c1128011009a271c658888710521a145088aae809b00e41188ab48073)) (q (ReplayFast.packedGroup 5 0x4c00140098006000438d80190042002c019803f0011002e0088003000200b438d80210c1e001c198802b003216f4859802306c2002c43540098d9201040064007800a007402140058022000400180070e36006427e8027001e060c1988015243e2374012891b002e00248598f590082012429183cf000a014c15b89e12af9005e0018019004e004e38d876f0082004a007c0030002009c38d82d5001e4fa40238d011eb20124002808e802b000400d400b8d820142004c04d005e00dc0698030800700747ac8039008200fc2dd8003001600242a390710aa2017c09a40098a2a000e00c8007008200fc0828003007200f47ac801d001600540548071002e013c02884db0012375c6f080ff0d7d005e00e8019007e00548388041001a00e401e80a905d23d6400585bb0b8e001c01d8017020a0004199944d00920b6403780051b6e36ec01482b680170064020803f020a00040228d51001635ac0da8c870ad2002200ac5170029002600483a8809f0024027405180120142029c0090aad0136004818480970024076404980120d32023c009143d0116004809280870024aa14041801243f201fc0090a6900f60048ec28077002412240398012091a01bc009144100d60048a8c806700245494031801229c2017c009152900b60048a1c805700245364023801229d2010c0091521007e004838c8037002454240158012000409284fd29a65332009c009000231e4006400f804e0252005c00911d635ac0188089201e2e3a004c00b0012016400e8ff32352004c00d80050042002402c801b000a093c0058ff3002a358c00c800f00ce3744139801f060a21546dd888505ca412c1df92610169006e00480591eb200546f9801d1a22002c8d480131fe6006c9ab93e91fca099c35a401b8012016400e80191eb200cc0c3808b08e2293c00a800b0d82003c03380531ba20884112807d02a5005600591a900263fcc00e800900b20054002801b00434d5c9f48fe504cd006e00d8319002a002c7f9801d00120164007801100da183c67593cf110e21fc44288291e52241c048801f007e012c5af804109fa22a414f8f6303d646146558064803f00240058ff3003a14542a3401b8012016400a8005001646a4009801b27ba036c7ab401b8032002c8d4800900ce048c27e851500950056004801b002a4d5c7a8812c8037006c0048019003e005600d83190012061c036800b235200540098f590066007402c833700fa055c84d80872a9d006e004812f030e293c00c800b2352048c27e8515025a04449ee801b001d007e1c5935706625042005c00900b2002c003801f011a00b200fc0191eb2) (q (ReplayFast.packedGroup 1 0x40048479044e001c1988319000a1c6c00c800b001a42cc01280410a46012ca8a400d8022000400182350e3600bc01b860f014a00d47f180568017) (ReplayFast.packedGroup 0 0x23f3400140018002007c01f80110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29195 : (runProg 6 (evenMask 217) (s29195,get4 s29195 0) p29195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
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
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h84 h88 h90 h100 h102 h106 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z742 79),(R (R Z5154 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z6256,Z1808,Z1808⟩,⟨(R u113 Z2635 113),(R (R Z7538 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3615,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1052,(R (R Z5376 u36 36) u100 100),Z1052,Z1052⟩,⟨(R u102 Z2060 102),Z6434,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z2859⟩,⟨⟨(R Z403 u88 88),Z3817,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1364,Z5596,Z1364,Z1364⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6794 u24 24) u88 88),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u76 Z610 76),Z4811,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1517,Z5872,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7314 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3199⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3378,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z761 15),(R Z5207 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1899 102),Z6319,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2695 u84 84),(R (R Z7561 u24 24) u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z261,Z3666,Z261,Z261⟩,⟨(R u82 Z1108 82),(R (R Z5433 u36 36) u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u106 Z2115 106),Z6555,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z2912⟩,⟨⟨(R u65 Z449 65),Z3864,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,(R (R Z5670 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2304,(R (R Z6932 u24 24) u88 88),Z2304,Z2304⟩,Z3094⟩,⟨⟨(R u79 Z645 79),(R (R Z4866 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1548 u90 90),Z6028,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2503,(R (R Z7406 u24 24) u88 88),Z2503,Z2503⟩,(R Z3229 u118 118)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3458,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1968 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2744 113),Z7640,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,⟨Z1181,Z5505,Z1181,Z1181⟩,⟨(R u106 Z2175 106),Z6615,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z2965⟩,⟨⟨(R u106 (R u76 Z500 76) 106),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1456,(R (R Z5763 u36 36) u100 100),Z1456,Z1456⟩,⟨Z2352,Z6996,Z2352,Z2352⟩,Z3119⟩,⟨⟨Z684,(R (R Z5078 u36 36) u100 100),Z684,Z684⟩,⟨Z1629,Z6091,Z1629,Z1629⟩,⟨(R u113 Z2531 113),(R (R Z7501 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5327 u90 90),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2006,(R (R Z6390 u24 24) u88 88),Z2006,Z2006⟩,⟨(R u63 Z2814 63),(R Z7732 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,(R Z5531 u90 90),Z1291,Z1291⟩,⟨Z2193,Z6676,Z2193,Z2193⟩,(R u106 Z3008 106)⟩,⟨⟨(R u79 Z556 79),(R Z4751 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R Z5785 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u106 Z2386 106),(R (R Z7091 u24 24) u88 88),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3154 127)⟩,⟨⟨Z713,Z5116,Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,(R (R Z7517 u24 24) u88 88),Z2594,Z2594⟩,(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),Z5168,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),Z6276,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2652,(R (R Z7546 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1063,(R (R Z5380 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u102 Z2072 102),Z6464,(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z2871⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R (R Z5613 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u106 Z2269 106),(R (R Z6799 u24 24) u88 88),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3073⟩,⟨⟨(R u76 Z614 76),(R Z4825 u90 90),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1525,Z5955,Z1525,Z1525⟩,⟨Z2467,(R (R (R Z7318 u24 24) u88 88) u118 118),Z2467,Z2467⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3397,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R (R Z5223 u84 84) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1906 102),Z6336,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z7565 u24 24) u88 88),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R Z273 u38 38),Z3684,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1129,Z5451,Z1129,Z1129⟩,⟨(R u106 Z2163 106),Z6568,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u49 Z2927 49)⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1407,Z5707,Z1407,Z1407⟩,⟨Z2319,(R (R Z6949 u24 24) u88 88),Z2319,Z2319⟩,Z3105⟩,⟨⟨(R u79 Z656 79),(R (R Z5059 u84 84) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1552 u90 90),(R (R Z6045 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2510 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3238 63)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R (R Z5272 u36 36) u84 84) u100 100),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z6370 u24 24) u88 88),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2762,Z7670,Z2762,Z2762⟩⟩,⟨⟨(R u15 Z314 15),Z3739,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1241,(R Z5509 u90 90),Z1241,Z1241⟩,⟨(R u106 Z2179 106),Z6631,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2978⟩,⟨⟨(R u15 Z525 15),(R (R Z4515 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1479,(R (R Z5767 u36 36) u100 100),Z1479,Z1479⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7036 u118 118),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3123⟩,⟨⟨Z690,Z5098,Z690,Z690⟩,⟨Z1645,Z6108,Z1645,Z1645⟩,⟨(R u49 Z2542 49),(R (R Z7505 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨Z153,Z3563,Z153,Z153⟩,⟨(R Z969 u81 81),(R Z5339 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2025,(R (R (R Z6394 u24 24) u88 88) u118 118),Z2025,Z2025⟩,⟨(R u63 Z2824 63),(R Z7761 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z357,Z3767,Z357,Z357⟩,⟨Z1298,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1298,Z1298⟩,⟨Z2204,(R Z6695 u118 118),Z2204,Z2204⟩,(R u63 Z3024 63)⟩,⟨⟨(R u76 Z595 76),Z4764,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1505,Z5823,Z1505,Z1505⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7096,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,(R u127 Z3165 127)⟩,⟨⟨Z719,(R (R Z5128 u36 36) u100 100),Z719,Z719⟩,⟨(R (R Z1735 u36 36) u38 38),Z6154,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R (R Z7521 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z5192,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R Z6287 u118 118),Z1885,Z1885⟩,⟨(R Z2668 u36 36),(R (R (R Z7550 u24 24) u88 88) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1074 u81 81),Z5413,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2099,Z6508,Z2099,Z2099⟩,(R Z2885 u24 24)⟩,⟨⟨(R u1 Z424 1),Z3847,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1389,Z5628,Z1389,Z1389⟩,⟨(R u76 Z2278 76),(R (R Z6803 u24 24) u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3082⟩,⟨⟨Z618,(R (R Z4849 u36 36) u100 100),Z618,Z618⟩,⟨Z1534,(R (R Z5974 u24 24) u88 88),Z1534,Z1534⟩,⟨Z2478,Z7361,Z2478,Z2478⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R (R Z5230 u84 84) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1952 102),(R (R Z6350 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u49 Z2706 49),Z7585,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3697,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1154 u24 24),(R (R Z5467 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2167 106),Z6588,(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u113 Z2943 113)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3881,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u76 Z1426 76),(R (R Z5713 u36 36) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2338,(R (R Z6954 u24 24) u88 88),Z2338,Z2338⟩,Z3111⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6052,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),(R (R Z7491 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3249 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z922,(R (R (R Z5276 u36 36) u84 84) u100 100),Z922,Z922⟩,⟨Z1983,(R (R Z6375 u24 24) u88 88),Z1983,Z1983⟩,⟨(R Z2774 u38 38),Z7694,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3746,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,(R Z5516 u90 90),Z1260,Z1260⟩,⟨(R u106 Z2183 106),(R Z6648 u118 118),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R Z2990 u42 42)⟩,⟨⟨(R Z536 u12 12),(R (R Z4577 u36 36) u100 100),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1483,(R (R Z5777 u36 36) u100 100),Z1483,Z1483⟩,⟨Z2377,(R (R Z7083 u24 24) u88 88),Z2377,Z2377⟩,(R u63 Z3127 63)⟩,⟨⟨Z694,(R Z5104 u90 90),Z694,Z694⟩,⟨(R Z1656 u88 88),(R (R Z6116 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2547 49),(R (R Z7509 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3575,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z990,Z5351,Z990,Z990⟩,⟨Z2030,(R (R Z6398 u24 24) u88 88),Z2030,Z2030⟩,⟨(R u127 Z2840 127),Z7771,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3791,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1307,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1307,Z1307⟩,⟨Z2217,(R Z6712 u118 118),Z2217,Z2217⟩,(R u63 Z3037 63)⟩,⟨⟨(R u76 Z602 76),(R Z4780 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1509,Z5833,Z1509,Z1509⟩,⟨Z2401,Z7127,Z2401,Z2401⟩,Z3182⟩,⟨⟨Z723,Z5143,Z723,Z723⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6163 u118 118),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2619,(R (R Z7527 u24 24) u88 88),Z2619,Z2619⟩,(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z754 79),(R Z5197 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),(R (R Z6296 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2673 u36 36),(R (R Z7557 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z244,Z3642,Z244,Z244⟩,⟨Z1085,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1085,Z1085⟩,⟨(R Z2108 u42 42),Z6544,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R (R Z2907 u88 88) u118 118)⟩,⟨⟨(R u65 Z440 65),Z3859,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5661,Z1394,Z1394⟩,⟨(R u76 Z2287 76),(R Z6846 u118 118),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3087⟩,⟨⟨(R u15 Z630 15),(R (R Z4862 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1541,Z6004,Z1541,Z1541⟩,⟨Z2497,(R (R Z7400 u24 24) u88 88),Z2497,Z2497⟩,(R Z3225 u118 118)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z792 79),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1959 102),(R (R Z6356 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2719 49),Z7594,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z290,Z3706,Z290,Z290⟩,⟨(R Z1176 u88 88),(R (R Z5471 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2171 106),Z6604,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3886,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1447,Z5746,Z1447,Z1447⟩,⟨Z2344,(R (R Z6958 u24 24) u88 88),Z2344,Z2344⟩,Z3115⟩,⟨⟨Z678,(R Z5071 u84 84),Z678,Z678⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6071,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,(R Z5308 u84 84),Z941,Z941⟩,⟨Z1999,(R (R Z6386 u24 24) u88 88),Z1999,Z1999⟩,⟨(R Z2778 u38 38),Z7726,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5524 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u106 Z2187 106),Z6660,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u106 Z2997 106)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4585 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1495,(R (R Z5781 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u102 Z2382 102),(R (R Z7087 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u63 Z3140 63)⟩,⟨⟨Z702,(R Z5110 u90 90),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6136,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7513 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3596,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1046,Z5369,Z1046,Z1046⟩,⟨Z2050,Z6408,Z2050,Z2050⟩,⟨(R u127 Z2849 127),(R Z7789 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z397,Z3810,Z397,Z397⟩,⟨Z1343,(R Z5572 u90 90),Z1343,Z1343⟩,⟨Z2240,(R (R Z6734 u24 24) u88 88),Z2240,Z2240⟩,(R u127 Z3051 127)⟩,⟨⟨(R u76 Z606 76),(R (R Z4789 u36 36) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1513,Z5865,Z1513,Z1513⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7309 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3194⟩,⟨⟨(R u15 Z731 15),(R (R Z5149 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),(R (R Z6238 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2624 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3321,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z743 79),(R (R Z5155 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,Z6264,Z1809,Z1809⟩,⟨(R u113 Z2636 113),(R (R Z7539 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3616,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1053,(R (R Z5377 u36 36) u100 100),Z1053,Z1053⟩,⟨Z2064,Z6448,Z2064,Z2064⟩,Z2860⟩,⟨⟨(R Z404 u88 88),Z3823,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1366,(R (R Z5598 u36 36) u100 100),Z1366,Z1366⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R Z6795 u24 24) u88 88),(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u76 Z611 76),(R Z4813 u90 90),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1518,Z5882,Z1518,Z1518⟩,⟨Z2454,(R (R Z7315 u24 24) u88 88),Z2454,Z2454⟩,Z3200⟩⟩,⟨⟨⟨Z35,Z3380,Z35,Z35⟩,⟨(R u15 Z762 15),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1900 102),Z6324,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R (R Z7562 u24 24) u88 88) u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3668,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1110,Z5439,Z1110,Z1110⟩,⟨(R u106 Z2116 106),Z6556,(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u49 Z2920 49)⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5671 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2313,(R (R Z6946 u24 24) u88 88),Z2313,Z2313⟩,Z3096⟩,⟨⟨(R u79 Z646 79),(R (R Z4867 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),Z6031,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2504,(R (R Z7407 u24 24) u88 88),Z2504,Z2504⟩,(R u63 Z3232 63)⟩⟩,⟨⟨⟨Z88,Z3460,Z88,Z88⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5266 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z6363 u24 24) u88 88),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2745 113),(R Z7641 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3729,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1235,Z5506,Z1235,Z1235⟩,⟨(R u106 Z2176 106),Z6619,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2966⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1470,(R (R Z5764 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2358,Z7004,Z2358,Z2358⟩,Z3120⟩,⟨⟨Z685,Z5087,Z685,Z685⟩,⟨(R Z1630 u24 24),(R Z6095 u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2534 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨Z139,Z3543,Z139,Z139⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5329 u90 90),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2007,(R (R Z6391 u24 24) u88 88),Z2007,Z2007⟩,⟨(R u63 Z2815 63),Z7736,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3763,Z349,Z349⟩,⟨Z1292,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1292,Z1292⟩,⟨Z2197,(R Z6683 u118 118),Z2197,Z2197⟩,(R Z3013 u90 90)⟩,⟨⟨(R u79 Z557 79),(R Z4754 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,(R (R Z5786 u36 36) u100 100),Z1501,Z1501⟩,⟨(R u102 Z2388 102),(R (R Z7092 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3162 127)⟩,⟨⟨Z714,(R (R Z5117 u36 36) u100 100),Z714,Z714⟩,⟨Z1712,Z6147,Z1712,Z1712⟩,⟨(R u49 Z2595 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3327,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u79 Z747 79),Z5184,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),Z6279,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2654,(R (R Z7547 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1070 u81 81),(R (R Z5381 u36 36) u100 100),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2081 u100 100),(R Z6487 u118 118),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2882 u24 24)⟩,⟨⟨(R u1 Z414 1),Z3831,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1376,(R (R Z5614 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u106 Z2271 106),(R (R Z6800 u24 24) u88 88),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3075⟩,⟨⟨(R u76 Z615 76),(R (R Z4828 u36 36) u100 100),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1528,Z5956,Z1528,Z1528⟩,⟨Z2475,(R (R Z7319 u24 24) u88 88),Z2475,Z2475⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R (R Z5224 u84 84) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1907 102),(R Z6343 u118 118),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2700,(R (R (R Z7566 u24 24) u88 88) u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u102 Z277 102),Z3686,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1142,Z5452,Z1142,Z1142⟩,⟨(R u106 Z2164 106),Z6576,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u49 Z2929 49)⟩,⟨⟨Z465,Z3875,Z465,Z465⟩,⟨Z1409,(R (R Z5709 u36 36) u100 100),Z1409,Z1409⟩,⟨Z2326,(R (R Z6950 u24 24) u88 88),Z2326,Z2326⟩,Z3106⟩,⟨⟨(R u79 Z657 79),(R Z5060 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6046 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2511 49),Z7423,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3241 63)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R Z5273 u36 36) u84 84) u100 100),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨(R (R u102 Z1976 102) u118 118),(R (R Z6371 u24 24) u88 88),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2764,Z7675,Z2764,Z2764⟩⟩,⟨⟨(R u15 Z315 15),Z3741,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1242,(R Z5510 u90 90),Z1242,Z1242⟩,⟨(R u106 Z2180 106),Z6632,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R Z2986 u42 42)⟩,⟨⟨(R u15 Z529 15),(R (R Z4565 u36 36) u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1480,(R (R Z5774 u36 36) u100 100),Z1480,Z1480⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z7054 u24 24) u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3124⟩,⟨⟨Z691,Z5100,Z691,Z691⟩,⟨(R Z1653 u88 88),(R (R Z6113 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2543 49),(R (R Z7506 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3262 127)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3564,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z978,Z5341,Z978,Z978⟩,⟨Z2027,(R (R (R Z6395 u24 24) u88 88) u118 118),Z2027,Z2027⟩,⟨(R u63 Z2826 63),(R Z7766 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z364,Z3769,Z364,Z364⟩,⟨Z1300,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1300,Z1300⟩,⟨Z2210,Z6698,Z2210,Z2210⟩,(R u63 Z3025 63)⟩,⟨⟨(R u76 Z599 76),Z4767,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1506,Z5824,Z1506,Z1506⟩,⟨(R u106 (R u102 Z2392 102) 106),Z7107,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,(R u127 Z3166 127)⟩,⟨⟨Z720,Z5136,Z720,Z720⟩,⟨(R (R Z1736 u36 36) u42 42),Z6155,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2606 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R (R Z5194 u84 84) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1886,(R Z6288 u118 118),Z1886,Z1886⟩,⟨(R Z2670 u36 36),(R (R Z7551 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1075 u81 81),Z5414,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2104 u42 42),Z6536,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z2891⟩,⟨⟨(R u1 Z426 1),Z3848,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z5648,Z1390,Z1390⟩,⟨(R u106 Z2280 106),(R (R (R Z6804 u24 24) u88 88) u118 118),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3084⟩,⟨⟨(R u15 Z620 15),Z4855,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1535,(R (R Z5976 u24 24) u88 88),Z1535,Z1535⟩,⟨Z2479,(R Z7368 u118 118),Z2479,Z2479⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3418,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 (R u76 Z789 76) 79),(R (R Z5231 u84 84) u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1954 102),(R (R Z6352 u24 24) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u49 Z2707 49),(R Z7586 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3701,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1167,(R (R Z5468 u36 36) u100 100),Z1167,Z1167⟩,⟨(R u106 Z2168 106),(R Z6595 u118 118),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u113 Z2946 113)⟩,⟨⟨(R Z484 u42 42),Z3883,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u76 Z1430 76),(R (R Z5714 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2339,(R (R Z6955 u24 24) u88 88),Z2339,Z2339⟩,Z3112⟩,⟨⟨Z669,(R Z5065 u84 84),Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6056,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2522 49),(R (R Z7494 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,(R Z5290 u84 84),Z924,Z924⟩,⟨Z1984,(R (R Z6376 u24 24) u88 88),Z1984,Z1984⟩,⟨Z2775,Z7702,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z331 79),Z3747,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,(R Z5518 u90 90),Z1273,Z1273⟩,⟨(R u106 Z2184 106),Z6652,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R Z2991 u42 42)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4579 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1490,(R (R Z5778 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7084 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u63 Z3128 63)⟩,⟨⟨Z695,(R (R (R Z5105 u36 36) u90 90) u100 100),Z695,Z695⟩,⟨(R Z1657 u88 88),Z6120,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2549 49),(R (R (R Z7510 u24 24) u88 88) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3581,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5353 u36 36) u100 100),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2038,(R (R Z6399 u24 24) u88 88),Z2038,Z2038⟩,⟨(R u127 Z2841 127),Z7777,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3793,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1310 u18 18),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2236,(R (R Z6717 u24 24) u88 88),Z2236,Z2236⟩,(R u127 Z3045 127)⟩,⟨⟨(R u76 Z603 76),(R Z4782 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1510,Z5834,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7293 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3185⟩,⟨⟨(R u15 Z726 15),Z5144,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z6164 u118 118),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R (R (R Z5198 u36 36) u84 84) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),Z6304,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2678,(R (R Z7558 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z247,Z3645,Z247,Z247⟩,⟨Z1086,(R Z5426 u90 90),Z1086,Z1086⟩,⟨(R u106 Z2110 106),Z6547,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R (R Z2908 u88 88) u118 118)⟩,⟨⟨(R u65 Z441 65),Z3860,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,(R (R Z5667 u36 36) u100 100),Z1395,Z1395⟩,⟨Z2295,(R (R Z6887 u24 24) u88 88),Z2295,Z2295⟩,Z3088⟩,⟨⟨(R u15 Z631 15),(R (R Z4863 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1542,Z6015,Z1542,Z1542⟩,⟨Z2498,(R (R Z7401 u24 24) u88 88),Z2498,Z2498⟩,Z3226⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3452,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z793 79),(R Z5245 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1961 102),(R (R Z6357 u24 24) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2738 113),(R Z7628 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3719,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1177 u88 88),(R (R Z5472 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2172 106),Z6607,(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u106 Z492 106),(R (R Z4197 u84 84) u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1452,Z5751,Z1452,Z1452⟩,⟨Z2345,(R Z6969 u118 118),Z2345,Z2345⟩,Z3116⟩,⟨⟨Z679,(R Z5072 u84 84),Z679,Z679⟩,⟨Z1606,Z6079,Z1606,Z1606⟩,⟨(R u113 Z2527 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z943,(R Z5309 u84 84),Z943,Z943⟩,⟨Z2001,(R (R Z6387 u24 24) u88 88),Z2001,Z2001⟩,⟨(R Z2779 u38 38),(R Z7728 u118 118),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5526 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u106 Z2188 106),(R Z6667 u118 118),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3002⟩,⟨⟨(R u79 Z550 79),(R (R Z4587 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5782 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u102 Z2383 102),(R (R Z7088 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3151 127)⟩,⟨⟨Z706,(R Z5111 u90 90),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6139,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z7514 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨Z194,Z3604,Z194,Z194⟩,⟨Z1048,Z5371,Z1048,Z1048⟩,⟨(R (R Z2053 u36 36) u38 38),Z6412,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),Z7819,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3813,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1349,(R Z5577 u90 90),Z1349,Z1349⟩,⟨Z2241,(R (R Z6765 u24 24) u88 88),Z2241,Z2241⟩,(R u127 Z3056 127)⟩,⟨⟨(R u76 Z607 76),Z4794,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1514,Z5867,Z1514,Z1514⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7310 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3195⟩,⟨⟨(R u15 Z732 15),(R (R Z5151 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),(R (R Z6240 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z744 79),(R (R Z5156 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),Z6268,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2645,(R (R (R Z7544 u24 24) u88 88) u118 118),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z213 1),Z3617,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1057,(R (R Z5378 u36 36) u100 100),Z1057,Z1057⟩,⟨(R u102 Z2070 102),Z6450,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z2862⟩,⟨⟨(R Z405 u88 88),Z3826,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1369,(R (R Z5611 u36 36) u100 100),Z1369,Z1369⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R Z6796 u24 24) u88 88),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,Z3068⟩,⟨⟨(R u76 Z612 76),(R Z4815 u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1519,Z5890,Z1519,Z1519⟩,⟨Z2465,(R (R Z7316 u24 24) u88 88),Z2465,Z2465⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3393,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R Z5220 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1901 102),Z6328,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z7563 u24 24) u88 88),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R Z271 u38 38),Z3670,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u82 Z1119 82),Z5440,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2121,(R Z6563 u118 118),Z2121,Z2121⟩,(R u49 Z2921 49)⟩,⟨⟨(R u65 Z452 65),Z3868,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z5683,Z1403,Z1403⟩,⟨Z2317,(R (R Z6947 u24 24) u88 88),Z2317,Z2317⟩,Z3099⟩,⟨⟨(R u79 Z647 79),Z4879,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1550,Z6039,Z1550,Z1550⟩,⟨Z2505,(R (R Z7408 u24 24) u88 88),Z2505,Z2505⟩,(R u63 Z3234 63)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R Z5269 u36 36) u84 84) u100 100),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z6364 u24 24) u88 88),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R Z2750 u118 118),Z7642,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1236,Z5507,Z1236,Z1236⟩,⟨(R u106 Z2177 106),(R Z6623 u118 118),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z2969⟩,⟨⟨Z512,(R (R (R Z4383 u36 36) u90 90) u100 100),Z512,Z512⟩,⟨Z1471,(R (R Z5765 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2364,Z7019,Z2364,Z2364⟩,Z3121⟩,⟨⟨Z688,(R Z5088 u90 90),Z688,Z688⟩,⟨(R Z1631 u24 24),Z6100,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7503 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨Z141,Z3553,Z141,Z141⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5330 u36 36) u90 90) u100 100),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2009,(R (R Z6392 u24 24) u88 88),Z2009,Z2009⟩,⟨(R u63 Z2820 63),Z7740,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨Z1294,(R Z5541 u90 90),Z1294,Z1294⟩,⟨Z2198,(R Z6684 u118 118),Z2198,Z2198⟩,Z3018⟩,⟨⟨(R u76 Z593 76),Z4757,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1503,(R (R Z5787 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u102 Z2389 102),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3163 127)⟩,⟨⟨Z715,Z5125,Z715,Z715⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6148,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2596 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z748 79),Z5187,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z6280,Z1817,Z1817⟩,⟨Z2660,(R (R Z7548 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1071 u81 81),Z5407,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2083,Z6492,Z2083,Z2083⟩,(R Z2883 u24 24)⟩,⟨⟨(R u1 Z415 1),Z3832,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z5615 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u106 (R u76 Z2272 76) 106),(R (R Z6801 u24 24) u88 88),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,Z3079⟩,⟨⟨(R u76 Z616 76),(R (R Z4839 u36 36) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1529,Z5959,Z1529,Z1529⟩,⟨Z2476,Z7332,Z2476,Z2476⟩,Z3213⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,Z6348,Z1923,Z1923⟩,⟨(R u49 Z2701 49),Z7567,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z281,Z3688,Z281,Z281⟩,⟨(R Z1150 u24 24),(R (R Z5454 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2165 106),Z6584,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u49 Z2932 49)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3879,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1412,(R (R Z5711 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2328,(R (R Z6952 u24 24) u88 88),Z2328,Z2328⟩,Z3108⟩,⟨⟨(R u79 Z658 79),(R Z5061 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6047 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3247 63)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3498,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R (R Z5274 u36 36) u84 84) u100 100),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1977,(R (R Z6372 u24 24) u88 88),Z1977,Z1977⟩,⟨Z2768,(R Z7685 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u15 Z318 15),Z3742,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1254,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1254,Z1254⟩,⟨(R u106 Z2181 106),Z6636,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R Z2988 u42 42)⟩,⟨⟨(R u15 Z530 15),(R (R Z4573 u36 36) u100 100),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1481,(R (R Z5775 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u106 Z2375 106),(R (R Z7068 u24 24) u88 88),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3125 63)⟩,⟨⟨Z692,(R Z5102 u90 90),Z692,Z692⟩,⟨(R Z1654 u88 88),(R (R Z6114 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2544 49),(R (R Z7507 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3566,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z979,Z5348,Z979,Z979⟩,⟨Z2028,(R (R (R Z6396 u24 24) u88 88) u118 118),Z2028,Z2028⟩,⟨(R u127 Z2834 127),Z7767,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z366,Z3771,Z366,Z366⟩,⟨Z1301,(R (R (R Z5547 u36 36) u90 90) u100 100),Z1301,Z1301⟩,⟨Z2212,Z6700,Z2212,Z2212⟩,(R u63 Z3031 63)⟩,⟨⟨(R u76 Z600 76),(R (R Z4770 u84 84) u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1507,Z5827,Z1507,Z1507⟩,⟨(R u106 Z2393 106),Z7115,(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3175⟩,⟨⟨Z721,Z5137,Z721,Z721⟩,⟨(R (R Z1737 u38 38) u42 42),Z6156,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2609 49),(R (R Z7524 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R Z5195 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1887,Z6292,Z1887,Z1887⟩,⟨(R Z2671 u36 36),(R (R Z7554 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3639,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1076,Z5417,Z1076,Z1076⟩,⟨(R Z2105 u42 42),Z6539,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z2902⟩,⟨⟨(R u65 Z434 65),Z3854,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5652,Z1392,Z1392⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6805 u24 24) u88 88),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3085⟩,⟨⟨(R u15 Z621 15),Z4858,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,Z5980,Z1536,Z1536⟩,⟨Z2491,(R (R Z7398 u24 24) u88 88),Z2491,Z2491⟩,Z3222⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3420,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 (R u76 Z790 76) 79),(R (R Z5232 u84 84) u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1955 102),(R (R Z6353 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2712 49),Z7587,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3703,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1168,(R (R Z5469 u36 36) u100 100),Z1168,Z1168⟩,⟨(R u106 Z2169 106),(R Z6596 u118 118),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u113 Z2947 113)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3884,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u76 Z1439 76),(R (R Z5715 u36 36) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2342,(R (R Z6956 u24 24) u88 88),Z2342,Z2342⟩,Z3113⟩,⟨⟨Z671,(R Z5068 u84 84),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6063,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R (R Z7495 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z935,(R Z5303 u84 84),Z935,Z935⟩,⟨Z1989,(R (R Z6378 u24 24) u88 88),Z1989,Z1989⟩,⟨(R Z2776 u38 38),Z7720,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3749,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5520 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u106 Z2185 106),Z6656,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z2992⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4581 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1491,(R (R Z5779 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u106 Z2380 106),(R (R Z7085 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3136 63)⟩,⟨⟨Z696,(R Z5107 u90 90),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6132,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z7511 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3589,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1023,Z5359,Z1023,Z1023⟩,⟨Z2039,(R (R Z6400 u24 24) u88 88),Z2039,Z2039⟩,⟨(R u127 Z2846 127),Z7778,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3794,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1314 u18 18),(R Z5562 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2237,Z6720,Z2237,Z2237⟩,(R u127 Z3049 127)⟩,⟨⟨(R u76 Z604 76),Z4787,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1511,Z5853,Z1511,Z1511⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7307 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3188⟩,⟨⟨(R u15 Z727 15),Z5146,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,Z6168,Z1783,Z1783⟩,⟨(R u113 Z2622 113),(R (R (R Z7529 u24 24) u88 88) u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z5204 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z6311,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2684,(R (R (R Z7559 u24 24) u88 88) u118 118),Z2684,Z2684⟩⟩,⟨⟨Z249,Z3661,Z249,Z249⟩,⟨Z1096,(R Z5427 u90 90),Z1096,Z1096⟩,⟨(R u106 Z2112 106),Z6548,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R (R Z2909 u88 88) u118 118)⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,(R (R Z5668 u36 36) u100 100),Z1396,Z1396⟩,⟨Z2300,(R (R Z6918 u24 24) u88 88),Z2300,Z2300⟩,Z3091⟩,⟨⟨(R u15 Z633 15),(R (R Z4864 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1546,Z6016,Z1546,Z1546⟩,⟨Z2501,(R (R Z7403 u24 24) u88 88),Z2501,Z2501⟩,(R Z3227 u118 118)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3455,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u79 Z794 79),(R Z5247 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1963 102),(R (R Z6358 u24 24) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u113 Z2739 113),Z7633,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3722,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1179 u88 88),Z5503,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2173 106),Z6611,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u76 Z496 76),(R (R Z4199 u84 84) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1454,Z5752,Z1454,Z1454⟩,⟨Z2348,Z6971,Z2348,Z2348⟩,Z3117⟩,⟨⟨Z680,(R Z5074 u90 90),Z680,Z680⟩,⟨(R Z1627 u24 24),Z6083,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),(R (R (R Z7499 u24 24) u88 88) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R Z5310 u84 84),Z960,Z960⟩,⟨Z2002,(R (R Z6388 u24 24) u88 88),Z2002,Z2002⟩,⟨(R u63 Z2808 63),(R Z7730 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1287 u81 81),(R Z5527 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z6672,Z2189,Z2189⟩,(R u106 Z3003 106)⟩,⟨⟨(R u79 Z551 79),Z4637,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z5783 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2384,(R (R Z7089 u24 24) u88 88),Z2384,Z2384⟩,(R u127 Z3152 127)⟩,⟨⟨Z707,(R Z5112 u90 90),Z707,Z707⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6140,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7515 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3613,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1049,Z5372,Z1049,Z1049⟩,⟨(R u102 Z2058 102),Z6419,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2852 127),Z7827,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z401,Z3814,Z401,Z401⟩,⟨Z1350,(R Z5580 u90 90),Z1350,Z1350⟩,⟨Z2242,(R (R Z6779 u24 24) u88 88),Z2242,Z2242⟩,(R u127 Z3057 127)⟩,⟨⟨(R u76 Z608 76),Z4797,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1515,Z5869,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7311 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3196⟩,⟨⟨(R u15 Z735 15),(R (R Z5152 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),Z6244,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2633 113),(R (R Z7536 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z745 79),Z5166,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),Z6272,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2647,(R (R Z7545 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1058,(R (R Z5379 u36 36) u100 100),Z1058,Z1058⟩,⟨(R u102 Z2071 102),Z6452,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z2870⟩,⟨⟨Z406,Z3829,Z406,Z406⟩,⟨Z1371,(R (R Z5612 u36 36) u100 100),Z1371,Z1371⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R Z6798 u24 24) u88 88),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,Z3071⟩,⟨⟨(R u76 Z613 76),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1520,Z5934,Z1520,Z1520⟩,⟨Z2466,(R (R Z7317 u24 24) u88 88),Z2466,Z2466⟩,Z3203⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z5222 u84 84) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1905 102),Z6332,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R (R Z7564 u24 24) u88 88) u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3680,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5450,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2135,(R Z6564 u118 118),Z2135,Z2135⟩,(R u49 Z2926 49)⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨Z1405,Z5700,Z1405,Z1405⟩,⟨Z2318,(R (R Z6948 u24 24) u88 88),Z2318,Z2318⟩,Z3101⟩,⟨⟨(R u79 Z648 79),Z4895,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1551 u90 90),Z6040,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2509 49),(R (R (R Z7409 u24 24) u88 88) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R Z5271 u36 36) u84 84) u100 100),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z6368 u24 24) u88 88),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2755,Z7649,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1238,Z5508,Z1238,Z1238⟩,⟨(R u106 Z2178 106),Z6628,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2972⟩,⟨⟨(R u15 Z524 15),(R (R Z4513 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1478,(R (R Z5766 u36 36) u100 100),Z1478,Z1478⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z7032 u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3122⟩,⟨⟨Z689,(R (R Z5092 u36 36) u100 100),Z689,Z689⟩,⟨Z1644,Z6107,Z1644,Z1644⟩,⟨Z2541,(R (R Z7504 u24 24) u88 88),Z2541,Z2541⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨Z147,Z3560,Z147,Z147⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5336 u90 90),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2024,(R (R (R Z6393 u24 24) u88 88) u118 118),Z2024,Z2024⟩,⟨(R u63 Z2821 63),Z7743,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z354,Z3765,Z354,Z354⟩,⟨Z1295,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1295,Z1295⟩,⟨Z2203,Z6688,Z2203,Z2203⟩,(R u63 Z3019 63)⟩,⟨⟨(R u76 Z594 76),(R (R Z4758 u36 36) u100 100),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1504,(R (R Z5788 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2390,(R (R Z7094 u24 24) u88 88),Z2390,Z2390⟩,(R u127 Z3164 127)⟩,⟨⟨Z718,Z5127,Z718,Z718⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6152,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2597 49),(R (R (R Z7520 u24 24) u88 88) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z749 79),Z5191,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,Z6284,Z1871,Z1871⟩,⟨Z2665,(R (R Z7549 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1072 u81 81),Z5408,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2096,Z6503,Z2096,Z2096⟩,(R Z2884 u24 24)⟩,⟨⟨(R u1 Z421 1),Z3842,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1388,(R (R Z5616 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u76 Z2275 76),(R (R Z6802 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3080⟩,⟨⟨(R u76 Z617 76),Z4846,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1530,Z5960,Z1530,Z1530⟩,⟨Z2477,Z7359,Z2477,Z2477⟩,Z3215⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3413,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z787 79),(R (R Z5229 u84 84) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1951 102),(R (R Z6349 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2705 49),Z7575,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3691,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1153 u24 24),(R (R Z5465 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2166 106),Z6587,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u113 Z2940 113)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3880,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1418 u12 12),(R (R Z5712 u36 36) u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2329,(R (R Z6953 u24 24) u88 88),Z2329,Z2329⟩,Z3110⟩,⟨⟨(R u79 Z659 79),(R Z5062 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6048 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z7490 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3248 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z917,(R (R (R Z5275 u36 36) u84 84) u100 100),Z917,Z917⟩,⟨Z1978,(R (R Z6373 u24 24) u88 88),Z1978,Z1978⟩,⟨Z2771,Z7686,Z2771,Z2771⟩⟩,⟨⟨(R u15 Z320 15),Z3745,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R Z5513 u90 90),Z1259,Z1259⟩,⟨(R u106 Z2182 106),Z6639,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z2989 u42 42)⟩,⟨⟨(R u15 Z531 15),(R (R Z4575 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1482,(R (R Z5776 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u102 Z2376 102),(R (R Z7082 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u63 Z3126 63)⟩,⟨⟨Z693,(R Z5103 u90 90),Z693,Z693⟩,⟨Z1655,(R (R Z6115 u24 24) u88 88),Z1655,Z1655⟩,⟨(R u49 Z2546 49),(R (R Z7508 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3264⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3572,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z980,Z5350,Z980,Z980⟩,⟨Z2029,(R (R Z6397 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u127 Z2837 127),(R Z7768 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z376 u24 24),Z3773,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1304,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1304,Z1304⟩,⟨Z2214,(R Z6703 u118 118),Z2214,Z2214⟩,(R u63 Z3036 63)⟩,⟨⟨(R u76 Z601 76),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1508,Z5828,Z1508,Z1508⟩,⟨(R u102 Z2394 102),Z7125,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3177⟩,⟨⟨Z722,(R (R Z5138 u36 36) u100 100),Z722,Z722⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6159,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2610 49),(R (R Z7526 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z753 79),(R Z5196 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),(R (R Z6294 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2672 u36 36),(R (R (R Z7555 u24 24) u88 88) u118 118),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1084,(R Z5418 u90 90),Z1084,Z1084⟩,⟨(R Z2107 u42 42),Z6540,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z2906 u118 118)⟩,⟨⟨(R u65 Z437 65),Z3858,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R (R Z5653 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6836,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3086⟩,⟨⟨(R u15 Z622 15),(R (R Z4860 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1540,Z5992,Z1540,Z1540⟩,⟨Z2495,(R (R Z7399 u24 24) u88 88),Z2495,Z2495⟩,(R Z3224 u118 118)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z5234 u84 84) u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1957 102),(R (R Z6354 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2718 49),Z7592,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3704,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1171,(R (R Z5470 u36 36) u100 100),Z1171,Z1171⟩,⟨(R u106 Z2170 106),Z6600,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u113 Z2952 113)⟩,⟨⟨(R u76 Z486 76),Z3885,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5716 u36 36) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2343,(R (R (R Z6957 u24 24) u88 88) u118 118),Z2343,Z2343⟩,Z3114⟩,⟨⟨Z676,(R Z5069 u84 84),Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6067,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z7496 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z940,(R Z5306 u84 84),Z940,Z940⟩,⟨Z1990,(R (R Z6380 u24 24) u88 88),Z1990,Z1990⟩,⟨(R Z2777 u38 38),Z7724,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5522 u36 36) u90 90) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u106 Z2186 106),Z6659,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u106 Z2994 106)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4583 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1494,(R (R Z5780 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u106 Z2381 106),(R (R Z7086 u24 24) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3137 63)⟩,⟨⟨Z697,(R Z5109 u90 90),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6135,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R (R Z7512 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3595,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1025,(R (R Z5363 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2040,Z6404,Z2040,Z2040⟩,⟨(R u127 Z2847 127),Z7787,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z386,Z3799,Z386,Z386⟩,⟨Z1341,(R Z5565 u90 90),Z1341,Z1341⟩,⟨Z2238,Z6721,Z2238,Z2238⟩,(R u127 Z3050 127)⟩,⟨⟨(R u76 Z605 76),Z4788,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1512,Z5863,Z1512,Z1512⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7308 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3191⟩,⟨⟨(R u15 Z728 15),Z5147,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1786 u36 36),Z6236,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2623 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3376,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z5206 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,Z6312,Z1897,Z1897⟩,⟨(R Z2694 u100 100),(R (R Z7560 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z258,Z3665,Z258,Z258⟩,⟨(R u82 Z1107 82),(R Z5430 u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u106 Z2113 106),Z6552,(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R (R Z2911 u88 88) u118 118)⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,(R (R Z5669 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2303,Z6923,Z2303,Z2303⟩,Z3093⟩,⟨⟨(R u15 Z634 15),(R (R Z4865 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1547 u90 90),(R Z6023 u118 118),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2502,(R (R Z7404 u24 24) u88 88),Z2502,Z2502⟩,(R Z3228 u118 118)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1965 102),(R (R Z6360 u24 24) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2743 113),Z7638,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z294,Z3725,Z294,Z294⟩,⟨(R Z1180 u88 88),Z5504,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2174 106),Z6612,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u113 Z2958 113)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R (R (R Z4213 u36 36) u84 84) u100 100),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1455,(R (R Z5762 u36 36) u100 100),Z1455,Z1455⟩,⟨Z2351,(R Z6990 u118 118),Z2351,Z2351⟩,Z3118⟩,⟨⟨Z682,Z5077,Z682,Z682⟩,⟨(R Z1628 u24 24),Z6087,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2530 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,(R (R Z5317 u36 36) u100 100),Z961,Z961⟩,⟨Z2004,(R (R Z6389 u24 24) u88 88),Z2004,Z2004⟩,⟨(R u63 Z2811 63),Z7731,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1289,(R Z5529 u90 90),Z1289,Z1289⟩,⟨Z2191,Z6675,Z2191,Z2191⟩,(R u106 Z3005 106)⟩,⟨⟨(R u79 Z555 79),Z4731,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5784 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z7090 u24 24) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,(R u127 Z3153 127)⟩,⟨⟨Z712,(R Z5114 u90 90),Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6143,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7516 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3614,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1051,(R (R Z5374 u36 36) u100 100),Z1051,Z1051⟩,⟨(R u102 Z2059 102),Z6428,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2855,(R Z7852 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R Z402 u88 88),Z3816,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1351,(R Z5585 u90 90),Z1351,Z1351⟩,⟨Z2248,(R (R Z6793 u24 24) u88 88),Z2248,Z2248⟩,(R u127 Z3061 127)⟩,⟨⟨(R u76 Z609 76),(R (R Z4803 u36 36) u100 100),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1516,Z5870,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7313 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3197⟩,⟨⟨(R u15 Z741 15),(R (R Z5153 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,Z6252,Z1791,Z1791⟩,⟨(R u113 Z2634 113),(R (R (R Z7537 u24 24) u88 88) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3319⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29195 ok29195)
