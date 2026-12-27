import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s37477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 828753594659684388) (lf 57349)) (node (lf 6509830161) (lf 107214598209590) (lf 6509830161) (lf 6509830161)) (node (lf 113812943986823) (lf 8265069182209072152622) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211047) (lf 14497079364) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885804043) (lf 3490127) (lf 1044926379994939430) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 109960827043856) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222141603906) (lf 9150593986731289870426) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549861) (lf 14495612936) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 3416479) (lf 846777892263657528) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 8043708241229526974488) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980386011) (lf 12818399244) (lf 16980386011) (lf 16980386011)) (node (lf 16846315707) (lf 108858899480584) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 1080971123422527516) (lf 118760544239686) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 138550679928886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 134148203995172) (lf 16443580645) (lf 16443580645)) (node (lf 17249018081) (lf 1044943972181000204) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597575) (lf 3162419) (lf 846777889042399268) (lf 1597575)) (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 1477237857281687560) (lf 8265105215404137693238) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040714415) (lf 122610043633734) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 3473755) (lf 9002812842170206535722) (lf 3154255887)) (node (lf 1974465) (lf 8265006115321614434320) (lf 1974465) (lf 1974465)) (node (lf 1531270608053633044) (lf 105014500835336) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781975) (lf 103358119837704) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910023) (lf 107214866432035) (lf 8560235107285029503032) (lf 1677910023)) (node (lf 1405158271937331224) (lf 109961632350236) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827031) (lf 81370236092436) (lf 1827031) (lf 1827031)) (node (lf 16980598973) (lf 81368424022028) (lf 16980598973) (lf 16980598973))) (node (node (lf 10478020867438799962124) (lf 13087801408) (lf 1098997070428012626) (lf 10478020867438799962124)) (node (lf 16980123837) (lf 123158187999296) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 122610043371558) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 81368424153108) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 108856349327396) (lf 4630683653)) (node (lf 12282355879) (lf 131954482479188) (lf 12282355879) (lf 12282355879)) (node (lf 12322920488879339945998) (lf 9150485886046581620800) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 134148203995210) (lf 7852679251) (lf 7852679251))) (node (node (lf 9346855575561) (lf 3178857) (lf 1044928579018244138) (lf 9346855575561)) (node (lf 12550824083) (lf 105563317338136) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 115461539381256) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 846774590507466760) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7896026202252887867526) (lf 1008913528579162128) (lf 8560181066288524214332) (lf 7896026202252887867526)) (node (lf 16711688377) (lf 8855301932278463594524) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 105013293449236) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 891803990382395404) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 14631329882) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 136353267253326) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835915977) (lf 891817741525762098) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522833) (lf 7305739396888977145876) (lf 3522833) (lf 3522833)))) (node (node (node (lf 891803995751956615) (lf 3342661) (lf 127557845188644) (lf 891803995751956615)) (node (lf 102816082649227) (lf 83572547584016) (lf 102816082649227) (lf 102816082649227)) (node (lf 1646737) (lf 9150512912042392404040) (lf 1646737) (lf 1646737)) (node (lf 2007157) (lf 127556167499880) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 3506545) (lf 8560181060790966075442) (lf 5570453523)) (node (lf 134152768077972) (lf 8855256894083166552088) (lf 134152768077972) (lf 134152768077972)) (node (lf 1008925627905540248) (lf 14965571596) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056315) (lf 891816085010481160) (lf 2056315) (lf 2056315))) (node (node (lf 119309428007061) (lf 1008913529116033048) (lf 7248363588) (lf 119309428007061)) (node (lf 94905178124558541550665754) (lf 11677630510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 12818399268) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 891813885987192844) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 878301994572759086) (lf 1826971) (lf 1826971)) (node (lf 46734143692805) (lf 138553498501216) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315742763) (lf 1098983324787834936) (lf 7315742763) (lf 7315742763)) (node (lf 3473693) (lf 81371108769812) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 90119) (lf 3162411) (lf 91266713174052) (lf 90119)) (node (lf 12953329821) (lf 1080971125167358006) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489772093634) (lf 837769591886659638) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960495) (lf 127550328922180) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476787339) (lf 3277139) (lf 891803992932794406) (lf 11476787339)) (node (lf 11745419407) (lf 119856431841296) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 14965792804) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147495) (lf 828743699054886920) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981044251920580612) (lf 3539325) (lf 945857082321043512) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 8855401009271242670104) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980336797) (lf 122609640030220) (lf 16980336797) (lf 16980336797)) (node (lf 2072701) (lf 118761349333000) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 11677491246) (lf 1098987168515063878) (lf 12550627467)) (node (lf 68723570860061) (lf 12482936890) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 1004400584578973734) (lf 7047274567) (lf 7047274567)) (node (lf 9482761497348356702400) (lf 118761349333004) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1335443) (lf 3326259) (lf 945857082320945188) (lf 1335443)) (node (lf 160535408844834) (lf 1008916280780783688) (lf 160535408844834) (lf 160535408844834)) (node (lf 15638143177) (lf 8043645209526441345082) (lf 15638143177) (lf 15638143177)) (node (lf 70926084186217) (lf 108858899685446) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301723143) (lf 3375457) (lf 8560118005998136262698) (lf 5301723143)) (node (lf 1466419) (lf 8265069165716397735952) (lf 1466419) (lf 1466419)) (node (lf 65426781003847) (lf 105015306240008) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 14495809544) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 878285499884830736) (lf 118759604715576) (lf 5838659603)) (node (lf 12953526455) (lf 119857237147676) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818464) (lf 860280997248581652) (lf 193520556818464) (lf 193520556818464)) (node (lf 16980549821) (lf 1098959680723648524) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537361557) (lf 13423370312) (lf 127557845221480) (lf 10537361557)) (node (lf 1564735) (lf 113263120072776) (lf 1564735) (lf 1564735)) (node (lf 1908841) (lf 1098983323579875366) (lf 1908841) (lf 1908841)) (node (lf 3326217) (lf 118757188206612) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 7248314404) (lf 1006706695)) (node (lf 15503646887) (lf 1080981571400237142) (lf 15503646887) (lf 15503646887)) (node (lf 16040714383) (lf 9298086860234290741312) (lf 16040714383) (lf 16040714383)) (node (lf 8255332403) (lf 122610043732050) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971784712) (lf 3178861) (lf 6936804531906789441586) (lf 1224996691971784712)) (node (lf 12416606357) (lf 117657945423896) (lf 12416606357) (lf 12416606357)) (node (lf 9076798002144061472918) (lf 127556167467016) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956283625) (lf 1044932977064558600) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31337759301641) (lf 10939990040) (lf 1044953873423073340) (lf 31337759301641)) (node (lf 12953526425) (lf 8043708243428550230044) (lf 12953526425) (lf 12953526425)) (node (lf 942187) (lf 105014500835364) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 93463052107788) (lf 2105567) (lf 2105567))) (node (node (lf 516119) (lf 15033983072) (lf 516119) (lf 516119)) (node (lf 12953559225) (lf 15033172052) (lf 12953559225) (lf 12953559225)) (node (lf 136904835899593) (lf 105015306715186) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326229) (lf 828743702544842772) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133315338245) (lf 3375433) (lf 1099005860212703268) (lf 40133315338245)) (node (lf 1053944579064422562) (lf 8043465042451602014224) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16175079625) (lf 981897974504915022) (lf 16175079625) (lf 16175079625)) (node (lf 68727597867109) (lf 1099005867393450088) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161191059) (lf 3342709) (lf 1098976173398507570) (lf 14161191059)) (node (lf 31339772796967) (lf 7600923333064909127704) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454455960) (lf 105014769303564) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389615675) (lf 1044938474622779400) (lf 8389615675) (lf 8389615675))) (node (node (lf 972878684850667668) (lf 10469269532) (lf 115455969345604) (lf 972878684850667668)) (node (lf 103916399648923) (lf 131953073193006) (lf 103916399648923) (lf 103916399648923)) (node (lf 8929278100447367282850) (lf 115455096930340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067521) (lf 103358656905228) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 107214061338670) (lf 1564815) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 6863008546213539004462) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250155) (lf 105015977525308) (lf 16846250155) (lf 16846250155)) (node (lf 3440927) (lf 945837291111792660) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 891806189405683748) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 900827140340645946) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489704943750) (lf 8265006136212335362102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 7248535620) (lf 16175194347) (lf 16175194347))) (node (node (lf 15944059559941) (lf 3359063) (lf 9002956955159259398182) (lf 15944059559941)) (node (lf 131403384971431) (lf 138548129792016) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089988771729391762) (lf 14497079391) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986798647) (lf 81368826675208) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 3441023) (lf 1098979471933341752) (lf 10537312403)) (node (lf 9076653869361651925142) (lf 9150593950447406153752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138553499271324) (lf 127556167467020) (lf 138553499271324) (lf 138553499271324)) (node (lf 70926889492541) (lf 14496399368) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1286173) (lf 13087719478) (lf 1098993765584617546) (lf 1286173)) (node (lf 1423205656064114716) (lf 131953878499386) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7986798631) (lf 105014501081126) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 127557845188620) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3522871) (lf 1098979471933243428) (lf 872488965)) (node (lf 1368103) (lf 963883583041880142) (lf 1368103) (lf 1368103)) (node (lf 58829174300683) (lf 8043681238323460374586) (lf 58829174300683) (lf 58829174300683)) (node (lf 1657395039200723048) (lf 14497079370) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892722831) (lf 3490145) (lf 118758664863786) (lf 13892722831)) (node (lf 11289668611578869858322) (lf 85772107743256) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12618104422856248573974) (lf 4563918856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 70926621122665) (lf 91264028819464) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893319) (lf 9664225296) (lf 891816085010546748) (lf 10268893319)) (node (lf 12953526455) (lf 138548935098396) (lf 12953526455) (lf 12953526455)) (node (lf 1843417) (lf 122605479165972) (lf 1843417) (lf 1843417)) (node (lf 1056879) (lf 4563697676) (lf 1056879) (lf 1056879))) (node (node (lf 12684894365) (lf 688163) (lf 12684894365) (lf 12684894365)) (node (lf 516143) (lf 123158724870216) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 105014769516586) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260685) (lf 747678906567671828) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617368583) (lf 3506497) (lf 108858899480612) (lf 2617368583)) (node (lf 1908921) (lf 1080983770423492698) (lf 1908921) (lf 1908921)) (node (lf 1974479) (lf 8855446067257749012544) (lf 1974479) (lf 1974479)) (node (lf 16443662547) (lf 122609640243282) (lf 16443662547) (lf 16443662547))) (node (node (lf 1204243) (lf 3309933) (lf 846774593728774194) (lf 1204243)) (node (lf 16443138197) (lf 136349643374616) (lf 16443138197) (lf 16443138197)) (node (lf 136903762043081) (lf 14966161416) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956185305) (lf 891813885987192840) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 31338296188937) (lf 878301993096364056) (lf 945864778902454340) (lf 31338296188937)) (node (lf 1531963) (lf 9298167905236374257692) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 122607492284452) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 846774590507466764) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 16107724912) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 123159664394326) (lf 1597507) (lf 1597507)) (node (lf 16712081641) (lf 101161445654584) (lf 16712081641) (lf 16712081641)) (node (lf 3473689) (lf 846758098772656148) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 801731997700866086) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 6862891436130552741904) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 9298140911126400680014) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 81365202731016) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161240211) (lf 3449251) (lf 118759202062386) (lf 14161240211)) (node (lf 65424767508503) (lf 9298023787849274884120) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696389844703002698) (lf 122607894986764) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8255266875) (lf 115454224400392) (lf 8255266875) (lf 8255266875))) (node (node (lf 1946378259) (lf 878297595318222876) (lf 127550597431364) (lf 1946378259)) (node (lf 102816351084699) (lf 105565330604086) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 14967046180) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 4966613004) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830105) (lf 1080959575597105187) (lf 2214830105) (lf 2214830105)) (node (lf 56630687948871) (lf 837765193840148526) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 108864469516356) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178789) (lf 8560235087493820203028) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 846774590507466788) (lf 1597573)) (node (lf 303139) (lf 981891933633462330) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 7896107283534492270646) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 108864469549126) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206980094371930116) (lf 3490135) (lf 1098969576329019430) (lf 1206980094371930116)) (node (lf 1974447) (lf 7084387473004291375120) (lf 1974447) (lf 1974447)) (node (lf 46734814781461) (lf 105013292728328) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 81371108376584) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 1597475) (lf 891813888537444408) (lf 10537312389)) (node (lf 35737953558553) (lf 95667980976156) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 7248535564) (lf 778327) (lf 778327)) (node (lf 14020102025499227553852) (lf 134148204101640) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 33537319477269) (lf 13087752250) (lf 127550597431370) (lf 33537319477269)) (node (lf 139101174472891) (lf 113262583201856) (lf 139101174472891) (lf 139101174472891)) (node (lf 15638257863) (lf 105014501130278) (lf 15638257863) (lf 15638257863)) (node (lf 3293443) (lf 134148204101644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3309881) (lf 118759872757796) (lf 1409392645)) (node (lf 56628540137479) (lf 1135020368882270286) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328519691862294538) (lf 9298276008120105762874) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952553) (lf 127558314950730) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706439) (lf 3195235) (lf 891806189674348586) (lf 13892706439)) (node (lf 92487031319406406267060242) (lf 9297861658262689251352) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804250415303) (lf 108864469516296) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259515448) (lf 891806189405683720) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642899) (lf 878304191582781456) (lf 1044938474622844988) (lf 14429642899)) (node (lf 16711622839) (lf 8855274910680699322396) (lf 16711622839) (lf 16711622839)) (node (lf 17248821465) (lf 1004418175557320724) (lf 17248821465) (lf 17248821465)) (node (lf 1007711) (lf 7248052236) (lf 1007711) (lf 1007711))) (node (node (lf 270359) (lf 14362632278) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 13825114190) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004680) (lf 105014769844266) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408145) (lf 765693305077186580) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 134148203823140) (lf 13355835527)) (node (lf 58827831894059) (lf 1135030264486920288) (lf 58827831894059) (lf 58827831894059)) (node (lf 16175079631) (lf 9298239982621621616704) (lf 16175079631) (lf 16175079631)) (node (lf 16846315731) (lf 14497079404) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 3408241) (lf 97863783186482) (lf 5570207763)) (node (lf 16443220117) (lf 7084369463003828371480) (lf 16443220117) (lf 16443220117)) (node (lf 123709622395033) (lf 81370235961356) (lf 123709622395033) (lf 123709622395033)) (node (lf 9445854497302812229816) (lf 1044936275599491080) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330428900450345598984) (lf 107212584943640) (lf 1098987168514752580) (lf 10330428900450345598984)) (node (lf 67624059232299) (lf 102266258800686) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 6375899172) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 1044932977064558604) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 16912449571) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 123159932829786) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 118760075100216) (lf 1925227) (lf 1925227)) (node (lf 3277083) (lf 891794094777991188) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1138699) (lf 3359055) (lf 7748479278952925855782) (lf 1138699)) (node (lf 11142112669538808283150) (lf 95667175669776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033483997203) (lf 1080987063388209236) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980549875) (lf 103358119641096) (lf 16980549875) (lf 16980549875))) (node (node (lf 15944596496403) (lf 3219847) (lf 1098976173398786098) (lf 15944596496403)) (node (lf 65424633159703) (lf 8043681219631762702360) (lf 65424633159703) (lf 65424633159703)) (node (lf 16846119123) (lf 14965833740) (lf 16846119123) (lf 16846119123)) (node (lf 16980599019) (lf 134148203773960) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959644171) (lf 107212853379100) (lf 1044943972181033030) (lf 3959644171)) (node (lf 7010609527555859234970) (lf 117659958689846) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 12818677796) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 7248314380) (lf 17249050865) (lf 17249050865))) (node (node (lf 2214797329) (lf 878304194132918326) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441399517284) (lf 6375948356) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309861) (lf 1098997066267262996) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 846767993437601828) (lf 90117)) (node (lf 6510092321) (lf 963877534855512118) (lf 6510092321) (lf 6510092321)) (node (lf 127008023060679) (lf 9298086850338686091310) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 14496292932) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033287691) (lf 3539279) (lf 91266713419814) (lf 5033287691)) (node (lf 11745452199) (lf 113259361976336) (lf 11745452199) (lf 11745452199)) (node (lf 102158438002440724053245970) (lf 9150666047623862812768) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 127550328242184) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46730922074117) (lf 3441021) (lf 9002857885863061717048) (lf 46730922074117)) (node (lf 93696104730988573316399126) (lf 8265069170114444247064) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101288605) (lf 6375948300) (lf 15101288605) (lf 15101288605)) (node (lf 16846250203) (lf 1098987168514752520) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 1135014318951071772) (lf 1098997069622706246) (lf 12550643867)) (node (lf 1548349) (lf 105565599039546) (lf 1548349) (lf 1548349)) (node (lf 16376463589) (lf 134155384815652) (lf 16376463589) (lf 16376463589)) (node (lf 17249018049) (lf 108858899480588) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1204363) (lf 3195187) (lf 101159633616932) (lf 1204363)) (node (lf 1400995) (lf 1116999922857476160) (lf 1400995) (lf 1400995)) (node (lf 14564270279) (lf 8265123229802647207990) (lf 14564270279) (lf 14564270279)) (node (lf 8855513644349823500462) (lf 1044943978019749958) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 3490139) (lf 6936804527508742930474) (lf 5301739535)) (node (lf 1974417) (lf 9150449830861283524624) (lf 1974417) (lf 1974417)) (node (lf 1531287650685304852) (lf 91265840758792) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577781943) (lf 4563697672) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 13086916643) (lf 945857084065988664) (lf 3691192343)) (node (lf 1405189058732695606) (lf 113260167282716) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827023) (lf 122605478903828) (lf 1827023) (lf 1827023)) (node (lf 17249050869) (lf 945837291111350284) (lf 17249050869) (lf 17249050869))) (node (node (lf 10478020865789331144716) (lf 13422362659) (lf 1044950569519480914) (lf 10478020865789331144716)) (node (lf 139101174472861) (lf 131954281152576) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781927) (lf 1044940128051331110) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 891794094777729044) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 115454224400420) (lf 4630814725)) (node (lf 11745419399) (lf 138551552344148) (lf 11745419399) (lf 11745419399)) (node (lf 12322920488879339913230) (lf 9298059838636526469184) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 134155384815690) (lf 7852679219) (lf 7852679219))) (node (node (lf 18143082815497) (lf 3211625) (lf 93465736724522) (lf 18143082815497)) (node (lf 16308986035) (lf 109961363914776) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571270) (lf 122609640030216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554777) (lf 97861098684424) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1253401) (lf 1080971122617221136) (lf 1044938474622894140) (lf 1253401)) (node (lf 1515673) (lf 9150449837458353291292) (lf 1515673) (lf 1515673)) (node (lf 942181) (lf 81371108990996) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 118758396182540) (lf 2105595) (lf 2105595))) (node (node (lf 516123) (lf 15033172003) (lf 516123) (lf 516123)) (node (lf 96718788228421268288241696) (lf 138552290541646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016103) (lf 1004411580500721714) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 7748461254658811691028) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271623) (lf 3162439) (lf 14496399396) (lf 13745036271623)) (node (lf 129205167055019) (lf 6715299469142098378768) (lf 129205167055019) (lf 129205167055019)) (node (lf 1974497) (lf 8265123239698251857992) (lf 1974497) (lf 1974497)) (node (lf 68727597867123) (lf 127550597431391) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 3539313) (lf 891810590002561074) (lf 10134659219)) (node (lf 134153036513428) (lf 7084387477402337886232) (lf 134153036513428) (lf 134153036513428)) (node (lf 1117015867454570648) (lf 105014500835340) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389615731) (lf 103359059558408) (lf 8389615731) (lf 8389615731))) (node (node (lf 828750302635278484) (lf 1080971123154092056) (lf 134148203823172) (lf 828750302635278484)) (node (lf 94905178124558541550600218) (lf 117659421818926) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 6375948324) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 118759604289548) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 878304193596047406) (lf 1237135) (lf 1237135)) (node (lf 11953940565910847266882) (lf 136355548954736) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8255266891) (lf 1099000916973879352) (lf 8255266891) (lf 8255266891)) (node (lf 3490077) (lf 1098959680724041748) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 828755793682972708) (lf 155655)) (node (lf 10805780625) (lf 1116999922186387510) (lf 10805780625) (lf 10805780625)) (node (lf 7896134315035445444742) (lf 7379562420672666271798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927759) (lf 127558314950724) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476885643) (lf 3375445) (lf 118758396477478) (lf 11476885643)) (node (lf 16040452263) (lf 123154966773776) (lf 16040452263) (lf 16040452263)) (node (lf 120410953375891) (lf 105014501302310) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147479) (lf 846758097832804360) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 3359103) (lf 118759604387896) (lf 10182981046450943836164)) (node (lf 135801968320663) (lf 8265123213309972791320) (lf 135801968320663) (lf 135801968320663)) (node (lf 2072801) (lf 14497079308) (lf 2072801) (lf 2072801)) (node (lf 68727732084845) (lf 1044950569250865160) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 13087653934) (lf 118761349333066) (lf 14698111115)) (node (lf 68723839311901) (lf 117660227125306) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 860288695038050342) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 1044950569250865164) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3359031) (lf 118759604289572) (lf 1597587)) (node (lf 1315106069256880132) (lf 1080973874818842696) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 127557845983430) (lf 8265006138411358617658) (lf 127557845983430) (lf 127557845983430)) (node (lf 13577380161132323242088) (lf 122608834936902) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 3408225) (lf 846770192997908522) (lf 5301985295)) (node (lf 32439284424723) (lf 8265123208911926280208) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248672326) (lf 97862910623752) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393833) (lf 127550328438792) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838659591) (lf 878287698908119056) (lf 1098997068683182136) (lf 5838659591)) (node (lf 1515703) (lf 123155772080156) (lf 1515703) (lf 1515703)) (node (lf 1585337444088922144) (lf 1004403881905946644) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1153060609606975676) (lf 91262015537164) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12684861595) (lf 13825761358) (lf 1099005866923688040) (lf 12684861595)) (node (lf 532543) (lf 13422461000) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 1099000915765919782) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178765) (lf 1044916484390027284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 134148203773988) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1135024766928781398) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998018190) (lf 8265105220901695832128) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7718199347) (lf 1044957723190165586) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971768328) (lf 3195245) (lf 828760192534904882) (lf 1224996691971768328)) (node (lf 16443187379) (lf 119856968712216) (lf 16443187379) (lf 16443187379)) (node (lf 9076798001593970114710) (lf 127550328922120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283609) (lf 97863783038984) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 18143619751945) (lf 10201096216) (lf 1098997068951617596) (lf 18143619751945)) (node (lf 16711688377) (lf 8265069172313467502620) (lf 16711688377) (lf 16711688377)) (node (lf 106994141370981130044981282) (lf 122606686879780) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 93463454760972) (lf 2105535) (lf 2105535))) (node (node (lf 778263) (lf 16107044899) (lf 778263) (lf 778263)) (node (lf 12953559201) (lf 16107044948) (lf 12953559201) (lf 12953559201)) (node (lf 16712016101) (lf 122607492759602) (lf 16712016101) (lf 16712016101)) (node (lf 3375385) (lf 9002839851673342902292) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852209157) (lf 3408201) (lf 134148204101668) (lf 40133852209157)) (node (lf 1053937981793255562) (lf 8264825971336519286800) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101141137) (lf 1008919572671791182) (lf 15101141137) (lf 15101141137)) (node (lf 68727597867093) (lf 134153237332076) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 3252619) (lf 972892980178993202) (lf 12013723795)) (node (lf 31339772796951) (lf 8043645190834743672856) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 105015306240012) (lf 1794139) (lf 1794139)) (node (lf 8255332443) (lf 103361341259784) (lf 8255332443) (lf 8255332443))) (node (node (lf 972878685320454294) (lf 10940022812) (lf 127557845188676) (lf 972878685320454294)) (node (lf 138001394393267) (lf 136351119769646) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876069) (lf 122609640030244) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 118759872757772) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826959) (lf 963877534318641198) (lf 1826959) (lf 1826959)) (node (lf 11953940565910645915652) (lf 7084369475098456277038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 137454927306922) (lf 118760075132988) (lf 137454927306922) (lf 137454927306922)) (node (lf 3473695) (lf 1044916484390338580) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 945849385739436068) (lf 1106053)) (node (lf 15101075617) (lf 927848738104918074) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 8855301946572114755638) (lf 1646665) (lf 1646665)) (node (lf 16175194343) (lf 14966161476) (lf 16175194343) (lf 16175194343))) (node (node (lf 1206973497100812292) (lf 3408215) (lf 1044953871946678310) (lf 1206973497100812292)) (node (lf 8781505959233624260750) (lf 7084369458605781860368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089990970752647314) (lf 12817891336) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 945837291111350280) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 3473791) (lf 7748524324844804292664) (lf 86321931657349)) (node (lf 9076653869361651826838) (lf 9298167903037351002136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 127550328922124) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 134154915053576) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944730714125) (lf 12482723875) (lf 127557845188682) (lf 15944730714125)) (node (lf 1423205656265465884) (lf 136351925076026) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 6912794663) (lf 122606687125542) (lf 6912794663) (lf 6912794663)) (node (lf 3227907) (lf 14496399372) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 103358656905252) (lf 1409359877)) (node (lf 30239724199943) (lf 981897981551394894) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519692063694914) (lf 9150566947541339553850) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657395039200706664) (lf 14496292938) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745222795) (lf 3514795) (lf 1044928579018194986) (lf 11745222795)) (node (lf 11289920815357227327522) (lf 6862891440528599253016) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441748167) (lf 12818350088) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926621122617) (lf 945847186716147720) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12282175639) (lf 13087408144) (lf 103359059623996) (lf 12282175639)) (node (lf 106115288719513) (lf 7084333436405832597532) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272225) (lf 1004411578487455764) (lf 15101272225) (lf 15101272225)) (node (lf 1056863) (lf 108856349065228) (lf 1056863) (lf 1056863))) (node (node (lf 12684861589) (lf 1335380) (lf 12684861589) (lf 12684861589)) (node (lf 1581247) (lf 131954818023496) (lf 1581247) (lf 1581247)) (node (lf 62129454227529) (lf 105014769565738) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293453) (lf 7748380189865518874644) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617434119) (lf 3522881) (lf 1098987168514752548) (lf 2617434119)) (node (lf 15570763942) (lf 1135026965952036954) (lf 15570763942) (lf 15570763942)) (node (lf 1695889) (lf 9150593972437638709312) (lf 1695889) (lf 1695889)) (node (lf 16443662515) (lf 1098993765584617535) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 3342701) (lf 891810587452407858) (lf 1543675923)) (node (lf 12685090965) (lf 138548666662936) (lf 12685090965) (lf 12685090965)) (node (lf 119311441666201) (lf 134153237331976) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303956054201) (lf 101160036270088) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84626873552489231146975240) (lf 878304192119652376) (lf 118760543928388) (lf 84626873552489231146975240)) (node (lf 33539064487979) (lf 9298239962830412316700) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 105015708942372) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 97861098684428) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 16644333688) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 131955757547606) (lf 565315) (lf 565315)) (node (lf 16175145161) (lf 122607895085112) (lf 16175145161) (lf 16175145161)) (node (lf 3490073) (lf 972880883537641492) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 6936804525309719674918) (lf 9740205138888510980100)) (node (lf 25841409253391) (lf 7084252365015470014480) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757764691) (lf 9150593980134220103758) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936101522781798484) (lf 2416017416) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161436819) (lf 3506553) (lf 1098997068280528946) (lf 14161436819)) (node (lf 30239992635415) (lf 7600959361861928157208) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765570287405265141786) (lf 105015977410572) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8255135803) (lf 14496071688) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959660571) (lf 878301993364799516) (lf 1099005860212703300) (lf 3959660571)) (node (lf 138001260109995) (lf 109963377180726) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 127556167467044) (lf 7047258149) (lf 7047258149)) (node (lf 8657969217) (lf 115454224400396) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214830097) (lf 1080959575597277230) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768226848834) (lf 8855274920576303972398) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314408036) (lf 108858027065412) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195173) (lf 945837292856688660) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 118759201587236) (lf 1138823)) (node (lf 319523) (lf 1008913531397734458) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 9150485880549023481910) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943791) (lf 108858027098182) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3539287) (lf 801734196724121642) (lf 1171471)) (node (lf 12953444497) (lf 9297996761853464100880) (lf 12953444497) (lf 12953444497)) (node (lf 64327135158293) (lf 122605478772744) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 1098959680723648520) (lf 16712130743) (lf 16712130743))) (node (node (lf 702645114753925252) (lf 1335363) (lf 9002902921859335503928) (lf 702645114753925252)) (node (lf 66524816023607) (lf 100066027552796) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 134153237331980) (lf 778319) (lf 778319)) (node (lf 14020102025498824900668) (lf 81366276538380) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 33537050976269) (lf 12885426211) (lf 1099005860212703306) (lf 33537050976269)) (node (lf 12685107357) (lf 12885590080) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 945860936248999974) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 747678904554389524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 1044938474622779428) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 117660831105108) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 7600959383852160712768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974505) (lf 12818677834) (lf 1974505) (lf 1974505))) (node (node (lf 13892968591) (lf 3228003) (lf 972886382572257322) (lf 13892968591)) (node (lf 12550856883) (lf 95667712540696) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 122608834625544) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164280) (lf 118758664650760) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282159239) (lf 927848735286345744) (lf 103361341325372) (lf 12282159239)) (node (lf 136901614297241) (lf 9150422815860589019164) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101272225) (lf 118760074805268) (lf 15101272225) (lf 15101272225)) (node (lf 974959) (lf 134148203511820) (lf 974959) (lf 974959))) (node (node (lf 270351) (lf 14362894422) (lf 270351) (lf 270351)) (node (lf 1581121) (lf 117661569302606) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860044872) (lf 1098983323848310826) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440913) (lf 8560054943508725055508) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 118761349333028) (lf 11208417415)) (node (lf 10994736881380318601250) (lf 1117024662070427760) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15101190289) (lf 9298276011418640646208) (lf 15101190289) (lf 15101190289)) (node (lf 16846315699) (lf 14496399455) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 3441009) (lf 1098976173398458418) (lf 3422740499)) (node (lf 103366442500244) (lf 7379517368183718068248) (lf 103366442500244) (lf 103366442500244)) (node (lf 136904298930329) (lf 122605478772748) (lf 136904298930329) (lf 136904298930329)) (node (lf 9187586568371679461560) (lf 101162317971464) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330428900450345582600) (lf 963859940656201752) (lf 115454224449604) (lf 10330428900450345582600)) (node (lf 32439015923739) (lf 105564793733166) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 14965833764) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 97863783038988) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 16912769148) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 131956025983066) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 122610043519032) (lf 7449976939) (lf 7449976939)) (node (lf 3375389) (lf 81368827068436) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1812045835) (lf 3408207) (lf 846767996659007526) (lf 1812045835)) (node (lf 11142328850567594852390) (lf 100065222246416) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227623530515) (lf 1135030259721961556) (lf 63227623530515) (lf 63227623530515)) (node (lf 139104933028069) (lf 4563501064) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46730922074131) (lf 3244411) (lf 846777889579302968) (lf 46730922074131)) (node (lf 93694038668630720082395158) (lf 8265042148516679974936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14698569883) (lf 108864469516300) (lf 14698569883) (lf 14698569883)) (node (lf 16980599003) (lf 108856617779208) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 972892981521170502) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 123157516910646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 7248535588) (lf 7852564549) (lf 7852564549)) (node (lf 17249050849) (lf 134148203773964) (lf 17249050849) (lf 17249050849))) (node (node (lf 4362346521) (lf 878307492667850806) (lf 4362346521) (lf 4362346521)) (node (lf 98531217821735768159698950) (lf 9298023799943902789678) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868452) (lf 14965882948) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326245) (lf 1044916484659019796) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 891803990382395428) (lf 155653)) (node (lf 10805813401) (lf 981891933365026870) (lf 10805813401) (lf 10805813401)) (node (lf 127008023109831) (lf 9150593962542034059310) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 14967046212) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3162451) (lf 1098969576328691750) (lf 2885902347)) (node (lf 11745452175) (lf 9664364560) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020455122562727954) (lf 12818571276) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 7247855624) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509573) (lf 3473789) (lf 891813885987291192) (lf 46731190509573)) (node (lf 101717107957927) (lf 9150512885654113337368) (lf 101717107957927) (lf 101717107957927)) (node (lf 2072795) (lf 115461539381260) (lf 2072795) (lf 2072795)) (node (lf 16846250171) (lf 14496120840) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 11677319203) (lf 1044943972449714246) (lf 12550627475)) (node (lf 35738222026781) (lf 109963645616186) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892455) (lf 860280998456541222) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 1098987168514752524) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3227955) (lf 891813885987192868) (lf 1335435)) (node (lf 1466531) (lf 927851487487967304) (lf 1466531) (lf 1466531)) (node (lf 15638012103) (lf 9150593966940080570422) (lf 15638012103) (lf 15638012103)) (node (lf 1974385) (lf 1044943972181205062) (lf 1974385) (lf 1974385))) (node (node (lf 3154239499) (lf 3539291) (lf 828755794488393770) (lf 3154239499)) (node (lf 16174817425) (lf 9298023783451228373008) (lf 16174817425) (lf 16174817425)) (node (lf 1531287650685190164) (lf 122606686879752) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16577650871) (lf 108856349065224) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 117660831105059) (lf 9002956965054864048184) (lf 5838675991)) (node (lf 1405189058262908952) (lf 10469670940) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843297) (lf 860278798225293332) (lf 1843297) (lf 1843297)) (node (lf 141304224719037) (lf 118757188075532) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478020867438799912972) (lf 13423108168) (lf 9003056058540317540434) (lf 10478020867438799912972)) (node (lf 16980091037) (lf 136352327729216) (lf 16980091037) (lf 16980091037)) (node (lf 15503777959) (lf 105014501408806) (lf 15503777959) (lf 15503777959)) (node (lf 3227913) (lf 81368826806292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1212549) (lf 3277117) (lf 14496071716) (lf 1212549)) (node (lf 15503581351) (lf 981902379597906006) (lf 15503581351) (lf 15503581351)) (node (lf 16040714439) (lf 8265069192104676802624) (lf 16040714439) (lf 16040714439)) (node (lf 7986896947) (lf 118761350226002) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224988445433233416) (lf 3260777) (lf 8560235099588448108586) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 113259898847256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 14496292872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775456473) (lf 891810587452260360) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 13745439023113) (lf 1135014318145765392) (lf 972892980850081852) (lf 13745439023113)) (node (lf 2039993) (lf 7600959364060951412764) (lf 2039993) (lf 2039993)) (node (lf 876647) (lf 122605479493652) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 1044926379994693644) (lf 2105591) (lf 2105591))) (node (node (lf 778267) (lf 15033720928) (lf 778267) (lf 778267)) (node (lf 11806492703664705601568) (lf 14362001492) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257865) (lf 118760075051058) (lf 15638257865) (lf 15638257865)) (node (lf 3277077) (lf 972878684514353172) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133315338247) (lf 3293511) (lf 134154915053604) (lf 40133315338247)) (node (lf 129204361715851) (lf 7084234350616960499728) (lf 129204361715851) (lf 129204361715851)) (node (lf 1843345) (lf 9150593976835685220424) (lf 1843345) (lf 1843345)) (node (lf 66528306159701) (lf 127558314983528) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10403094675) (lf 3277173) (lf 118759201783858) (lf 10403094675)) (node (lf 134153036562580) (lf 9297996766251510611992) (lf 134153036562580) (lf 134153036562580)) (node (lf 1117012018962432152) (lf 91265840758796) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8389615723) (lf 945859281344233480) (lf 8389615723) (lf 8389615723))) (node (node (lf 972865490711134356) (lf 1116999920173121560) (lf 118761349333060) (lf 972865490711134356)) (node (lf 94905178124557991190806554) (lf 119858445107246) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990851) (lf 14965882916) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 1044936275599491084) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 900827139535339566) (lf 1564823) (lf 1564823)) (node (lf 11953868501719538221060) (lf 138554572243056) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181262891) (lf 105015977476156) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 972886381095862292) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548871) (lf 3244331) (lf 846770192460890148) (lf 548871)) (node (lf 12953329817) (lf 1135014320695902262) (lf 12953329817) (lf 12953329817)) (node (lf 8486430125394151096454) (lf 7600923349557583544374) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927727) (lf 7248314431) (lf 7449927727) (lf 7449927727))) (node (node (lf 93468824289419) (lf 3391829) (lf 972892979373686822) (lf 93468824289419)) (node (lf 16040452239) (lf 131951059927056) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970954113218) (lf 12818571332) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 81368424022024) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657363) (lf 3383707) (lf 1044936275599589432) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 8855419023669752184856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843357) (lf 14496292876) (lf 1843357) (lf 1843357)) (node (lf 68727732019261) (lf 1098993765584617480) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698373275) (lf 12215148598) (lf 1044950569250865226) (lf 14698373275)) (node (lf 1423172670715281436) (lf 119859250413626) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7449927751) (lf 1004403883113906214) (lf 7449927751) (lf 7449927751)) (node (lf 3187075) (lf 115455969345548) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 1044936275599491108) (lf 7158066364012550996100)) (node (lf 1315106069256880132) (lf 1135017070347386952) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 58829979639883) (lf 8855301948771138011194) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792662171752) (lf 1099000917913403462) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956875) (lf 3440993) (lf 891806189405896746) (lf 9731956875)) (node (lf 63225878470707) (lf 9150593946049359642640) (lf 63225878470707) (lf 63225878470707)) (node (lf 12617996332616565440534) (lf 105015708942344) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528440393785) (lf 7248052232) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5838921751) (lf 9663963152) (lf 1044936275868319800) (lf 5838921751)) (node (lf 12416639129) (lf 131951865233436) (lf 12416639129) (lf 12416639129)) (node (lf 1585337444088922144) (lf 81368424374292) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 101158828146700) (lf 1056891) (lf 1056891))) (node (node (lf 103914654638229) (lf 13825065027) (lf 134154915053676) (lf 103914654638229)) (node (lf 516155) (lf 117661166649416) (lf 516155) (lf 516155)) (node (lf 62129454243913) (lf 860285396771553322) (lf 62129454243913) (lf 62129454243913)) (node (lf 3195149) (lf 81371108507668) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 118760543928356) (lf 2617319431)) (node (lf 1515687) (lf 1008926174237950042) (lf 1515687) (lf 1515687)) (node (lf 1695945) (lf 9298122889031309770816) (lf 1695945) (lf 1695945)) (node (lf 16577896691) (lf 115461539594322) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187983) (lf 3244397) (lf 7748461271151486107698) (lf 1187983)) (node (lf 12685041813) (lf 123155503644696) (lf 12685041813) (lf 12685041813)) (node (lf 136904298930391) (lf 12818677768) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238745) (lf 1098976173398310920) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 31338296188949) (lf 13087473688) (lf 1044938474891575356) (lf 31338296188949)) (node (lf 136902151184537) (lf 1008892084881096732) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 105014769303588) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 118758664650764) (lf 2056439) (lf 2056439))) (node (node (lf 778255) (lf 16107462768) (lf 778255) (lf 778255)) (node (lf 17248559293) (lf 16643981396) (lf 17248559293) (lf 17248559293)) (node (lf 15638241481) (lf 1098983324385181746) (lf 15638241481) (lf 15638241481)) (node (lf 3408153) (lf 846758098370002964) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 765703200681836582) (lf 40133852274697)) (node (lf 1053944578863022218) (lf 9150269686876188377104) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1080987069697294480) (lf 8043744299713359953998) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 66528306045013) (lf 134148204101727) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161207443) (lf 3375481) (lf 945853785531105330) (lf 14161207443)) (node (lf 31339772698647) (lf 8265006119719660945432) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626072694811) (lf 97862910623756) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255332411) (lf 108856349327368) (lf 8255332411) (lf 8255332411))) (node (node (lf 972878685320454292) (lf 10469531676) (lf 14496399428) (lf 972878685320454292)) (node (lf 103916399583387) (lf 138550143057966) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315726437) (lf 14497079332) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 1044938474622779404) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 981891932828155950) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 8264961095818015064110) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 118759873044540) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490079) (lf 1098959680724090900) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 118758664650788) (lf 1138821)) (node (lf 8265006124671490523280) (lf 107214866645050) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 57729259987013) (lf 9298023804341949300790) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194319) (lf 134153237332036) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206980094371930122) (lf 3424599) (lf 118758396756006) (lf 1206980094371930122)) (node (lf 1581231) (lf 7896026197850478526480) (lf 1581231) (lf 1581231)) (node (lf 8929206034056095482002) (lf 6375440392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 118757188075528) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537345173) (lf 3506559) (lf 972886383511781432) (lf 10537345173)) (node (lf 9076653868811560468630) (lf 9150666008041444212760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 127558314950668) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 127550597431304) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 33537051025429) (lf 12483584058) (lf 14496399434) (lf 33537051025429)) (node (lf 12953559227) (lf 138550948364346) (lf 12953559227) (lf 12953559227)) (node (lf 16040927463) (lf 891817740720455718) (lf 16040927463) (lf 16040927463)) (node (lf 3260675) (lf 134154915053580) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 891816085010481188) (lf 2483101701)) (node (lf 56628540203047) (lf 1008919579315667022) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 9298167921729048674362) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194345) (lf 127556167467082) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706443) (lf 3539297) (lf 93465736675370) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 7084252369413516525592) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415315) (lf 6375899144) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077753) (lf 118758396182536) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429659287) (lf 878297594512916496) (lf 945859281344299068) (lf 14429659287)) (node (lf 136902151184567) (lf 7084369465202851627036) (lf 136902151184567) (lf 136902151184567)) (node (lf 2105569) (lf 81370236403732) (lf 2105569) (lf 2105569)) (node (lf 1007735) (lf 14495809548) (lf 1007735) (lf 1007735))) (node (node (lf 846764701413228692) (lf 688195) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564859) (lf 136352864600136) (lf 1564859) (lf 1564859)) (node (lf 66528037642313) (lf 118760074985514) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326221) (lf 972868788909555732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 115454224449572) (lf 4765048839)) (node (lf 1400875) (lf 1080987068958376032) (lf 1400875) (lf 1400875)) (node (lf 15101190345) (lf 9298167925027583557696) (lf 15101190345) (lf 15101190345)) (node (lf 16577880275) (lf 1099000918718709842) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 3285391) (lf 118759201734706) (lf 1812111379)) (node (lf 16443220153) (lf 7379481339386699038744) (lf 16443220153) (lf 16443220153)) (node (lf 136903762043033) (lf 134155384815624) (lf 136903762043033) (lf 136903762043033)) (node (lf 136904835801273) (lf 945857082320945160) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10330320810210796666888) (lf 878307490654584856) (lf 1044943972181000260) (lf 10330320810210796666888)) (node (lf 67624059232307) (lf 9298275991627431346204) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876131) (lf 122607894986788) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 891810587452260364) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 16643981379) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 136353804124246) (lf 581699) (lf 581699)) (node (lf 16712016073) (lf 1004411580903374904) (lf 16712016073) (lf 16712016073)) (node (lf 3522841) (lf 8560136008302017871892) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9740205143286557491204) (lf 3293515) (lf 828753595465138214) (lf 9740205143286557491204)) (node (lf 61026049810471) (lf 8264843985735028801552) (lf 61026049810471) (lf 61026049810471)) (node (lf 47834460741651) (lf 9298167932724164952142) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028083) (lf 91262015340552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7748434236364146507923) (lf 3539321) (lf 1044932977333436466) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 900803493995544600) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696389844703002650) (lf 12818350092) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 114248065300118170422165562) (lf 127550328700936) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 6107144219) (lf 878304192388087836) (lf 134148204101700) (lf 6107144219)) (node (lf 138001260109979) (lf 113261912113206) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 127550328922148) (lf 7852630117) (lf 7852630117)) (node (lf 8657838145) (lf 14496071692) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 1080971124630487086) (lf 4362346525) (lf 4362346525)) (node (lf 98530627489893313900199942) (lf 9150422825756193669166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639371844329750628) (lf 122608834625604) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227941) (lf 1044953870738718740) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 97863783039012) (lf 1204359)) (node (lf 352291) (lf 1080971125435793466) (lf 352291) (lf 352291)) (node (lf 1477237857281687620) (lf 9150512902146787754038) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 3359067) (lf 7748434245155675324458) (lf 1140973579)) (node (lf 16174817455) (lf 7379562399781945344016) (lf 16174817455) (lf 16174817455)) (node (lf 64327135043605) (lf 12818087944) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 93461307228168) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 107214061027363) (lf 118759604437048) (lf 1237015)) (node (lf 66524279136281) (lf 102265050841116) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 134148203995148) (lf 1843423) (lf 1843423)) (node (lf 16980599029) (lf 828743699054886924) (lf 16980599029) (lf 16980599029))) (node (node (lf 10477894764999764770828) (lf 12886237248) (lf 1044953874899468370) (lf 10477894764999764770828)) (node (lf 16980091067) (lf 117660629778496) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 1004418176765280294) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 828743699055018004) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 103361341259812) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 119859854393428) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 8043681241621995257920) (lf 1695823) (lf 1695823)) (node (lf 2105585) (lf 7248535626) (lf 2105585) (lf 2105585))) (node (node (lf 7600842263877932630150) (lf 3309923) (lf 8560181056392919564330) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 100065759117336) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 6375948296) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259417144) (lf 1044928579017981960) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642887) (lf 107212048072720) (lf 1098981670956597308) (lf 14429642887)) (node (lf 1581241) (lf 7379562406379015110684) (lf 1581241) (lf 1581241)) (node (lf 141302345441441) (lf 118757188689940) (lf 141302345441441) (lf 141302345441441)) (node (lf 974943) (lf 846767993437601804) (lf 974943) (lf 974943))) (node (node (lf 778273) (lf 14631067738) (lf 778273) (lf 778273)) (node (lf 70922862534689) (lf 123159127523406) (lf 70922862534689) (lf 70922862534689)) (node (lf 13282196226605860028488) (lf 105015306387506) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457297) (lf 801722102096216084) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 115455969345572) (lf 13355901063)) (node (lf 10994736874783047434250) (lf 1135039060579942512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843401) (lf 8043708267617806041160) (lf 1843401) (lf 1843401)) (node (lf 16309182643) (lf 14967046252) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 3457393) (lf 7748524321546269409330) (lf 3422773267)) (node (lf 134153036562610) (lf 7600878297068635340824) (lf 134153036562610) (lf 134153036562610)) (node (lf 136903761928345) (lf 12818087948) (lf 136903761928345) (lf 136903761928345)) (node (lf 9445854497302006923448) (lf 1098979471933243400) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 119307280507029) (lf 963877532842246168) (lf 14496120900) (lf 119307280507029)) (node (lf 67623924949035) (lf 109962840309806) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892515) (lf 108864469516324) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 1098976173398310924) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 16912449603) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 131956428636256) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 105015709368376) (lf 8255283307) (lf 8255283307)) (node (lf 3391773) (lf 118757188468756) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2885787659) (lf 3440975) (lf 945847186716393510) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 102264245534736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63227757748243) (lf 8265123247394833252438) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980582645) (lf 108856348868616) (lf 16980582645) (lf 16980582645))) (node (node (lf 46731190509587) (lf 3375485) (lf 7748479288848530505784) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 9298059816646293913624) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967331868826) (lf 108858027065356) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 945864778902454280) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957988797898440714) (lf 981891931620196380) (lf 9002956972751445442630) (lf 85232590957988797898440714)) (node (lf 9224227824150620029082) (lf 131953610063926) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 14966161444) (lf 7852564517) (lf 7852564517)) (node (lf 17249050817) (lf 945864778902454284) (lf 17249050817) (lf 17249050817))) (node (node (lf 6509830169) (lf 900827140072210486) (lf 6509830169) (lf 6509830169)) (node (lf 118211393167559) (lf 8265042160611307880494) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 115461539381316) (lf 1957999) (lf 1957999)) (node (lf 3162407) (lf 9003056024455457079316) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 118758396182564) (lf 286725)) (node (lf 10805813393) (lf 1008913531129298998) (lf 10805813393) (lf 10805813393)) (node (lf 118211393151111) (lf 7084387493895012302902) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960527) (lf 127556167467076) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 3227987) (lf 972886382303821862) (lf 5033517067)) (node (lf 16040452267) (lf 117657408552976) (lf 16040452267) (lf 16040452267)) (node (lf 102158438020456222074355730) (lf 122605479125012) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147507) (lf 81366276538376) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182728842672787832836) (lf 3506557) (lf 101160036368440) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 8265105198911463276568) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794205) (lf 115455096930316) (lf 1794205) (lf 1794205)) (node (lf 16846119099) (lf 127550328750088) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 11678277678) (lf 9003056051943247773766) (lf 14698111123)) (node (lf 68723839311931) (lf 113262180548666) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986815079) (lf 860285396503117862) (lf 7986815079) (lf 7986815079)) (node (lf 17248821441) (lf 127550328750092) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597579) (lf 3277107) (lf 101160036270116) (lf 1597579)) (node (lf 160531180961796) (lf 981894683016511560) (lf 160531180961796) (lf 160531180961796)) (node (lf 128107668906183) (lf 9150666024534118629430) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856946281) (lf 108864469827654) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154239495) (lf 3318163) (lf 972878685990748202) (lf 3154239495)) (node (lf 131954281660560) (lf 8043708236831480463376) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 105014769303560) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 115454224138248) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 119859854393379) (lf 1044953873154637880) (lf 3691175955)) (node (lf 1405189058732695576) (lf 117658213859356) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 193522637217886) (lf 1004393986301149204) (lf 193522637217886) (lf 193522637217886)) (node (lf 17249050813) (lf 1044916484389896204) (lf 17249050813) (lf 17249050813))) (node (node (lf 103914386186389) (lf 13422362691) (lf 1098993765584830546) (lf 103914386186389)) (node (lf 1135012671898730652) (lf 138551351017536) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9076870068535266164902) (lf 122606687453222) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293449) (lf 945837291111481364) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3350935) (lf 127550328700964) (lf 1105927)) (node (lf 12282290311) (lf 1008923977362178134) (lf 12282290311) (lf 12282290311)) (node (lf 13893165199) (lf 9150512907644345892928) (lf 13893165199) (lf 13893165199)) (node (lf 8255332435) (lf 118761349439570) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224996691971784716) (lf 3309929) (lf 1044953872215113770) (lf 1224996691971784716)) (node (lf 12685090995) (lf 10201235480) (lf 12685090995) (lf 12685090995)) (node (lf 9076798002144061571222) (lf 14967046152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775325369) (lf 118759201587208) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31337759301653) (lf 10200834072) (lf 8560235109484052758588) (lf 31337759301653)) (node (lf 16711622809) (lf 8265042150715703230492) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 91266713174028) (lf 2105583) (lf 2105583))) (node (node (lf 188431) (lf 15033172035) (lf 188431) (lf 188431)) (node (lf 11806492703664705568800) (lf 14630469716) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175145189) (lf 118759201955890) (lf 16175145189) (lf 16175145189)) (node (lf 3293461) (lf 8560117993903508357140) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271621) (lf 3342663) (lf 127550597431332) (lf 13745036271621)) (node (lf 837765199679471754) (lf 7895891089861657165840) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1974417) (lf 9298167929425630068808) (lf 1974417) (lf 1974417)) (node (lf 68727329415253) (lf 1099005865245966440) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 3309941) (lf 1044932977064755250) (lf 12013707411)) (node (lf 1499191) (lf 7379562404179991855128) (lf 1499191) (lf 1499191)) (node (lf 9150593986187843141784) (lf 122606686879756) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8389615707) (lf 118759872757768) (lf 8389615707) (lf 8389615707))) (node (node (lf 7969822190145161576596) (lf 1135014318682636312) (lf 1044950569250865220) (lf 7969822190145161576596)) (node (lf 103916399648939) (lf 123156980039726) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990819) (lf 115461539381284) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 101162317971468) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826967) (lf 927848737299611694) (lf 1826967) (lf 1826967)) (node (lf 11953940559313576148996) (lf 138555109113976) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 122608163520572) (lf 16040943787) (lf 16040943787)) (node (lf 3359007) (lf 8560181044298291658772) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3260715) (lf 93463052107812) (lf 155659)) (node (lf 15100813465) (lf 864793393975787578) (lf 15100813465) (lf 15100813465)) (node (lf 8486466154191170060422) (lf 864791189650931766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 12818677828) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 3424597) (lf 945847188461338662) (lf 15944059559947)) (node (lf 96218744414351) (lf 136349106503696) (lf 96218744414351) (lf 96218744414351)) (node (lf 981902380672499858) (lf 122608834625599) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896951) (lf 891794094777597960) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268876947) (lf 3408255) (lf 101162318069816) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 8855446045267516456984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2072733) (lf 14967046156) (lf 2072733) (lf 2072733)) (node (lf 70926889558125) (lf 127557845188616) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8043618171440365453450) (lf 12214362166) (lf 115455969345610) (lf 8043618171440365453450)) (node (lf 1423205656265465914) (lf 123157785346106) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7449927719) (lf 860290894061338662) (lf 7449927719) (lf 7449927719)) (node (lf 3195139) (lf 1098993765584617484) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3506487) (lf 101162317971492) (lf 1089541)) (node (lf 1315106069256880132) (lf 113262784577614) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033081278475) (lf 9150449853951027707962) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723052) (lf 115455096930378) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956871) (lf 3473761) (lf 93463454973994) (lf 9731956871)) (node (lf 63225878437907) (lf 9298167898639304491024) (lf 63225878437907) (lf 63225878437907)) (node (lf 12618104422856248672278) (lf 122607894986760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440295481) (lf 134148203511816) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268893331) (lf 10939924496) (lf 1098979471933669432) (lf 10268893331)) (node (lf 16711622839) (lf 136349911810076) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922144) (lf 105013293121556) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056887) (lf 103358119837708) (lf 1056887) (lf 1056887))) (node (node (lf 10805813397) (lf 13826023502) (lf 1099005860212736104) (lf 10805813397)) (node (lf 516151) (lf 119860189937736) (lf 516151) (lf 516151)) (node (lf 66527500755017) (lf 860288695306485802) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244301) (lf 1098959680723779604) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 1044943972181000228) (lf 4764803079)) (node (lf 1908903) (lf 1008926176385433690) (lf 1908903) (lf 1908903)) (node (lf 1843407) (lf 8265123235300205346880) (lf 1843407) (lf 1843407)) (node (lf 16846332147) (lf 115455969452114) (lf 16846332147) (lf 16846332147))) (node (node (lf 1319057) (lf 3260781) (lf 8560136024794692288562) (lf 1319057)) (node (lf 16443220147) (lf 131951596797976) (lf 16443220147) (lf 16443220147)) (node (lf 123709622509721) (lf 7248535560) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641107641) (lf 101159633616904) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 31337759285257) (lf 878297595049787416) (lf 108856617779268) (lf 31337759285257)) (node (lf 16711622809) (lf 8265105201110486532124) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 105015306240036) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 1044928579017981964) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 16107044931) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 16912449620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136905372803273) (lf 105015709040696) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424537) (lf 7305757411287486660628) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9739988966106397196292) (lf 3457353) (lf 972870989140803622) (lf 9739988966106397196292)) (node (lf 8633913991695749628042) (lf 85771570872336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 8265123242996786741326) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 134155384815724) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013756563) (lf 3424633) (lf 1044953872751984690) (lf 12013756563)) (node (lf 65424767508519) (lf 8855301930079440338968) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072629275) (lf 105015708942348) (lf 67626072629275) (lf 67626072629275)) (node (lf 8255266907) (lf 4966613000) (lf 8255266907) (lf 8255266907))) (node (node (lf 1269787) (lf 13087506460) (lf 134154915053636) (lf 1269787)) (node (lf 138001394393259) (lf 102266795671606) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852597349) (lf 14496292900) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 108856349327372) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 1008913530592428078) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 9297978763947629002798) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727060930661) (lf 1044940129527726140) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522847) (lf 972892978165727252) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 1098971775351734308) (lf 1335429)) (node (lf 1335331) (lf 963877535123947578) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 900819986669961270) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194287) (lf 134155384815684) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206980094170578948) (lf 3473751) (lf 1098997067475222566) (lf 1206980094170578948)) (node (lf 1433745) (lf 9150404794865009737744) (lf 1433745) (lf 1433745)) (node (lf 64327135158341) (lf 14965374984) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 1044916484389896200) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 3539327) (lf 8560181064089500958776) (lf 10268876933)) (node (lf 1515577) (lf 9298239960631389061144) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 12818677772) (lf 778331) (lf 778331)) (node (lf 14020102025499227619388) (lf 1099005860212703240) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 33537051025421) (lf 12482797626) (lf 134154915053642) (lf 33537051025421)) (node (lf 106115557187741) (lf 109964048269376) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577798375) (lf 1004411579695415334) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 127550597431308) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 103359059558436) (lf 4630585349)) (node (lf 56628003266567) (lf 1080977173353726030) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328513094792527882) (lf 9298239979323086733370) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974511) (lf 127550328922186) (lf 1974511) (lf 1974511))) (node (node (lf 11745222791) (lf 3162467) (lf 1098971775351947306) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 8264843990133075312664) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441748119) (lf 14965833736) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872528070710259515496) (lf 93463052107784) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12282159251) (lf 878301992559493136) (lf 118759872823356) (lf 12282159251)) (node (lf 12416639129) (lf 8264979100320919928860) (lf 12416639129) (lf 12416639129)) (node (lf 1843361) (lf 122605479215124) (lf 1843361) (lf 1843361)) (node (lf 1007727) (lf 127550328438796) (lf 1007727) (lf 1007727))) (node (node (lf 270363) (lf 1597524) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 138551887888456) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040712) (lf 1044940128319766570) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375377) (lf 9002758786880050085908) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 14496120868) (lf 11208351879)) (node (lf 32438747488267) (lf 1117015865977405536) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893181585) (lf 9150666030031676768320) (lf 13893181585) (lf 13893181585)) (node (lf 16577880243) (lf 127558315868264) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 3375473) (lf 1044932977064706098) (lf 3422724115)) (node (lf 16443187349) (lf 8264925054926368129048) (lf 16443187349) (lf 16443187349)) (node (lf 136904298930377) (lf 105013292728332) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854497302812360888) (lf 118759604289544) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598996) (lf 927848735823216664) (lf 108858899480644) (lf 10330428900450345598996)) (node (lf 33539064422427) (lf 100067235512366) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 12818350116) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 118759201587212) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 16644595832) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 138552827412566) (lf 614467) (lf 614467)) (node (lf 9150666052579048063176) (lf 1004418177973239864) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244315) (lf 846758101054357524) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205143287027277828) (lf 3342667) (lf 972878685722312742) (lf 9740205143287027277828)) (node (lf 61026049810447) (lf 9297861653864642740240) (lf 61026049810447) (lf 61026049810447)) (node (lf 63228026200147) (lf 1008926169741606996) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712114419) (lf 101158827950088) (lf 16712114419) (lf 16712114419))) (node (node (lf 1220629) (lf 3187075) (lf 9003056040948131495986) (lf 1220629)) (node (lf 65424633258007) (lf 7896107267041817853976) (lf 65424633258007) (lf 65424633258007)) (node (lf 12765696389844702937114) (lf 6375899148) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599027) (lf 7248314376) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 927848736091652124) (lf 118760543961158) (lf 3959644179)) (node (lf 138001260044443) (lf 12214501430) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 127558314950692) (lf 7315693637) (lf 7315693637)) (node (lf 17249050873) (lf 127550328700940) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830173) (lf 1135014320159031342) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 7379562416274619760686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441600868458) (lf 12818399300) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3260709) (lf 118757188796436) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 1098976173398310948) (lf 1335431)) (node (lf 417827) (lf 1135014320964337722) (lf 417827) (lf 417827)) (node (lf 1477220814650114056) (lf 1116992771199762486) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040911023) (lf 118760544919622) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 3391835) (lf 972875387455815722) (lf 1140973575)) (node (lf 1581201) (lf 7600923328666862616592) (lf 1581201) (lf 1581201)) (node (lf 1531287650685304900) (lf 14965571592) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16577880247) (lf 101158828146696) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910035) (lf 107214597963811) (lf 972892980581646392) (lf 1677910035)) (node (lf 66524816023577) (lf 105563585773596) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 105013292859412) (lf 1827035) (lf 1827035)) (node (lf 139105067245757) (lf 846758097832804364) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10478020867438799962132) (lf 12885450816) (lf 118761349546066) (lf 10478020867438799962132)) (node (lf 12953559197) (lf 119859653066816) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 118760074952742) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 846758097832935444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 1098981670956531748) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 123158389325908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556295) (lf 8265042170506912530496) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 14966161482) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3342691) (lf 891806191956049962) (lf 1187857)) (node (lf 16308953267) (lf 102264782405656) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 14965882888) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710125199416) (lf 93465736462344) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429905047) (lf 963877532305375248) (lf 972886383780216892) (lf 14429905047)) (node (lf 12953526425) (lf 8265006121918684200988) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 1044957719029415956) (lf 843877) (lf 843877)) (node (lf 909407) (lf 91264028819468) (lf 909407) (lf 909407))) (node (node (lf 221207) (lf 14630469699) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 131955220676686) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175145191) (lf 122607492431922) (lf 16175145191) (lf 16175145191)) (node (lf 3490065) (lf 828743699860488212) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1098993765584617508) (lf 13356032135)) (node (lf 10994736881380117200906) (lf 5756068777307456864272) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1974473) (lf 8265069196502723313736) (lf 1974473) (lf 1974473)) (node (lf 9224480056519836713138) (lf 134154915668084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 3482023) (lf 972886383109128242) (lf 5570256915)) (node (lf 1098981675520901268) (lf 8264961083723387158552) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1117015867454570696) (lf 6375637004) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9445854496202495295672) (lf 103358656905224) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119307817394325) (lf 981891931351760920) (lf 127550328750148) (lf 119307817394325)) (node (lf 67623924883483) (lf 113261375242286) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990891) (lf 122608834625572) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 101159633616908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 16913031292) (lf 1564827) (lf 1564827)) (node (lf 55531042054213) (lf 136354475212896) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742795) (lf 122607895412792) (lf 7315742795) (lf 7315742795)) (node (lf 3440925) (lf 1044916484390289428) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5033271307) (lf 3457359) (lf 118758396428326) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 105562780467216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026183699) (lf 8855446081551400173658) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712114405) (lf 115454223941640) (lf 16712114405) (lf 16712114405))) (node (node (lf 15944596496389) (lf 3391869) (lf 972880885953560632) (lf 15944596496389)) (node (lf 93696104730989123407855638) (lf 7896134288639582126104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843419) (lf 122608834625548) (lf 1843419) (lf 1843419)) (node (lf 16846315739) (lf 118760543928328) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 1008913529384468508) (lf 1044953874094161990) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 136351656640566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 134153237332004) (lf 6778560549) (lf 6778560549)) (node (lf 17249018097) (lf 118760543928332) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346513) (lf 927848737836482614) (lf 4362346513) (lf 4362346513)) (node (lf 127007486189767) (lf 9150485876150976970798) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211051) (lf 122609640030276) (lf 7584211051) (lf 7584211051)) (node (lf 3211559) (lf 1098959680724369428) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p37477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92e110824a84db088c136428f81120a3a24ac3dd0929123e1ee848e881f0f6c20744cb8a42132a264c5210991131e29084c6861b0edc1864311876e0c42162c225058909be111826e881b0f6c206440987b61022205c3db0815124e1ee84928987148426144c58a4213121e7c3b3079d13f628f84fc88230f6c20852d386764b4a94fc3dd253d4826290920890e30edc43852e782ae4b9645687cf91e21f3a971d023093a40c2970c7db033d3ed67da9096a5bf01041f4480d821620341f4489991662262416c8f110594b764738670a5b719c41f488e790be239a7dbc0d725513ece7d98fb6a5b31f1c47352d78b46166c36b441180be169420852d5844a1bf437b82c4816f02dc059802c87d30f4c1f452d3876e1a6c0998310a5a314543ba852aa59f1dd408092ad249a4b3283ec385257d3fbe7f7849b092e3f727f7cfef093a4592248c3dd09213ed683f849d1f693ece9678fb3093a41f2967c49b092e3ec2966c1f5070a4b2e0b9819ea593127424d9166a58f062c05681eca58b1db428c92bd08e2227444f890d120222a4449852b037212ba961c76d25834ab40fb88b5033e1f9642a87e4a57f080c95552bd82f61bcc23884f4a5771bf41bd452f8a2a14ba95cc5210a3a137a95bc6130c2215a295ac3b702660c32959c1f7256314543b6852b0d6e4abe45688ef91e223ba956c51503ee14aa954c3d30082042440683e8892319742485091a5522cba7dbcfb7212212648424e559a8e395424c8e16892303cc24852ab8a2a1dd4295924107894aa65d2838517250df61da837ca54f07440ed81629027178403e854b04ba22fc4238812a54b07640f38162a54703a424952a18a421474271529f8a3e1484246529d8b46167c3af42b5843e0ad294dc4991de54a661028162a52f0f740748490a52b1bf41be52398ef248e2949c77d079d4a461ee8490a51f162402785b900ea4a3646387a7914e1e9a945c20b02d547be1d9820d07420f3a40ad1ef10294a26050827ea50f164432282f50a9608fc3cf88be86ff0ed41bf5285876a1bf41bf5283a4ee49f2940c5710b7149fe30f861b0ad10f961e983e4a4fb087403e825ea2ff45fc8b5841922a549ee8de842aa2ff106c20b917e9e4b3d8c0a78f24a4f3106c2b883e8a4ef47a43d552758e9a1d0c36e52738eca1c5a938c135098d49be01e926aa4db0874043825ea4d715dc1f5485f914e217a934c1d103b605aa905c0d9007e126c905920102111f1e45387c68c7318e431a875e901b21843e4c8470f911ef61d9878704260f3a347c2010ee2145430283b101420d4445488af121a237c3f3881512161ef446e926704fe031c064862f0c6209542c5804d00fa00c42f0856d04be204440688a711d61e6445d88010022152c11f81270d1e073c3a0816f0dc20dfa933c6050762028413e526591fe240446c52638ed20f0a296c5150ee214b2930c5750e2617e292fc5790bc2087403e922504ba47a43f8525da48a1ddc3af525b87b6148c2908410a4b3021c12e482191ee20820b6c16d0afa15e48ba416da09215d4825416982d2074c0b6525781e6125217fc3af05fd49563d18858a47f0eac91f5253806e0f9a928c90d1029493e28a852d033a493645587dd92021f72925c20d249304d40b552478ee2145430184430c6247bc43c52458df21bdc2b452438c0a18c2920c851116322cc458523f84060f1a91ec133041a0ccc0b5523b8de605ec1b052398c221d7a91bc51f076a1c1c3af52278a96489c2fc422d8ae608b291ac59300aa0fe2919c22b246301cc917c7f30f4723e43d146df809e050c03a46db8dbe1d1436d522d8a8248ae46687f4a453218c42b5227919223dc45b4229843208a2912c219007608ba911c5df0be948862f085f4a43f1c4c2a0521d87ce486e2fc921990b6233647588cca4231c4c3394809a42220223cdc85f0f36485e3fc822a8f2f1e5c472867290e31a9409f83108f1b21c43c692158fe208aa909c871242323dc42b520f8af6010424e83eaa41b126c06c810aa41715f411752098d4a04fc263520783ee48160e7852b0fce24344545203819223fc48087b8a4031fdc3e2c8d50f8947fe04b91fd90e223dc3d551fb8d821b243af51f9824a1a2c0ac91f78d7a17ee3e988b311e517de36286d10ebd15062fd85410bed47ae2ef85f881cb1c141bd40e381ca038c0f647fd8b7247ac3fe51f58a461884225480782660cb40b1479f8f3e201a8f9c80510cb229c43251d9a3b220228f8c7410c62242c8f7c90d11ad47b647b887090c71e3443151eb91ee23028f4c8f71011478e2f091e2800f001c00185e104b9479e09a81ec91131e5c44448c38b120fda3c8c7911185209e3cb8826a3cb21cc4758886a3c723242fc51e1806e00d48efc0311e6147762fc91db90e2476647b88c8a3af1d9431847ff91f21ffa43ac79b10e947563ff88f91015474e3b586b8a3a323dc3fe4825904a473e475880ca39b032c8e5c8af2393237c3de51c7827204f401651c5827604dc01651c3826204bc01651c1814203228dfc83b121a23f21e2c3ab07890a3e110828f04cd46f6207844d082146ee3a4874707b6112a8dcc41508363bfa115c219045546de3a5874303060df28dac05700b607b28d9d1b3236a00c401a8f1aa36b46cc743803b1ce146ce0198039007e39ca8d8c2030785) (ReplayFast.packedGroup 6 0x4eb60ba84f4a6df110c220858926de10e29d5c17706c14ea612f804d274f1e6440853a58b724e8e3c88858a6ef0ed49bb53a18f9e4e7e42683c6a73b1684207415b83ee04040ad92aca73722544565399820206729cbc89f11554e5619987bca7271f8c42853918146031a9c7d34b07d11e56090811f056a209c3ca536382e64d8a9c6c17f030200b29b1c38926c54e2e0918158a713194494b5387a3921fa29c2c231062521ee44f887aa7070d243de5381840214ba0add2e502b54dfe2fc937d8f6a234a9bdc69d0ebd4de63078440a6ef1c041be86578cae1d7a9bac60f04f94dce2dc93718f221fca9b7c8750fd54db601e8096a6d71c141bf53698f164852993c38b264d1a460f9923307121a429b3c0a1018d4d961c5933ea6c71ba41b151e78a42479a9b0c769078a1c649afc8d5109521be43788aea6bb044c086802ca6b7220445e5359912a12c29abc4cf24914d5603680c8a6a71e443d652f5a5ea18ba9a8c20100da4d3e29792e502b1232e3c888caa69b1f3c3dd534b8ff621829a4c06d01964d1e8e5852ea68b49443db534383c6058a9a0c0ab08854cfe0fa92aaa67b1c1c27e533b8202055a99cc3ef266f1a4c09684b08d231ba40b983ad0ece07dc28a88a9115620ec3ee88d506c60d840cf81a10e321c5c908807d0bc2190c06b85f5119247a441087ef04ba0ad4348860d11714cd60998310a60f180c98353338146110c20c8630a6630f1498980c68fcb1f94484532f82f61bcc1b15315a4a220ec98a827ca65b04cc189532b84d60e02994c12502b14c9e3b483c4a64b180c22053238b4a103a990c579263f4ba498ed22b0bf14c6e928827c8c6704040cf462d8c661cc4316531983ea4c5e3b983c4a62b1cdc1b153138f7e2142988c851261f22c4297530d8eea0f12985c8b110394c2600d826ca60f028c2205305a3920322981c8dd0c614c060d0924d0a5d4bfe30183ef08854bf642988e2a5f71f4c42852f982ea1b9c97bc47109e94bd629792f39162238292cd25901914bc643c87b6a5df183c13f52ed8192496431852dba3921f82444c88910b94b1e37384f4a58b078c0b552bd8a5e1c64947c8d511554a269759287a396032293cc85f0fd549ae45c88a8a39b47349755263839e22f292cc7c111c5494e2bd92daa49f0ff4264523981460322919c7670a5d210e42188b4a43b09541b152118e2e15d438c468f876a1a3a1f3c56d07cd204e10e8812a40f1454903520b87a648728dec68b258946c610d9286922f1064947491583ee493a489c035246514ae3b6852a922315f4908490f8a3e4b1a486c5172579242e01b927892031be491c48ff87624a2247cc3ab24c523de10c920a91e30f4c93548eb87a6494a46fc5e524b1230e1ea88c2845b086411642b1843e0ac2113c219044d0f1e1d583c684fb0ec413e425b843a096a12fc21d04bd097610e825c88770f5c21d48b383fe47021f9c3d507e50fe61ea83f886030ebc180423f843608fa11ec21b047908ee10d823a84ff0ec413f4279876209e221bc3d7086d0c0e1d7830285fb0ebc17e42fb875e0bea140c3b1050109ee1d8827a8573087c15c42b7843e0ada159c21f0565229e1d591b087870eac1e143c187560f021dfc3ab077d228e1ed91bc90ab0f4c1f343e387a60f8a1f5c3d307d5120e1ec848287eb0f541fa43f787aa0fda1fdc3d507f512061ec8480890f0f6424344f38a2e13ca27bc51709ed110628d844089e3145c27847e790aa1f9a429c85510a5210e42a884290632154418481f90aa207a3eac8550fa91f0642a87c0839f22cc0e747e391661f8a440c8b31101211e45988a28f7f22cc3df47d391661f4a008c84700211fee42387fa8f6b211c3da47a9908e1ea2414c84710511e6645387988f67229c3d948dd91be237243fc8df10fd21be46f886e9037237c40d488f91e2223a44ac8f1112921b6478886c91ab240447f489f9202227a446c901111920f6480883c9173243445c47d7921a1f5a44ec90d11392246486889090f3243443c483b921a20ea415c90d10551e7646a879c91cb2354472484591aa211241bc8d5106d1bd647586f482fb23ac0be487391d621ca3d7c8eb0f5d20d647c88348fdf23dc3f7478b91ee1e2a442c8f711091d06489874091f7245c3a048bf921e1d0245ec9150e8122ee48887409173242c3a046f591f61bd22a5c8bb0a9522de45c854a8fdf22dc2a547ed917e152a3f5c8bd0a95073e3f681ce8fd31fac0e747e78fde073a3ecc7e9039d1f5e3f381ce82fb1f5c0be479d8fb205f2008c79d00211e663cc80108f2b1e5400847938f2600423c7c78f00211e2e3c58010845f08642ba822e86cb0eb41b24361875a0d821b1c3ad06c513d628b84f48957146425544af8a3212ba256c519095912c628c84b08887146c221443587ae10d221cc3d7087110ce1eb8432890b0f6424245278a2a149a294c5150a514b4610192d0a5770ed495d529387664a4a938c52124e14a561da9294a5470f7495151ef867e47ba975c2010a5948fe3ba923ea4db179493652578cba495a907c3d3241d4ba62bc9224a4770eb491d523587aa48d2072c3b501c90a4e1dc82928897148c22542678446099a135c22304d509a61118268861f0edc1874313876e0c4a18ac3b7062912361ee848c87030ed41c0437b876a0dea1bcc3b506f1)) (q (ReplayFast.packedGroup 6 0x24aa20c4190ff2217c47553d790c21fec1165373806a08b2987c24f0a8517962f284369b534c3c4174da590564f5a6d1c57326e608b26cfc51b0156073a531ca63063629926cdc7990ff136661db83b91b2b169402f824a9b2300fc0a794409b1f155c00d824a8f37010c2bf879b07d535263fd822a99c717d4355c8d30ff608a22a1c5430d5635246c88da519c636642bf804328924ba403f87f10ff21fd48f687b3119a10e404b85f902ea07d41c593271b174e4c0cf4d8780fe36163fc87b3012d307e08a84e897e34e3c11543f38b120fca2a1cbf10a8636a424e8d908a87307ca358d49007e1aac6c287f10ff220843e381071b160b541658d8f1b0e0e141c582b70a8651b26c5cbf101ee364424c8d9b28d20b6c394947104a5328604385e50871307e60f8d9e991701fc04b4c1f983e322c1288da29917050c60f86cf1a9250843f888631942322c5f88d8b1b3612646c84d8b8ca2365434184e30a021232645cbf10b02368c6c884991b36365429884e2983f362c0a78ca0981314c42704bf1a8d6352401f86ab076e36143f887f90fee20843e388e502160424a3094591b522fc46c7872905aa362c18c831f183e19fca274bf1a8c651ac6c287f110421fdc4728d49007e1fe43e3810b02125184a2c8da91b4a51243fa88cd0d56322c1da83a907720e141c585f30ee630246c582cb1b0e0ac4324864502460c044168bf10c0a22ea604d46b1b0a352401f87f90f8e042435583b5076e0c646045463a8d636143f888210fee23946a4803f0ff21f1c085810928c251646d48da528921fd446686ab28c6363c1c585f8a8c71aac16a82cf1b16361c18c82b4a8b31aac0fa94630ce619c41c58769063e363c1e18d8b109a0b1c4168d8727fe0ad2a27cca11a9200fca358d850ff21f1c084810b0fe22084355814f1b16367c16a82cb0d9e363c6c38683070a18fc15b4d85a8423522355cce31a9251646d185730d5600fc11587f90f661fd4466944f1b1e51946c283b507662e0c1dc8b5b04b236941da83b30bf2515ca255465a89e363c6a494591b4615cc355803f04561fd446687f90f660ed41dc83b304d2099c6d285d900f2025c2fc945783225192a27c6ab01ee075c0ef83b30706338c0da819b163d34961a18ae2980f0e245c146ab9a9251646d1857319160ed41d483b907663494a3a831705a60b5c1648d8f1b52361c1a182290fee2114a3b86ab0d62301c1aa83531b0a2d6c1348ce31b4a1764a279456980f0ed41db83b3180e2b8c1c693ff024607c43e9c82f0fa6055aa3bd475068a0ecc5d2547584a65166a2c94619a9215e46d25459a8b25184a365473874a2c7aa36cd49007e08ac3fa88cd1b4a51242fc54618e125184a2c946d1b523644a38c5810932367c6cd86cd28df1944341546d9a92516401f822b0ff2217c9078d90a8c7190ca318d86a8d7036406b8d9b1b0e51a61da83b728cf03cc32e82c4a8cb1c241d35463876a0edc31f8641058a03cc6cd545f8a6213a2a2ccd251b4a3524a2c82d91b5215f4a31945f19c5518e1da83b30e1206cc1d3546187662e6aa2fd449263e3522a2ec8cd0bf1516e1139443a886024a412c003000a097c41282b6a8b332841da83b319c62e0c6a480351b1e515405f8da51a9215e497494490ff21fd43d988cd01320e242fc54579a92315e97487f5119a15e42fa4c1398ae0c74609545587720ecca29c63b054d514646b8630a89f181413d881f11f551365d2831916fd4b6608492d90ce1512e03e8096a893177c6cc544786a651162f0927ca8871ebc3fa5441821248041164d95894e12cc6ca943f88321624a1ec04f07f150ee01f9439821248041155437882a1624940543587720ecc153543389664a5aa18c4b3084e50be2cc840ea85b08ac33888e50fed50ae32892a2a85318143175427875a1ba445c542590562122998c77303fe4cc2a11c85311f5195e32d86568e331ba438c5421807e089aa0fc68b0d6d4de60559378a78b080405193c50a5d50760518897112221fc45484430e624e02a0dc075283348bc11543e5809a00dc03a925507c9505e0fe81570f9e22b4297528f8ece4a3aa0ac7810db1504e05680af00594c4e98983c6a82305cca07c6e906c150363ba9380a72308049c8540b8d2604b41805409824a1a2c25754078ff61fb2a02c2a90cc20b8aa01d1c5005a0af418854018c0618ba3f0c8dd0fc14fce18e93f2a7ff0c7409193fd8d1a0c029fdc13f09954fe60fe8158a7ef1a2c35c53f5824604945bc53f382464d3a0bfc17f036903c607880ed03d94fc60b98362a69f1db40fe934ea7df0cfc0b153ed83060e6c0da53eb8dce49ca9f4c3b5030607b29f3c18306fd4e2e036938aa7cb082419e9292a7c7090414953e18bae094a9efc14103d94f7641e884aa7b74e9442a530d84064c329ecc1ff24ce1dcc92893d790920f1a9ead1cb018d4f4e9c380c6a7a308049a3d3470191481628a812524094f3e026823ea79b01b40ac53cb8bd209b29e4c1f724654ece9d9819ea78f04dc18653c588824f0e43f88aea78304fc26453bf826a1322947c52f251e1c5a9dec2ff106223ea95ec76725794d669ac887ca77704b43499262a77304cc0b152f1a5e203229dbc6e90dce30ca96dc0c925b6067a9dac7e503414ece3f18840a76308c447f53af8fca1c5a927c135249d) (q (ReplayFast.packedGroup 6 0x138aa68c07f0125533e1ec80df00f61e2aa66c58b009a08f2a65c07f298d53262c48419009e0fdaa63c5df086d531637e872aa987162c9e754c18b1210642dc51f9a3f208aa3e4c7c9021152fe3a68745297b1a0439553fb8d4a4fea8eec07f0bbe477421b5457807600d473d479d81c20adc3ce822a99af335c675520d845608fc8fcc7ff0fe5335e16b80430afe08ac3f888211a0247b48e8854319de0ba48fc82b50a92151c31f864b047e34140048cd6a3f3150c007800b01c208fc68285450ca2335e95184eb087132163b783c329761ae20ccc19919e91e7641087f08333066466e80830a86010c2bf8ceb19ae035c3ce8c8519dd1e763ce849d23f11e763ce91f985aa346a3cec08319d6035c2bf80430c861e741154d25a64e33a63eb8848990b0ba411587f123a2208415a8547047e01346494bf58bc22cd698e822a96671144153479d876a0ecc3fc87f70f8e239408594570ce51c462bf920c8be715fc8fc419999e6337404181d703be33d46758cd7036a010c2bf822b0fe21fe43fb87f50ff61f1c42f88cd05b60b8c2f98d171042035c15b863f0a920ac48f483d3190a150c10d83b5077206646748d0123d621542fa87091a161b3c341854f0b0209bc68880790b6a1e2c1198bf48be7035c1e983b707720ecc1a98ce91a021c4468b91eb070e2ccc2f98b348e2334041c491eb1a2d17ce15683918a86086c1da83b9046a08cc3f6878b0bb201e4137432585d20c920ccc845062e035c2a183a906a617840cc82b70562096c12f87110e1a1914179827504e6021445e8d25039e07c43ce419981ae150c1d483530bc2096c12f82b7071e0e4415885f304ea09cc04286450c921dcc0cc82f324c51e761a98845071a07ec3b483c710a221240e788b901ba0214373879c9a4b0ed41d9810707163492a5dc85311e9233e47288ce90530adc41487eca973104ca2f54b78ede1ae447a94b590a60f1aa59c76f078d52c61c58b94a9470ed41d983a6a943153c2af8682a93b17842fc479f8f3e21826a4c54705691f0e3c587c2999310942eb4c0f86362e02241c14f08364aa2041ccdd010615fc2bc8e0e810751a46a484830086341466b80d90932020c68d82cb19de08ac3fc87c70212053c6494083890635246648cd728d2341424c80d9190a010c320822b01061fe43fb87c711ca303a906c8610ff647e6021822a9c0f0fac90c85f4981f042433883b707660c7418f8c0e8907352466494691c0e32346fe8d2f007e5154a50949d010708ac320849b01b20f642a1821b07521fc43fc87f7110a1f1c4728483090a483408486710ce61a2c09286e702ea07c43b186bd23f223cc0268847039e1e2c04184f6a93b02fc01f949d0a85528605f803f0a8638541658dcf293b08ac3fc87a71966526e026814f00dd35266648d4919e9519611a82590fdd352602194651a9223a2a32c04328ee154431f855905a251a46888d051a36125c338822b0d521fe442f946507d14c3e9878542a8cb104ca27c63b0bad37060268074999351a415485430b1633d40218dc105a251dc31f82c9045a1fc43fb91d111ca513c026841b047e332411e544f9982334ca3284970ce137066e08cd6a61f08c41294dc199ea010c11687f910be0f4ca348d050932242c6494d9989320faa664c7f30f221fe43d3807300ea16e405081f902460c7434680c705fe20b43dd4543a93a33242b9944f006a150c11687f910be526c67a45438a865274a278035199215cc6fb841b27ae23aa2a1d49d289e00d49878cc90ae6150c6cc807f29423704a208dbca9430f5ca4e944f006a33242b982190a863664a34822d0fe21fe4431885f293637c4a5194a11c1e37f42c483f90f16177c23e87eea95f17d46a488d2a61f4c3ca4e8cc90ae608642a18d990752513c11587f10ff21fcc43187a710be1e44a4d8c8d1be233d4a5194a107aa1624a35948d07f201cc2dc81f9024a1e2c06080dd01c21f9c44d9408a89f4c3ca4e8cc90ae608ac987949d199215cc2a18d990ff2217c659944f10a94c3ea4e8035008632ca664d30f19923982a56c07f086d526ea4e803529353326987949d199200d42bc94ad0ff2217c703949ba9362152a56d49d0af252ae01a822a9c6b177c71a549da93a32740188cdc904b0d4c41254a9a95200dc0188cf4a95332cc01e8c92a94f16242db549da93a355aa52c09726fa47aaa51ccb3009e37c2a50ccb3083237c2a4fc8110f66512aa4ed30f1ae615c42a18d99289e215442c879110c21ea442b8863076e0ecc1268d5d193a354c0278589286e51ac1fc94870d52050c18f84a71ada302c22e84e2a9374c3c2a18d990836105c71154998ca24a42a4bc31914f54d2e115934b10a95256605831d1881524e36685d6a923035c06c8d4f28d2359aa47d25507d1523603f8df6a91700dc1f4925500e5522643287eaa90f00dc43088590f521e4403a831d250120264048854a90b0c7418f8b70a9070ed41db83b91b1f09a46c78266a90352042b985711aad5206703857f1ae551fe41687d8a8fb21fc44b547b85ca51dc16e547981c21e2aa3bc3b5076e51d607382c4a8e304949fb946d8bf6055a7dbc49d1f6d51860219461045551ae0278074a8cb334c35a8caca8c700fc0a7941aa8c31fcc3c89436a88351041155459809e053c03a544f882a106c65c544980fa) (ReplayFast.packedGroup 6 0x16be24180410a7e16bc1f488610ff633a269bc0d7056916be2c4858b083632ea241c5890b163684241853f0b52336c69b94ed1cca010c6ce8dab092e2fc429f85470b5e50b26e1d4eb1b39362601f8108890716242c584831b41323e6e184111b11120e2c585891b1a14fc6478cff19764b6c6ce94fb01b212642414d9d8a42148c6ce84111c394b6e96d8c8f0b520b4466d52db8b1616242d492db19cd4d2e24b8e1ca5b71d243ab85a90dae473628e852101ee4a942714ce9845634da652c51d0a421382647d2db2a26323c01f8d36991f34dc96d95130b1616246c6853f0b0a1484291822b0ff21e9c6478411194a053c8e64c8f8b1616246c6853f04561fcc3c887f7106e1fe43d387c70fe2208496d92a52a26151c28e85210a26323c6e180d7056e0ad41758cbb029e041c95084e102e61aa420985bd064e01dca318773070a07d404f8ce907894b6e2c585890b5203dc673c0a919cd473629085230812496c209804700e932ee2908523197610446524e6f8dae138a6c6c5210a4637542088d8c99cf14842918ce69cd347443d04d378a42148c69b4e658d9e5442728c7a910cd38fe01a804d2835336e0548cda9c57010c42a4ddf80864d2a6d3cd4b07c5359610091cc9a974e8c9404d47809a244a69cc51d0a3e351a668c1f325b532fe8f694ca815302a466887510ada34e465f807f0bbe369c6b28d5b1a96327a6d3c51d0a3e1fe43fa87b31b4d35963a88cd11a7215b41154cbf9a721d44668856d1aca08ac3a88cbf0ff2217c2b68dfb1b97106c4754da7919a025c2fc8d7d832254126a5c751015233442ef807f1a7215b428e851f083623ac90588610e121ed46a3c09703221442668ce3f00fe0f5ca768e510ea2351c1648d7d1b96086401d8e6501c21fc43c5824d19a201346d34d47a9da39443a885210a46377c6a382d11afa372c10c803b1cca038432587f10f16208415a82e91b4e1044715804f19a1351e6ef94ed1ca21d443a4851d0eae147c73786d70ade190435a8d7d1cca1fdc472866f0e12144408a92a11cb9351620d94869197232c2db4d39807600f46ad4d378b161624699cd4b0822357a693c203190f1dd4304c3c724824b42054cd370c1202a2358d38701911826698803d0ea215c420a88551a8a01fc42d88cd0a3a147c30481910a221c248f546099a6200f43a88571082a39a442a40a9815234c223fc78b08fe1fba054cd370c12148c2908d330822349c10d83d70ea2544c2b8803d0d62215442f8d450bbe1fac31f929f1a7211dc69b86090a46148469984111a4e086c3a89513007a15c41f5885f07ae1fac37580a90d63106c64d40a98a46148469984111a4e086ca89803d0ae20fac42f83d70fd6215c8f6807f086e21643c885b70a46148469984111a4e544c64385130c4e18a442c879110ae47442dc8687117a220422180a9015608f2304cd310ea2326c01e85710a46148469984111a4e086c03f83d72a26321c289804d08361ac442a8d4710ae2164a7591d123da1e2c3c88d39047e10e409380e10b7216dca4385e30ed61822358c56f009a00c403f841b10aa215c42c91d123da1e4411f823d087210d42dc85b70d1a02ac30285e30d624d6e9ad8442aa271484291858b0b12349c2088d32a5bb1d2428e85210eae4ae496e84e0aa230584950550381464f42a7dc5210a46162c2c494db9b2610446fa52f5998e013c2c484150ae2147429194db017e522a6d0c5210a4636842088e209b5714842918dab082238b296ec1610dad486e3b892f4a3ff4bcc3174e658ae6489272bc35324d9382e35b8d7791de22ea3a8ce0b1aee15fc02187512695392e02a859307ed1d463a881430a3a148420984e11cad38e695786bc9a7f4b741f54d15912a1f62533d21311e11d467328e391c16177c533851d0a3e345403f803d0ea214440c8921b29f634fca768e4b08e247fc21c521b8a3a147c3a885110322382c68a803d1c7201fc73288f11cd321843da80968ea3382c68a803d1c7239942bb85df0e121d443948e692a06486c4785503893a125ca818d3e8ea31c24705803d1c7201fc73285770bbe299c3a887490e5653ac2fc8e4b119223448f6885f087211c4478550f8f2e2172a86c3c9074d1f263e48860aa172184a84c7fb25d1541e3948510aa0b1c242885503a9da392aa80c3a50e5533fe290851f19fd4dd61888313057e2c1e124856895ff02ac9ba4a678a3a148472b950109c2117c290851d160e148c57f8b090c061184a7b8a66aa03382ca8094fb1a7e53b472584971cd2395c28e851f1c72345473285df007a15dc08a95030a224ae438484132415540e28e851f022a19f428855018a422f12a7fc1f729fb53d429754fb893a126473494eb1c9553e698183c6a9ef1dc497594f5a5e618c2a79c7af0f254c0e981884ea9e302fc236535fa6be1c5aa77d41900ed53b6290851f29d153ae328929ea9d303a42474cff87ba495a673ccff0822339aa73c68b024a1dbc18f83c7109a1f3c44a88ef02b212c420c86bca9cb1c1c0c6837e95c70e2c1c48ae29c0f15dc70346498c921ba415b532380be4c8aa71c5150cd614ac95786b8a9c30e7494a54df8efe1b72a6ec3370625536e2b8846d0c4a0f8ca6cd3a30b6d535e0789290a77b015411e4609847a08fc304868d277953562cc840ca42f1ecc90b54d38286)))) (q (q (ReplayFast.packedGroup 6 0xe2ca8e47d582460fbc34984b1112e226c43f87d525fe06ec0ac5573824a55caabcc2bb29c155de15d94e103b60c52abac12305fd1e3e3d1878e9b531db46d4557387de1a2c2584da983fa36a2ab8c12302ad55be3b88526860320b4180517f838e110a6d4cda927fd3c0e8bf8f02aadb106c20c9040aad716246d1556980860faaab3c0e302815596346831d0d7953be01a94eeaac703bc0f655618e1622e2aafcb5b063e2aea1fdc59307f555760c681850925556e8fc93bca46300d49b98419009e48c2aacc13f0625461626686dc9e2b3c548b884172309001e46488d323d21fec003822aa77b164c9de555781e2124a90bc03b242e5122aaac03b242e000aaa9cf1122da105c8c05551a106105c84441a586ce0b820d1c1a3036e0692a5ec74f0e8e52f2aa7c1bf033d553641682feaa9712743cd554989fa1442aa3c367074d55168968edb0836443a71cc76d1c7149560c6838080ef495403b51f78d1a47dc9c5552f809a54528dcc76f03f654ba787c68d28213c0e78791b91de51e4e7818f17082a3be20bec17d0f25550e02e84bb081d5506346812324c554fe3b6953d83fa14baa96d0232a5a3a7a1fcc79f07f154ee3d3881090cb20144329234aa73111402f840caa6f133c9df55359d52411420b904caa67105ca8a5531976a0c7c5cb552fa7fe50941e1552d882e4092a95c31b157954a63a387550cfe172c36b552790de14baa6ec76b29b9549647688f51056214c18081b90785548e1b6826ca62307ec988552187de12c2a8fc4190836455aa8ed2d12482229a988c7752622229aa8dc04f2a291bd6379926a8a971bd42a54e399c7214baa8cc2410625545e12093a281331ebc40040958d1a1af2001c09900060252a8ac03700e6544e92a88eaa9f74abc29754e380f2024a6bbcd770d795376346862b0d7a536e47788daa9b3217c6e554d78522188aa47c0d7056d521ea6c8854a8e71e7c42a54618bbe482a254c0d70951516647686b8a8af022c135544194de29f41c48a90a87300741624d8d806a3632671c57919c51e76325879ca83353aca6b520583fa48129a4c1f92691482e2bb920a99af020c66b4d9980823662a08c76329c54fde2b89460a71707e49c54ce78402339a1fcc57107f14fbe01e83eaa3d715dc8f553e5874251ca6cfc3b11b3d4f0610693eea6cf07fc9b34e2b84024aaa295c5150a55364e2bf8e2a827704ec6c953a3826653729c3c04328ad4d5e1c49410a6670e7c9f2532783ea4c9a97ac20f26ad49be1e9926e92170f4c48548df843a237a453c775114d47be3be91ee9b9715c46e552db80fa4a7e2f0825ca4b71a949e04e6f8b2a165c3af42ff8d1a0bfa72ac52f2786110a721c55b0aa6175a6fac05d081536ae28384929b4316742064d9d8eba1d54290813d0992365e02c81ec9b27091c1894d918b1608f26c6d41900dd335e66b8cf49a7307ec0ab495d84420f6c2d2924492b7256c4ae85689a6707d40ff81fb14bd342630180a310a2213c3df888111ba4ccc0644ce98c3215a2673c0a127aa4baa644c0a30c06110a5f8c6fd05760e741be81db0619221610483ce8dbf180ca7b4647868e059a2dbc90d272e14a2289c31b06322c42276c76d27ed12a632182b487f3105496f40d18b520fe406880a91a1d034625483f9092a0fb42d4842b01a20fe497a849489530fe4702448581b250ea1fcc3f91c260fe46ad8573090a00fc11587f5119a1fe43d98dfb0bbe33e403f85f90e1234e2242c5a9086302a467c43f987f210c424a85710b5200dc24280a928823382242c037092a10542b880d1291e5162218c495082a15c42d48c97193e02a401c843087f3125420a85710b520fe4021848519e210c4054448587f2010c24a84150ae216a47328cdb086303445f843f999c2125420a84830ae216a4054803901a20fa442c87910b7216dc3b588610f52215c44288630862036433085131912327c02794c928d60fe4a458603028a052c25493f7014623b447a87e7117213b43238484886353ac68485a9015200e424a84150ae203441f488610ff600e41158d6a81a30344699803f0ae6125428e8521086232dc20c822b1c0a1fe467487a70d9e534ca354431a9d600fc2b9851d0a42126420a8e491986339c11586cf0ff2138c3d386de81a334cc01f84950906148428f8d8d1c2e126c6ff848f253e034431f8dfb086232da6c6cd33007e03dc24a84830a42147c24e8e55091e4a7c068863f1c863354218c57304320f54027822b0fe2218c3c587ef08625322699cd331ab612746c14d339a6653ac6b54ce79bae03dc66192a519cd34ce24c8d5a99d333a42b68e1299d332dc01980f7254a374c673d2a1029e1aa448b4cbb806651622d7c7490a3a14843ab92a51cdd125624a85210a4634ca24ac4950b52339a24ac5210a4612542d78d9d0932536a2d7c5210a3e53ac247929f1b5600742ac849d24b637d224ac4951b4232ec6c88ce9049a363224ac0d901ae12546ce865d0b5d33a66cb83db197600d42b9822b0fee23943fc885f0a3a14846c894391b1a050c6c9841309ce1aa43678dab19d219c26c9c3e91b25495e20984de9b8715cc6c8800b28c51256290851f01a2036424a8d9c99d3148428f86410c86367492b85ae991f00fc11545af8a42148c6474483a9f616242c584830b5e127424c8dc31b55) (ReplayFast.packedGroup 6 0x59f6232846109d1351eb38967d26fe41b46a3900eacfb3cfc6a38f30acf715fc90b50bfa17e41448c4857d242d59e67c18f391f323de4027857d2a2959de16d872905c14dfe2f0807d26fe024ab3ac57702d959ce775914d207a44ec9ebc03727ae372ab38c577006e23acb138861009e01343fd822b200959be18d8d26acdb1a042c15665acca2e5aa01c5e70c452ade55b9402acd7513456054fd8ee253f2981c77326064c62b34c42904a5599e2699248accb2c841c28b84acc7137c934559d8eba479c27d959cacc3058c0b4813509bd303618e8c0caa575134a958ad0ac630e741bf4c3182ea05cc61855bd83f60c7cb145403a80658c29bad375165953d629685b529e92b7e2da863094171d542ce95bd2c65144e2898a0b063e2b7aaabc75d0eb6555a4b2d531158525564aa8964ac5f013cb17552f8afe54bab14c773078d377e3459628944715fc6ef495594460c7c4aa42fd8d1a0bf2035c06b02b1597eab792f3a5e618b2b2ec7470eaa0d14b22565b882e3e02b2cc22104a54e660f89398987330e459556458cfa1b5aaf2c67d0db1558e97e9316a6eb0e145c84c39870a2e3a61ac32b2bca4dd2583c32b2bca04fcaac95af160d30963b9862e96a30f6c2154ab7a80607ec0fa8ab6966f2d441c3838b166d2d4661a838516a12d56ab182c490874f2442193629417144c61249659416259259dcb55070e0e2c59d4b5596aa0e1461c54fb8eaa5912276c76d29f613b2552ca711549595e20b8f74acab076c0f1808d23852a66335928e94e7015411f4a7194e229cc1c48a9894e30e1c1c58a70aca7133c0b3565183f607c45394c298dce30a2b27c2030a5d593646a8714a49f134c927561381e6124a551cedd082e444254bc11525312a4e07b82e094db0aecb09837c87f701541fd4a6394da298c18f831d152529b65518a6d06322a5ab25c7671ca959261008e38ac8f101c0305645888a54dab21c7e303452a563458a94ac83177c913563f83a60c4aacec74f0eaa5672b1ed3710451288e4aa831b12a1282e51183191415558e3ae875b01d6558aa93d527084131462ae85630c4530ae59f8c2b0712315217dc12305f5309e3b6876f18a102be057806095c32b8418d8aee9827309c609551ba252442c88a8ed70aee546ab1dcea91e223bcc2bc8ddeac73013c0269086a807080c0fb81fd156904ee09d9402ac6f452489b841b1dcd58d62c095daac671674204562b8a9a58aa616c01f0036004c12391c500c12d0662c8b41071230b2632c05f1b412bee57d831f18c9318618f8c60983304940918c18ac632bb40f88b3eac5f15c4a8a562d8eba1d3c3ad87471cde576cb15c54f0c4558a63468c20986705d40b98c32ac4f15dca8a56258852576ab11c059081945fe34583ef22fe12c2b10c5e704d5587e04581ecac3b4bccab753bf89a64efab0dc499121556ae8e195ab005958661a192f4abc31a2caf05617825a581ab0ac2bb29c2584e0ed8310ac23106c740560f8046046ab01c31d2c05583618f95f0ac17006c2065609823a0c5237ac5150dea4ab2b03c175240d58162f38268ac071d8c0f8810128db19aca36533b83e24cea4fdc101258525564aa831d13f5580617f882f116214aaaffc1f900da107aafec9a9134a15a2afdc88110a1107e1f78125268221f43e7886d112a055420f8499095954e62ce9538abf30fbc29793c3268157de00f840cabeb0d0c0b455ab821e058aa5dc32d2b551226244865e91f307d41c588f929765752af9c0a116bd553e2ac855f0c450f0e0f8954f078557c608081fb071623e4aa7c84d10a21f3c3f1954ea8db048c346946cabdf0f741ed93fb1375515e1bd945706f95536aa687d8abdb108c26555eb899a496aaf4c1fd2821579e0c1839b05760df2af2c221044a0c3aaf1c1f10a5e22b445587cf0fba553eaa78156aa031d3c3a39500abc3509c37483892bbf23f438b48bf8a324be4373889f117d4ece9ab838902e64ecaaeec5311f89576e2ca85d699d3187467455d985860df2aebcb2d07162f92aeac7630cd61ae2ae9c1010a5257469728154ab9f0c645c055cd8eba1d6c071811aab970d1433b9414ab9306341d345fb8bf634e2ae0c32b04825702ae3c5b5012957161ee83db13764fec4c855c3869e1d1c3aa85d509ba1b72945c135069e135494555c1857e0c3aadfc7470eaa0d1433b86d6ab7b131c261813d081956ee5cb831916e556e61ee83db09855136a42944cab6f08941ee865d0ad156d62ea86dcab67012403955b1929225342b449d793a6275c2b449c9938a27242b455af857e0c42ad6c88125fd025618d8094ab570afc99a55a983fa040497392aca6b31bcc0bd84f4a09f413c20b90468d7f028c9ac46bb8d7e1cbc35d55a7826a135426455a5870e1ba4ad1c66b0e2d56860fb8a72ab3f4a4427e559d89fa076c265558f83fa048cac7559b81564d660969358ab331b9c0ba95978e2e1f940cf5311863e4c429acc3ef0d264d62acac38b165554a61a29528ab270cacac654f3a9e6025aa36d46d0d710d9e1b38268ab23008c00e80bcab1f4b9c294558d857621c2ac5c13f0629562609684aeab0f2f7c18e8b7a9ca3013ca1f8e5100e556163458bd0a9bb16d4a6e55838e8e1d541a586d6ab0321949de5359a6b2110aabfc471095d309e18f8319184d55f618d8be2aaf7)) (q (ReplayFast.packedGroup 6 0x65c9b356d180be5b42b67c6990dad46d68da824aaadb42b485984191d6d413eb67956d209d5b462d2840cad9f3aac75184151d495b3635084c8a7970dbc9e5542d8afa50b232ac6590caa1d7a8dfc7630dd24d8c8df8716ad97193c326875ead931b9c38a52ef8222046405b4ddb81564bba6eccddb1bb207b2b63c8b1270118263b98608ad8b1a5c34a8568ad870f1c0e3884d0f9e4f32b60c1ff06324e849c556bfa742055ab5ec78306825aba989c1ff262544ae88f912b092e442ab5dc133041e1a6c969833b02ce0b44a0a56b983fe028c3b9860325d95ade34586bca9bf0cec99645cf8b9e537ab5ad4d123fa532a989d31301915ace34d9516ad630494345876f078e21343e7889511de34e4a04849b0d715abe1cf8884a79b07e49e645c9a5f658a22e0c5c10b9159e63be967882fb01ec0be45c98b924912b56c76b270222b445788ef11ba1adcb55c73b0c615aa618f923ead4f12fc02e840ead4b1a6426453e787364f9ab51c5570abe124c00e840cad431024b19969f8b421d7ab4ec0ab2d21446e73785d695472a8c88d535d822604341dc80b703da06049ae569b84420a4ab4cc24d02c55a5e02c840aad2b07fc1e256818b6a490a9afd35f0789507e3029681283d5a4e0ff87731a120f1240ac60504fe205456f56918c0a18bc40a827e95bf1dac56f568d8c1e4de4b18827eac57180c3b585b50c62236c47088952d19451e2da962aa26b44d48a3841b1dc9480601f822b2402041ab47c25102c54f86110855d0aaa4f82b46c88122fd56b6ad688e0ad1715642eb56898b6a1af27d3cfa722e557de2ae95f6ad0f180c2f2568581464cc2b41c9a5135200b2b15d62b0c615a06a6d8630acff180c35f520d86324832b3cc34b2c8959c61d0965d867a1ef2a7ac76b29e9594619b93348c13080c30441b7902e494441e884906c606dc98b5631910220726cdc0d10ea112162bf8499090921d610c804d0fd7366c113447b87b210dc43b8875002211ec3f554ff8ee253fa615c59529252d4e1c38b52966f2cdc615562f8ee21d9c62c562ba9b61adaa4dc0332935167e2f3859ea17f15fc85f56258dfa58c2ae8c1f92ca1309e3b58c26ab5f1a7cad755c18d3e5702abac31d2ae94d063079340a9771a7ca5d55598d4a55623c6c5790f1911fe1ec847e87cf0f4c1f34829843e20a23cac1230f2949ee5a8927a9b4311146d055cd83fa5742acec03b28b555be5248a5108e22902a99d137144640e2a98c3fd24b546960ac92fb077d3ff624d8f729f4f469424c8ffc9b3b3e9c6ce8fae9f4f125c24e8fa6a3ff1dc48ff956e9843048c0928c20aa3728741c28980a96b1dcc0fd94b511c5540615d92baa9af1dcc1e1459f8b3e535a1e1c10107853aee92f8ebaa9df16742228622987330e45d045e58bca4c5aa73ce7708363d7a9efc46509d14e3e33e84e89d0739f420a8e82a30f106c20b9186a5fb07eca7352a99736349c5e445e5a5fa3092043c0870bc9405e9ba8ba2a0272e6c59283851711403e80b900f092e404a945c5f30afe010c9c750058af641a27e5c04d009e40127e1cfbf1f96125c7e1525381b21264954430585ca0c141715125892e494a85fc5770ae2419a82fc5730af215fc8b84f0d806e494a74dce9b093a12648924e9ba222126c8844e859d0a3a3474984971d353a16742849d09323c32742cef909363bc26cec49920bd351e8218fa10936412a0b2c2d702c931960268d8c95bb13a426f81350995282e01482252576063a3adc4091b42282c6a384fb1b3900be230802e80ef0c6c56e402f8eb60934127829f005e4a2c05f8c651e063a14a8d953100ed31962298c648eb714141518297005e4a2c38480bf0eba1d6c3aa80cf019a114caa7962d2aae351c12984c31e063a141958343287242fcb10801b0046022c9ef50bfaa6642fc79a94ef202942fe85f9500aa673a04a778ebaa17f013485f5501a0de485c7a154efa42e4dfc0188ea8a87315e42b6906085230a44b10528b8e8e1d541a295e4a35b1d1c3aa95e4a17f15e448950899f52053c815505d9fba053c885501da38605aa03bc0770af215dc8224077ac7601dca77904480ef23ac01b8076a02345b475fd1ad092e467a742d16d230246a4b178f109a8f3684505801d0925305e027804d21112d56020849d24a500be2328709017e1d3c3a38755052e0a8cace83450cfa5974a80872b049e16542ea839d0a0a5814017820b25164e8c229954f0c46102424685d9019a2d547428c172cea4c7c6a3803d00623a8a6a3d37f1a8d305e60b803d00623bda742ce852cf24e1cb38402f8b2a1384a1c82cd2c5600bcb1292a2805f1d54aac80bf0996074c0f195cd08a600bc31185d92cf2305cb3a937f263e351e8088e9d201e105c6a34c17a17e3afc82e9049201241ac8178ead203a125c20b82e9182d3afea2d8ebf216a013c2bf9532acf33a14b3a8b352ce33cc473996711e62105c7994e859d0a3e0c7bc84172cf158ae2298da12c46004c06795cca8731d54aac82e1287258ac26596138cba584ab15c1d303c62d54b12c4532a9d50e63aa955908a6553ca1c8da0a8b701f4a2d559d85460a5cace84532c565892b3ec57904555676b3e834305460a5c232825308c20884b3f815d022e043c105875509be54e426583dd2826114caa7959d2aad59fe10584612cc1) (q (ReplayFast.packedGroup 6 0x342c6b680511bd601f401e85e10e1e397c2bb8c910a8607940f483a903ae077c90a91e9288a4b6c1ad835d04ea4ba498f87f90f66025c16a8dd905d21fb2028c391288d0046008803d1a1500460088deb1c621c3c72f857700a2342c6b6807f0bbe4ba498f87f10ff247b43d98439012e13ac1c4942b0f3a3912028c0111bd638c469d85771a1601fc0cd80970f661fe41158d6c80231c3c72f80110e52528a008c70f1cbe38c42a18d0b26b634ec0088383192207940f483a903ae077c0c8872905aa37641748be905d2035c03f803d0bbe15dc1e9821b012e1eac3d887b5104247b43f7878b0f8a20dc46982b10872532c375864500a6014408391eb02f6183c0a683bd24c500469ad8d3b01ae342c1c1870f1cbe150c2c98e1f0e52528c0088239046e2fa2008c3b9076a38c403f803d0bbe15dc1e985430436004443088771b32215421c94cb1c8a104c275843d2d4609a25f4c3b5076e0ee41d98be917de2fac28686e917da080c947535b8e1e0b6472f470f8aee0f4c2a1821b19220ea4b5584971c8a51a46e286431ada010c7188d0b0bbe01fc974931f0fe21fe4385870f23da1fbc3d994cb0b2616442c7809301464d6ab55c79b1ad94dee290937a8caf195c16252d98c82036496c436986d20b120ddcc131629032e2bf93ee818b03140dd80ca909f1dac426884f11de2374b5586bcad370ebc09187e68cd319a42f78714acd7076c1be488d8a5e129444688aaa5e307fc05192f1191113de297939709ed587e211844aac2f1db4b0b55d98e025762979d2f325d5559e0dd931b11ad54ae13380892c3d52361949558a8cb19f436d53a1866a460e34d86dca23f1814a7b50059f9212648874fc39d363f0a70ad61327f5383e23894089c0307ec9d04dfd81c25b6a6fbc573045137c62e185cb0ad1335e66b8cdc9bcb559c0f64dcfac2650ac16e4dbdaa5659aa6d8c5712009355e885911f09323f12697d18322a533d62ab854f0bad32ce111969a991b17443bf83390db92de634d8310957b0af418645fb8ede04942fd96b6931f4e340da47ed8076089c3f891e925b609cc2f085790fea233441091d10ff6086c90b922103e61d944c7823f001a014cb9087ec931f151c2c882b5117a036c0e743bd8ed21d8c1914391a3d21fc497441b799ea355c01d8227291a0ecc1db839116e20ee45ab8abd1b7a5afc6ab83b50fe21fd48e891ed119a32cc005817701b6035c0708d2f077a36c41348df71c1e17642bc94cb263e5b642fa8aff070e1b9c0db43bd9bfa0ecc1db839116e2263c1dc8b57157a36f4b5f8d57191a150c1d4835306ba09d413982591bca0b4c16c8dcf1c2a15f411f91b10b2637c470084b316f212bc44d88950fce0ef445d4cb39aae00eca4683b70722263c6594391957a36f4b5f8d570a860aac1748dcf072237941698d2f033200fca46946507ae37daa32cd57196732cc2a14391ad7e0ab41558d57076a0ee41d983531b6209a46fb8e0f19ea17641eb857925d200ec98f87f10ff60e1c1c88b5a957b5afc6ab854304360ed41db83b90766519c0418dfd00760f64b918d2f05920b34a3b82d11b9e379431f855f1c2a09a42be82271b621fc43fb88e5157a5c94a328b5aae4b0e1c18d866e957b0edc1d98b71070a0e1c58d866f022a521455e5723876e0ed4a338dfd07b2355c041803b291a150c06c8cb390ea32cab5fcd570a86086c1da83b707725c8cb5f8d2f033200fca468b59132e08cc11387f10f16035c06c8dbd28ce37f2b5fcd5719ea00eca4685432e460ee41da8b5904660ecc5c1899704361d2c1db8759044e1fc43c596bf062e0ba418c831b1b7a2afc5c9946705a21b646fe8b8909aa11d45c556bfae46150c1dc83b516b208cc67a948d0436355c01d8997044e1fc43c5812707662e0c07b8dcf06860d1455f8b9303f61dbcb5f5723876a0edc5b757218c8a498ab8fc0390336025ab8ec319159d54ae1dd952aa33f3fdc8b68499233d5c6e0fd81ff14d5566e307959aadeb19f4b7a57198b160ba42dc88c123a2208411f800b05694df69be944aae2f087403e878aa307460c24b917aa6e315cc9b9937129815c560fb928ea4834bac9209628ae271a6426157118e5e1cb423884af09ea5c3e44f8892addf0d04b77530183ee4c02b86c5990811061e0c58186a76b4ed438b570b8b02175ab84c31b11f15c1e19487bcae0b16d435b5701831a5bc42489700ae070634b80c70706f95bfe1a6820d079d2426484885307895bf672784991c215bee2aa85670d054ebe9d78632adf316043414187830e00b2b7bc34702d15bd63bb83470db147de18e91f6ade7077427e56f1831a4cf2b77c3a1079d5bb637f87030ad15bae00b80290235583e00a960eadd3165c34e856898d7146c28a8c6aadcf00f4b6f921310a95b962598e1aa3b709c46ca45f18bbe10cc8ed85f0adc7007408d56e18a2e1454283850d18c54c762f0931cadbf146c28b96de9113007494844818a2e146424b864111e2222424044338a36145c2ef843287e7146c28c83f2adbf01fc21a56dd90c650fa042d1e9010a097c0bb878aadb7192c15a56d98bbe10e2b6bc03100e535162c5804d10ae35148e893cead4b1354b52539b8a5a4e6c258568d81565a32aa6c0d501a6035caa656d5876e1a6c3af56d383ea18143b980a12486238498187bf039e) (ReplayFast.packedGroup 6 0x5eb642887bf11655eae4fe806d126d1aee35c86bb0d1a5e82bd4c41722bd02c61ed80b0af4f1db495652e5a5ca14aabd2c3ad0762278abd1c8ad105a22a449597a32f4a1f5c05180a112ee5a8c4b857a582de05ec4ba94e12af20aa4aba8972af470eac1d8972912e15e4e1ed83dd0d165e4abd0c9fd0b6a2822bcfc5650aa615842ad83db07ba1a2c346895b27f62542bcec3dd1172509c37389e32de227b2bcdd729134227dc150924314b957e630795f8ae630f6c1ee868b0d1a5cc2522c5190a2e2912bbec0a301425df24afc3dd12bd5e661c492caaf2f0f6c1ee89ff27f628c2b97c3db07ba5cbabcac3d1124a285c524868f2f2157160fb852f116a14544c583b10142481cb4d81252b895d2e1ed83dd024a048cba557938d1a5d2abc8c3db07ba27849fd89eaae4f0f6c1ee868b0d1a5c9abc7c37906f607443a183ceaf1b29149fd8a04ac9b5934455578b8eea1da452c5789840a06d40ed8166816302c422557878ed24c4abc2c3ab07625ca44f7549f8136527abc1c3ef26815e063b98630aeff180c302977d946a5a8c4f7577b93ce11344f25779ad4627a2bbbc6610e2d362e6c59694aeeb181451b55b9862e56e2bb9ca172de22912bb8c6e70ed21c5a9eed3dd26ad5dbe0f0875e9c8b39147ba48e98ce223a43fd85f2aedb1a6c187482385d2208c6fe576bae5227a2411c8230ffe29caa87d50f07c55d9e0c18378aec70364900519d87b60f746978415233a125c8d5575b8a32145c24356d3875e0eac1905369843200ec03f9368ab730f3c4aa5407843215e42ef9407045552be3b39606a937189421e846ca537053c7ee51778af252ba3c6c3db07ba5d9c7818251049e54d43c691771dfe44548a9917b210e00d42bf82e921be08ac3fc885f07d634bc24c82d11fc945de1ed976722ee554a8c0d1e924d945de3c683af05ce0f6cbb38f032eb618eca9a8219049e094472186a90b52159401583d107ba15e48bb8035082e380c8ae9165221641fc2ef82e90b260bb486a82c52de259f43f887f90fee47443f787c70f4e20dc9de864122de1b0416895b91fba55bc0a7949b01b20c9cb698106a2ef0f6cbb38f032a6a15e43c68219049e09441e883dd1de63c247828ed71d6a5d8c2ef82e90b263b1cb3e87f10ff21fbc42f864107d63c4c94d82d11d291e361ed97672aa61e341ed97671e0654d412791811de63ad4bb19176a30300d420b907f22ef29cc8e887f12cf91e361ed97671e0654d412783dd1dfe45dc8a9917b006e58e48c08f7f0afe08641e8807f25d21e34b6c87f10ff21e2c42f847907d559ae15d830f061a1d34b3557699a8a372aba9c8532ea55d9ebad97658056008401380192d05323634d8c8caec700dc0218ea8aec3125c945575f8aee23aaa89d51300e95d763a687430db157963bb95e4aeb70f6c21585a90c7615942a985610ab6274422e8461089a272449986df135d29ce2c98a72aeb323ac3cf93bcaeaf0f748d0cfef22de3fe424c91a0aeab04540b45753ad2a0e0cba689df2ea319f436b974f8e9a1caaba6c5610aca154c2ad89d6ae9728349fd8a4aae93104c292974508da5d1e15089a0ae8b0a7c4d0574381425d0610080c6ae7f5cec45e573d8ba21b5ab9dc8b10a4d4f5610093d50a5d5cd609a9734a72f07dc3b392f9272e14bab9cca0706662582b9bc20124352d462ea8b50ae6b0f6c1ee84cf09895cce1ee817502e62704b78899892bf257cb788952944f0f7450896f1144d5cc650393fb148d5cbe49b93fb127d5cb60e883ce94b71db42934a57ae5a295c3b88a5aae5b1dac3b68a54ae5708241d19292ae530a544d0572792e64fec4bd572586821ef298cc6e926315c8e301921aae43134434c95b8adff0aec16e56db8f1604a423a84aead7f0f6c1ee813509a61312944c20125115ade8e488af25d55aae34c84cd2b711c661c48718ad471884b51541d87de507499c56a387b602ec225568987b6185422555df8aca154c2b0855b1391562e3a7844aaa4f4e449a28afea93f0f6c05080a3293d537e1ed83dd02460494a5154dd870e4afa8fac0bb23e9531615d8b78a94728049fd8a3aa93f28bc8fa89e8a8ff0a64135547d86722de2a23c6e725f21d8c335889d2bbd4fe632c848c834b069417253c3870e2a629d0c32f2b19191e09a84d50c8d44867e3910d093244829adc7710b6a549a98cc1f7257948563bb84e10db910de21e8436986f048c18e93f896a71ddc36e4b418cfe160a59ccb4116a62ce41c58c3696a70e145a950bfa08a416c24c8fa8a0bf1d543a386dc9f13417c85f90490ada411a33ac6750cf615a272fd0610d6a4192263c783274104e609c84c69cb31df4a624e459f12125c7ca4e318d32131a70fc04110a937ae2b8858b290d3716832903905b23ea20cac19501aa042a6dac1350d3213542634d9981464bfc6b6d3c325d5352e100852a9a771a2c092860301461104a3e84ae9a17190cb8c4c918d4a562a5f7c41b1a96372a5f6d49f28892fae10693b888fb013c1ec88630f1611f4a1f4be98b4a0934438824a8fdb153ca2747c58ab215442eb47b18b02513a387c4dd02d10ea634d94de87231a2cb4442b1824651fcaba4239870a4c6211bc31d29b906860b983890341014e3c196fe802306dc72c870f1cbe00446e2946905a235b47228d3b09321e6a008c0111b6a))))) (q (q (q (ReplayFast.packedGroup 6 0xf7451c8a13146a1d8cb78851514b628cc45688a9115622c4373889511de227446a96c91c865e5c345909d88e212bc0df92c69c871d8c1d7868d0d6e22f4aea862706365d1c51b4a25944a104c4db85650aa61a0cba68463089e28dc7218a390b6a19ac29891aa944b11742278a24a0a716d48af48fd87560ec4bb5478f87b60f749fd8a0d0a1a045452c896714b607f4ba5831d25cd10fe346843e8de709acb1246f18d1a0c6c35c4689949e349c18b831b2c2a281223bc5650aa615842ad89c92bde59bc4c8435587b60f7450b93fb13f101c61aa850d00e10d561aa807180e225ba21fc31d2bd10d56ba686f30ec61ba41d68507087e11dc3788a3f140214541aa44778a0e11dc21f974d0de6577c344868d13211a263c785150ec61ba4344478f8f1e2684b94866b0ec61ba41ed83dd0bfa23f44fd844b03c6149c26588ad11561d1447788d52baa1c5c18b8383110927eebd9977513cd23f6ba3878f8dd2080c9e14477887e5d3423b878f148e5cc45278a0717de229eb87890c8f1f10fc3c78477948a5d3437987630dd20eb43788a3f14020d5623b8a2f2e76214445e860f13d25ca41c38354887f5d3437987630dd20eb41ed83dd27f6291421f86f1147e11dc517973b117a183c4f494dd2e5111deb51845308a227a449e8a4125d61814935443f87b60f749fd8a452e9a1bcc3b186e90aca154c23b8683075a19ac4538a472e62293c4868471108e46448be88bd087e5dfc51a845114a9229e1ed83dd27f61e3e4dd974d237a2702379c47713bd0d5618d88a680e315942a984770d060d44ba6802b004e15840b9807114861e3c52c876d03ee14bc45488ab116a1f7442988fd20a65ca44d0826f0de60b141aa819f13f603dc4b3833f05c10d561ee835906aa426c850849721391bce038847720a65ca44fb89a12e9a1e3c52c81f70eda14bc45488b510a623f437083dd0de6294c27e81dd03a24944194917b07060d641e791bb15fe28e28bdd053134201c423b974d14861e3c52c81f70eda14bc45587dd065205cc0cf89fb01ee2fac4b35053ae9a11dc038878f14b207dc3b68a430a5e22a445a885311fa1b841ee86f314a613f445587dd070a4b3c45392cd12ce0c5c07b92a691fb07dc3b685152f260eb445c88fd13ee5ca41c283c491fb183c3028a3908a229723c7d74d08ee01c4829878f0ed623f2829c6f309fe294a3c7c47700e21e3c2278a388f1f11dc038878f11fb118c52e478f88ee01c43c7846512891e3e28d974d08ee01c4bc983ad0c0622f4440817303e6028c931974b12ce5cd452592ff08ba28b2038c071136d068e5178453127901c61c4974d0dd206442b2855308ee1a0c01580190cd65c54038811b03465d5a038c5650aa611dc341974d00e20e2433597570dd25c540d1c5312bbd01c62b2855308ee1a0c0b986e92e9a1d8c1c4866b237e1c5c47e883b26ae241c3f18903111e03dcacb84a50946068c0f980e1007a01f40a1821d07a20f6ca2d8eaf20a6105c027878f00e127ae28c95e092e31e3c03a44778a0a11da4abc53122f5253e3b585b523ed1bd60fd962887871dbc18f83c28de35d341ed83dd13d511de28589c108ee577c4db850f2e9a46f43b684510de6145c1d683db07ba1bc4b93897712f64fec4b9966f2e5225c4307973e8de31bc483e97288de35d348de84510f1a5ed40fb974d0eda05ec3798517075a1bd415286f08deb5d34bd388b503ee05ec28b86f513ce5e44051969b129d1bd6ba6876d075a0f6c1ee80a12c0e04744ab97970c1e1bd434284cb14af47bc2714957af4e22d40fb876d02f6145c1d6868d2d361bd430791ef12ad1bc649d89352e5e47bc055860f2a8224a223bc47713a11a261d6973e88ef11dc4e045b791721bb4378922688ef295c1d6974d07b60f7428b86f302f611dcb988a3f2efe22e445e884911ae226442386890b6e281c9fd8a4708e250249d684af12c225fc08e81b929462684b148317152d528eb9c972a8b6f145c52b977f2e9a5cc445e88991172235c47d8a3f17de291cbbf94a308c216daa51c94108da5df4b5f896103f25a6a5f7c4712b111a26bbf844d0b6f2b7c514447794ae5d3423b85b708a61a243018605145e279c8de97292cde5e5a4f5c68b0d1a528a344ca5708ee16dc3798517075a149c5f788a88b6f1bcc28b83ad2e9a24f48de972f0d1a13dc45c88a914b513de301860512765a8c49a447782f61bcc28b83ad2e9a080497588a908ee1a2c2db84f688ef4bac45485172e9a0f6c1ee847714764fec500868d09ef22e430186052ef228ba23bd2eb1152227410085170e1213dc27a84772ef62494344868d1172180c3028a312d4627aa344d2eb115e237445483d12f7222e431794f70d12177cbdbc5b1244d5dee97588b5115208041ed83dd2ef65ee445c8685099604743f380a101465edabdcc6030c0a5edebcb96a32f215dee97588a904021a3445c85fd0c061814bbd972906364902bbdd2eb115a23bc45a820107b6279c225977b0136571cb4d89a1129f47bc4a757b5a0fa2682bd9c6030c1e27d2bc6c3db07ba1a2c346978c97df22e434283db07ba1e342308adc88ff080cb148c252722028c64493c529ee03242c4842d085e15b40188419009e16e448b8bef1182053c23f84a0af6315b491357af8ef20f6c1ee819f07061cac3a6845f15b9) (ReplayFast.packedGroup 6 0x2684920845f12c50f46233839d0dfa0f747e189550efa1caa140d74d0f1e11dc0dc81c90eda22ac3ee88a9113a22b4209846700e20f74b5f893f1476182c4bd820102ea4eb439a86eb0dde0a0433091ef13420d0c3c682b914060c6c74d92412f5e292215cc39d004e15845f89501048209aa140c925147623bc447846700e25d341e883db07ba1adc35c84a3093e15c407e804110aa47bc42b89a110421fbc18d82b90b12280c15d90dc83932584b5f8a46837322a444e9251115a225423385050f1e5d3434584af038e04b40dc896112fe293c50393ad0e6e1e3c233839d065a2fc4a80823104aa0a0412089ee83735d343b681b900e2257c2338505115a2254ba6868b095e04b45028927147a07240e384ab0a3222a443c888f08ee1c241e8845f089a29445198603264a0fc445c85e307c6128c07b957906864a9a1f1c6650cda152a0dcd74d0eda22b444a868b095e06fc454889d08ee104c233870907ba13cc27a85e30dd60f8c35d88cb03721ad43c684291e1600dc90591a283731274ba6866d115a225434584af025a04a40dc84ab094e22d442988ef00e20f4435e858910521e3423b845f08261e3c233870907ba138c4918e93006e482c7f9492388ce0f740b091ef219a268415d96291411247601b951291970f74ba6866d08ce1c248b48f73263e410a35dc8a9113a22b444a974d0d1612bc0df84f50dd613cc2f184ab08ee104c233870907a20f7449186bb22ca117c2148a4122ce45a42c497b68d77119c384857b2a1d0f8e454889d115a2254ba6868b095e06fc27a86eb09e6178c3b684ab11de11dc20983d10d6e162435d8923119615c493c83e29197119c38483d107ba5ec48b446bbae9a1a2c45688ef0eda1ae418b889509561adc2c488a9113a12bc0df84f50dd61cdc27985e3025a071c928888f08ce0f44251849f008215c442a88570fde086c10e891f050224741208bf088ef11dc479878f2bbe0a8cba6876d08ce24e437e878f07b60f743c684df15ba13a49fd86850e8a296c45688ef23de0e744d0872b0cc21aec465831b2f4124e6229878f00e25d3450d89751422284cbd388ad1152225447788792e9224e41518a1c927301c43c78a1b2e9a1db430195c722fe0d52479c50f08cd11de3c7847709be1e3245bd6a308d920ce1cc82a688ef20cc3c78467004e15841ed83dd026a132c3aa847708da5a8c22588b703ba1bca23bc4a72e8e1e3c23b974c91975d343b7878f0aca154c2b0855b0d6e23cc4588a5b139122de3c780712e9a286c5088a1d127245ec4f148338f1e13a43c6478f8a16119a38dc45d2d05182e1ee977288cf181c23395de8c0f14c43c6446787b60f74292878f27f6119c45b832d09c61e32233c8332e520f6c1ee878f27f65d344db89df14b622ac46a88ad11de119c3b6852500e2575418b831f0c0e1cdc373895f0266182c38d838b0f1a47fc26f845f152e2602305c9df0c0e20ccb94870d257d181eba688332e52277c52d88ad11de1db423386b707560f6c1ee878f27f622ac46a88a90a4a289428d8715117215b43c686030c0e182c26f85f50826232a419d74d14b622b447784670a4a1e3c4198317116e22a49288a2500e2009c2b083dd12ce08c44e096f1057614440c18a5d8736287e13583789383376c4f14967ae9a1db435b89218b52094a419cd270f1e5d344db89df14b622b44778525134220ccaea8329116d20ce292878f062e22dc4d082a1106522de1ed83dd27f601c4ba686850d16285c3c682bb266a138a419c3db07ba1e3c9fd82e72e9a26dc52d88ad11de119c3b685250aca154c34186b70b5220cc190814309c645bc832919d144520ceba6876d136e277c52d88ad11de119c35b8a25087a27ec3c782e7115221e492888b10a3615942a9868307ba20cc41a91d123da22dcb7889212f3a22f4055937926821b9c6508a73050124861ee83b11ca627b42389790916f01c4ba683d112425e9450e88bd0b6216ac372c6e50dc622da3c7c07113325d344db89df14b622b447788b10eda289428d83dd2de226441d7868d2baa0c6cb9489a10f1e22f437389c08f1f0a84bd94467ae9a26dc33583dd00e2287cb788a5314b622a443c88ad112a22d4bc9876d0a4a289428d83db08ce118422f894514ba08040518603264a1e3c50693fb0576292c238940912ce0cb499a874d2bce14423c7c3af17de22e452584ef2d7e5a6c4b34467ae9a26dc33583dd00e2287cb788a5b115e237445687cf0a4a15942a9868307b628b47218467128a34bc9fd8a0d21421ad49c5896706863f0c74d878f0a2134be5168a25136e15942a9868307b60f7452584df07de34ba850d7932c921db418d979a9c8728b4ba68a5b115e23745128a5d0c062b7a512c9b72e9a2894721866b147245f452c4e43944a01c4ba683dd1c86428450d97852e622964228844d2de21d8c52a8a29149e5dfc2da85170dce47c2850ce43214245f6b51974d13ee114c228844d128a2974516917b8b6a447a850d74d0eda390cb51807107ba296c45688af11de23748508451089a289c8bd96f12f1a5c14528517b80e25d3450e968113c54286ba68a5b1156235445688ef0eda390c51286e70e2e0e0c3c6844d136e1144ba683db07ba2b7426f86850e8a1d549fd86b72baa112cbd08317063607541e789a09c8728944db80712e9a)) (q (ReplayFast.packedGroup 6 0x135c3c64355833a0c6413d83dd2de228141a881c9052e27841aa82a314110d5622989ff03f601c41aa8a072d5611ac50189fd024a0fbc97f887d112a0dfc25643558a5a22a492888791bb62bfc9a09379050329cc8ea926c84f709ec038869b039206741d583dd2de20c5c1ed94c50576585408e81db03c65db4120828108ce5e2c1e8844b06aa127a1e8c071298a076c15d80270ac20f4224fca33146a581c4bb446788ca113c49d428185760c5c038869b2c2a53140ed819d03925db4120828107b60f749fd847708ce009c2b0826b06f20e041cd86e113061da4038869b0f020aecbb68241298a076c0fd80270ac2093c13586d706f219841c1935e88cf04741ee96f1148a07ec1d5846702ea1f6444a849f1496290c516847107de12b224fc1fb023a0f8a233c02b028600640c8811b07ba5bc41a883db0c1628f4513810107de14c47f2428180e20aecbb68241298a076c34d961507ba5bc41408a53149e0d549b2897c850301c434d961505765db412094c503b604741ee96f107b64fec52281fb050229641aa83e312fd0d56013856114b90a06038869b2c2a5e2cb27807105765db412094c503b622d442980270ac209ac1bc8383261909ee038831704f60d541ee96f107b64fec52280710d3607240ce81fb06a20c5ca629615023a119c3058a4b07c60a044bd446780e20aecbb682310d3658540fd84672f16127c9c088a924a2376c4c5449f80e21a6cb0a94c5023a0f74b7883db27f629145278a5907c625fc140c39b0501119e038869b07ba5bc41ed846713da27a4238847713ca01b41f78efc88ef1e0426b95b488cf01c434d82bb2eda08c4a6281db023a58541ee96f1004e15846ed881924a2225442484672d2a0e0c50f44678e5e1da42578a5308e2290a1f8c23104fd0d5618b8071004e0f6ca6282bb03b6078cbb689af06aa112a1f1c3ab02ea3492140c071057653140ed80270ac2287a0e4c19d03f60c6418b807103925a8c14080a304f627fa140c19d063207ec0e48281052e24da1bfc47114010a060ce831903f6072418b807104f70aec120976c83930c5c03881a30d3609ecb0a81c884f7026c03880270ac20f6c05080a313ce531415d83e28393068c04d831705020724b4482a3126a02ac49d41c98346026c18b8071004e15841ed81c906fe24d44a184f7298a0aec13d83e383b6112c1e8c74f26550dfe0d183dd2de20f6c22989fb04f6279c4f789ed2f2211ac4f289e907de11c44ab427b8ed201c40e083dd2de202ac5199797298a0aec0ed976d145e08c423892c71142229440d885304f60f1412a838306f10a06038802713ee251405594c5057628e40ed837f2ed907260d1831700e2009c14081c913ea531415d80ab03b65db451b837f81620d563a7829107010a06038869b01360f6c49a92bf01560e0c49d958b14d907260d181c107ba5bc418b81c913da5e4496888a9113a4b1c23889e88393181403894c50576076cbb6823125a24afc454838324a20de412a827a8347278405080ab126e114c4ff419d862e26840388783034606720dcc69b0625068e1cb8884833b0c5c0ce89a107ba5bc41ca87bd0a21067603889a10f065ca401385610dfa0e640e44071ae9a067403881a3063e0a020d1c3dd00e25bc40d1819d037207f4ba6876d0a2a050c3c78467005600641ed88f3023625e4b93897d0a5622b447786b91fde13a427193fb12e6048c23097a2857307f4091960080e3068c23380710a1e25d20d1d74d03721db40ce846700e2068c50a92ad0a0a22b450c8895057256a418e8e0f06a90ae60ce8071024604941aa41a383465d340ce831f1a4e06e20d1c4670dfa0f74b78974d03721db40ce972913421df41cc8281057223f451e94df13d2581c05080ab03450ae6ba681b90eda06740a1878f08ce0f6c1ee92ad115a23bcad4811d0f1a138c26586850d721984395428188ce26841cc877d2e521bf40138561062e07261e781d104d60dfa0dcc78f2bbd067623b846108ce143c233850508ee1e3cba6819d03720a04bc2973112c225044bf8a4f2efa07240ba81f30a2e0ae45038bef025a345215cc32d0f1e119c03882b914350a063b6852b255a080449541b98f1e5d344bc97a7147d067623385050f1e5d34454925103720a040ce83d111fa28f449e897912b228fca4f961714020e741968bf12a0208c4120825504f227a21e8c19d094e06e414084670a0a1e3c038974d0aca156c238895f23de26841a182b90d4e1a220cec1b9050222b4477847700e20f44b5f860b033a28ea1e8d74d0f1e11dc0e4876d08ce15940158553004e15842ad801907b60f741e8419dae9a1e3c23b81c90eda06e414088b510a622ac3ee88ad11de119cb5f893f12f605d41f1819d01ee47bc4d08343254e55e43788a02833b1e3c23b81c904025d343b688af11ba22ac3ee88a910f222b4447841308ce1c24252819d0122117c2268a491462028c301862f28c24c921f1c2010f1e119cba68661093647bc4d0878d2f5e29241a182b92c520c6c501428188ce141423b8071142a28644a984712d7e285a0dcc071133222b447784770f1e119cba685650056154c01385610ab600641ed83dd037207243b6828107a3256cbcf811b27f625441e886b906362554b94877d073256e40e886f287a324a4100895908ee19841e88317067a) (q (ReplayFast.packedGroup 6 0x135c2b285530ac2156c4e489b70f1a01c426e894d00421dc41dd97290f1a01c426e81a308261894034802b00320f6c1ee83412d7a046c7e186cd0cfa178c956810102b656a47e08fbf1f8e578c09181252e9600dc1c183892f2a39422f1c0712d7a25ba2d9c1fb0b9234e22a5d4b52f01140e2bd83e889ef0d34b9544f18ee2505a23dc7732d81072601085ad134201a403883db131624cc050911f25d608042d488af23920d2c06484f1033b106488240278b5a5d12010c4f70056008401380192d0627440388345033a0724278847a839313dcbb28071068a01a41ed9105033a443420c8ece833b01c42e88a4100e20d1403483dd039244241ed91050f1a1b346e8819d0ba228241d784f71456008401385610ab63f0c74d85031b6a136c08a8a492ade29544c0812d07de5bc40fb8a37143a14a4b518173115227d4125826f0fae41d413990a48a0701c4015801912c6046c2d98a552d56140cab741c989ee01c42e88a2b0f1a1b341a2854b00d20f6c5518497039116ce0ce8a0900d2563a2a5c0710ba2290227bc0710baa13dc03480710d520f6c1a2902b221644549fb912689ef01c426b84f708be295227bc9d10b5a5d1a0cec0710672067223dc06907b63b3c76884150c763b620cec47b0f1a067427b82a30a9616b429889408b5b01a4693454b80d207fc64380710d3617441ed83dd27f6117c231806900e22584bbe8a29242a01b4bc5931289ef11ec0ce896303f601a427b8c8714a913de2a5894307b60f749fd8a49033a01a4015801908d6116c5158a41146e07241f7956f09ee44122a5c19d12c61e341ed83dd27f601a4038802b0032135c5158a41039201b4ab78ecf09ef140c24c811b2bb913ce76884151db113c603483db09df105c20d9116833b01c496983a9026613bc0ce8c8d00e2136c96983a9026613bc03485650aa615842ad8d27139113be03889a108ff014c10682cd2d310b7e26d96ba833b01c4034878d09b629540ce951c839301a41ed83dd2226442420b8ed4833b04cc038833b298a2a5ca8d40b18d262fba034c4ef016201a42b285530ac2156c0e489c913be4afc1c18387071626644b78183040a04540da40b18a1611fc058807100d20b7c0ce83dd09e224a44a189411b6a11441018775127e24ecafc8299126913c6058819d09e20a8c4b144f1854601c41ee8db508a602c403482df14aa28dc14b8a4904061dd4afc89f488ff02c44e8847f00e2174403480710eee1c2418b86a92bbe1dd4a069753116911fe058819d00e21e3426d846312c502c6058847f09df0674038878d09b6253224fc44b08d911fe05f862500d20eec16f8413116e0a9a058c50b00d21dcc16f819d00e215942a985610ab60f7449995b1139236d414b82031376262cafc89af005e02c2034c9a1053e01a4499447bae8e2742034c07103920f746da97472e520b7c2b285530ac2156c1ed878d1316274448c89bb09b6181405089b71392447c10092eb243636642d685b3115222bc92891c911fe499c06480c7009a178403e8069083610648a8847b229d0b7e4d48071039213745a841c9929a06760ce8465033a0b7c14f81c885bf0b7c3c6814307b60f749fd84e088cf1dfcb9e42df88c206720d1d72100e106760ce8143062e01c42b2802b0032119c16281a30eee19f423f96af0742046c16f447f88ce072623f89a083471e3418b80710346119c24f84d709de268403881c92d5e577c4ef876712de24ccb9995c489df067418c81fb13f2281c50683872555127e233972908ff0c644c8446780e2068c2ea841302860c5c354802b00320f6c173869b08ce26843c196af0646046c41c883710be1fdc4628f89236608ac42a9041208e53047514467834601c43c685d509ae13440ce831703f626642338071147e4aac220838714850fc630283f088cf07ec0388467148e110495583871495119e0fd83ab00e20f7428c812508ce2504bbe84412f1629641c386e92d2a21444258847039e2354486816f149e13f43a197770dad119e955838713be01c4220c7772c890f4605193468347068cb5182990f1a0dfe298846c83470f6c0a181a307ba4fec604878c86ab22cc9a288fe850320d43f9427b883642f20e4c7830efe0a9a0d1c933131607e40ce81a31342264409180210ab6092c0158565058a072403689a8839301c43c197a5062e5abc4cc80a112de05cc0e48ca30d61072605082e919561ac20d1c19d2f4a0c644fc97ab126e27840d188b303f601c43db91c9115e503450396ab1406146409287d702f605cc502850312e5067618b83dd2de2067418c81c904f628141aa893707a227841bf8a070eea0a04bd5938107c3472c459428187ba5bc4502835100e2280496888ad11522254928889d0f1a1344501812508e212bc25687350e7613c447f828104f90dfe13d8317033a0c640e483dd2de228141aa83d107760dfc23482a686ff067418c827b00e25aac501835506fe0c5c0e483dd2de228141e880210ab6092c1ed89fd140211c47598efd1de201542c983e107be483475343d1ad4627fc1e8829914110f4649b891f00e21aa43b9860307a2281c9c088ad115222bc45a888f10f2472446e885308fe28021e8c9370c061dcc28b81fb075601c4b558a03024a0dfc97880c907de1edc4fe88790fae11dc220868509de22e21bfc0712f56) (ReplayFast.packedGroup 6 0x642b4493b8b6a18ac39d86b68c8f1a6432384d505b21b6249cc1fb234924de0ef976e926b07fc1e346898ed21a22499c6052f0124ae02f8be887231dac1c8492984064902493c5811855249619794c486d303bc1b449198afe36c247ec33317d5232e3c196ee918b080cb8d4137826e2af241ac7752c5d1e561ce9500816f0064138866d016d1d6e2ce875a883f183c20f472f83e2574a379c21f0f2918ce0f886328bc7106472845018ed25692003c579000d11663289418877f0c749c543598d2a572a180c319237102563b7809484e70c04426415382a6143c13942f3863e349a176c34505b90a96a9f831d0aa622b2139c96b054a24bc2328272854b09ccb2e82250446054c95d899505da0d644ce82a504e605d428b866d03e602841d884590fae073c1798849103a21044c69695077e48ec39882e911fd116627582250442047422c898d19220c344dc8125065a252222cc11d0ace00a4091812d129226e423484cf09261164afb84c486b309cc0a9850113790bce33680a10762089411087d710925a541df876f062e5db44e942ed8cda02fc43a42a5854a0bb41c2899c85db0894111815325760a943798a0e854b597413942778c0a1792139c72f138a09cc28a896b03ee08941118153257626540b9866d07621bcc1a98359133a47bc41a894913a61db41528317065226343468553056209dc45d42a582a608942f182da84e7271428a896b03ee08941118153257626540b9872f0cda0ec411082a52006406413a827305da27343b8878d131a231447e42ed844a088c0a992bb132a40641ae866d0442400c139827505da263449385150cda0ec411282210eea4c344288849039e246445c42ed8cda09cc13a8515076224a2152c9c512d607dc112822302a64aec4ca81730e5e19b401282f305da232c1528211139a4a4c3028771062e249440e827f0136071c4958a0b137a150c2b380290aaa158c110855d1366124cad490792b6211c48f389b8925714140a94925916207dc29648cb933a19b4986884924a2376c46542ed817e1454112822302a64aec4ca866d076209d41398925131a08cc14f899d0eea4c343c68851039e048c17690c904a23b0486785731b1924963368273053e23f61128221192226e428a866d0762159c2aa85630aba26749868851039e0474092830d066e56c2179c9c512d607dc112822302a64aec4ca81730e5e19b412c82f30c4a249447e8f5118ae434247ec66d04ea24bc050851507620d7447e898d12531e343ba89278542267247ec5150cda0ec41128221192226e4150899d0eea4c3448f884911fa274a492c62504423cf462b907a85e719b449780a1138a14540fb82250446054c95d899502e609643848271139a0a9c3b888c5131a0bcc49293212d212496462898d02a61dc43368605014214541128223257626541d885670aaa158c2ae878d124a048c17695b106924322492c5150fae22a497542f38cda02841d8822504423cf47a882f327a51cbe397866d053e0a8449789c5139a248e933881d114322c4975472f938a1cbc33688a1054626744b589cd047221249288aff1197114c4d548a1844a088c0a992bb0cda26744b5892f0de605cc050930d262a212243ac271054d1cbe112822302a64aec4ca42f99092494442883b1014207fc47f82f9039d0d8e1b088a106c5054e4658225133a276c3b4872f02a625ac0fa93271096235443a82db05ba03dc3309771137a01a44ca86e902e6565a43ad327109a07d43b4831706560d0c1a2898d1292154c4e941539196276c397899d0ed2054c18b83c1109a0cac1a18345131a25244e981fb0aa5054e49189951196276c397899d0ed2246c33682250442088c16d82dd01ee04544a496fb03f65db41e2898d109a0c6409187cf2192408483990a302a60aac12b803510e9248e11282232ecd1cbe4ce822504461cbc1c58379030625aa490c5ed0fdd247e112822106725db2397c72f13392466342960891fb1a2c45c48f3807a512a412c64b104a1e72465c33d044a0b7441a96fa918b08941108331061e0c3445bc745114b074c1e748a184b246c2377c20d252519b637789c5130e0a5c3364835ad7a20d2447cc9109c520d6112834100a65bac16d478f826a5a92336c78f106a24bc101852d115e1dc44c39241062e19b443ec8dd0442180c41cc9210c6120d64c38295133920a61a282528f1f261c14c89cc8cdb19b44d5478d86ba0bcc17a92628e5f0e1c4ca46ef930e0a5c28686ee804307fc3b980208ddf261c14a86ef130d1bce4b5838513291bbe336845d0532142c2b385550ac6157449789ab139a26744b589db2bfa1dcc0ff8d09264d1aee0ff96288d6307fcb434689870e5a52336c0bb0c4232ca305c6031849181e7f684971fd1178eb9591ef2dd501a60c680688b5b186c14945658ede4c4a2b0c74d0e8a0e54b96837c8ab70fbc43c889108861ceca9043e187c250322a9c68d02461f3c41688ef02ae55d435c83dd81ee50121edc23f0a8e0aca0e4c4170af600dc174947314e5068e259932282b71b0c365875e80e307dc0fa81f3154101a611282230e0e0e02015c77329f1009e0138edf083244e2013c417082a3ba200cc6070032577a010cd092c5100660138019135207242d697288033008400c85ad134100863c6807109ae577a00cc78d00e2)))) (q (q (ReplayFast.packedGroup 6 0x1d5c241875111d21f0469194ed08522b723e0c0cb062e4732241c0cb062e079c28e852103b203440b184e281a316a407b80a919c1032e0658d5b0196338464f85af01a2120c35486d50d9e1d440548d830836232424e8f0c8907032c64f85af01a2120c3e0875089075444691851d0a42534c4dd40cb8b5e034406589bd09064f5c3a844838f8200d435486d50ea2120c20d8da2937b032c01a85af01a226f44e4875119b6120c73281612542270496e49c98daa544469849bd8b5e03440658cf91c2600d428e852125d21fe43e387b3137a06440018097001e041c0a1806d09c61aa436a87510906368a4dec51d0a3e5414388d3210bbe37ea065ccb7137a325c4e48711019526f664b85af01a2326c05481611379272624e849919aa53ac66149c188261aa46d149bb9ab615c420d92531ad653ac67f8d83137635424dec6d5254116be24a8cc71ae200d4702857f10aa343ca858e5c8a471fcc3c894a6892b331c2918751083638120f5cd6b29da348a0f0c0351b4503460f581e703b207844de80f702c603442098ca51bb103460ec81e7137a03dc0b181eb0a42078428f8dd91ba6034443e8de325421aa424a40d181ee1d4406885ae937b3554657803503d6079c28e852103b207846958dd9137a137c27184130286374c4e08de3136e23a46ea946b0f461fcc2f949b78ea2366c4db9372938353b46eb84132ec126f669594ed1bae00d435489bd0d9a23a46f18dd51ba6190420b9124937b02a467849bb8af63eda4d9c5c50ad124be66a8cc3092e32da24acb550c7e19042468dd681a307640f3816301a2120ca75851d0a4201042b884951986331c24c84e109c6104c4d94495808207640f38163090614742908495083624bc27186a92502231c3d3885f00ea242c0a784991bad24be0f581e703b207846ec8e491a8a586a291c4130a4624bc71049b987ae59021fcc3f914e526de91789aa93671aa49d283e8935700d46e049a5804609b24ceccd51c2e105c716499585d229ca4c6c2e91bf924be66384171c0920961a988248a471484291970c92370e8415348e98a42148c213970c919319043218d6b19fe35423e4d20f00821f22452c7512ed2366a450c04b12e121f60f381d90d9a058c95048758af623a241fc42909c120ce36687c188524ae224ac04d009e125238dc6410c8637fc67f8dbe8dd71d543a3861d0c3210bc36c45638ece4d422b0cae315660e1c55a455d920e211c481889521391556349958886230ca42b08a6d06221d0c452447d8f0622945bc442f8cfe19dc2b4442d829e4b6200fc2c5059e539200bc01702a60e8400f401793b6005c226801708a2113c497842d04022712216c9cd0eca19b430280a102a60e0c1d885670aaa158c2ae89a5139253d428a89d7123e2634b63881d10822144933827f262e26741cf839512d626540b9878d26ad0f463d5944a85ef1a6436c4217a63a4ba2034c5b52d5901563b8863080530284944401785f2005c4978d6d05f200a449789ab002e08043368605260e322402a921b0cda01a4216842f07ae028410b92eb2512339c36f88a90062013c2b68589113a17e491388c90dd6021423e84f480d310bc10080a10ee218149339527103a494445887bf11ae4ab406494290c6200c42b694a480ab24bc17c802913564c1c00b866d0ee21814450881d11c2499ca1486310ada32848f691e2805324bc17c80170cda18141008029243626ac02a899d0ee24f244578153079221f202ac9ab0cda0284302820100d2207413f92670bda17bc3b8851500aa220c3e080c9018e013448d82f680ab19b4050860500d2207413f92670bda17bc3b88515260e32241eb805507a20bdc67343d184021dc41e842f79082054c1c1866d0762085c0188bed28961ba43d588bd010a0d8a034c201116248ca014c9b7002f007c00b8153073e25aa00fc66d05f2189443a4017925e005c17c80691356276c3b2851b132a1ba40b981f30cda02840c886050762054c11282212a1a21f441f87e90e824d5c08e82f7061a263200bc2f9002e26741d08152802f054c1c18029003e009400b89ab138a5a4c38d40698cda0be4034862502a609c441989da80d324bc384819102a60e5403442f985f20a844e642f985f226ca4dbc15307064afa4d9c9c502a60e0c4add2bf13390be623189cc80d3054c1d380690cda02841d885550ac626f44b589db1356267428b86e702ea07cc993860f0ed20f8c424811d11721a1417c895b131926be02e8d968b9f13742e749a9840a4a9c0da49a1817200b24ccc7290ca2557494a40018002002c0844991a9120fda4c7c55d0b3616644c5c0610059261e3b7809506361a34a9249838dce22e4454923293031d543a386d6920315a448085d68fd708643f5497f83f201b4432d25915bd16f64328a728b7716f429f85ba8b3b1674b4f497da3e64ef2453c24f052519d645380b08033006433a497b803237c24bcc0192dd925de00c96e8830f00640c349758032263a4b9c0192719170600c85c092df0064b62496780324bba4b1c01926b9258600c901c92bf0064b2a495b803230d24acc019160d255e00c8c2c8277006409d4955803256aa4a9c01919d1254600c9412929b006493f494980324ada4a2c01924b9250e00c9244928300648e2493f8032470a49ec019238d00b600c802c8ad3) (q (ReplayFast.packedGroup 6 0x35165ce8d4516e135461eb94069a8b2d6cacd8b989a6307f45604cd79dbe43ec0a78fcc9283076c0468940989b25cc4524c1586ea03bc1624bfb99ae066249ccc4318923054626959b17f5046e091893881c7038c08d46a185765942201c6a1080534be046897303120e9a695c185074d10b62a685590d0500ce019842c9a4b125c3cd4d238bd209a268ad13b1dd6106c8a649bd876e04fc4de88709a1f04d43534d0b985a33e41da859d19f20db40f54315827e1a9415d83148b2f165c3534cff8ac22ae267cc26904ce155cb054c618cb60b7260dd49506320c7c60d4af398c22bca678c1f914e91f4e09187d327fd33a61a182e099c3022ca9147c9893a1f2266dc4bd0a4133560eb81e502c5331e045826c8d7b1dac35e4cc39d96438c20b90d895c315ec2bf967520d521d62c0871f10e90e061c0870115c1296e4588a5a996f045c4aa4cb39d02595c7bf4caf829e1212655c6992bc932963aa87470db1328e380870512f532862cc96cc993f17ac4bb4c9b8e020e0264bc4172175321e3a68c869923443c76d841722311b4e369887c991b4b5c36b869b049530b62f48c2c990f17ac34f47078e0e495261ac783125d050600d8140985b0dbc1344c2b8caa4a42612cf910d6a3e5260ec0a9081d304e320875697ff1a34b8447278e421c9a197c32f085e1b5a5bccb791d06106cb2d4bef8ab24a425f5cf1122da106c8d444418d360cbc2204be98eee1d425bccf6f1eee106473d4b558686290a5a8d37b0d4215a22d3c4e92d9e1382201c4030b4d2c1e7348074948b30445228c5295c707f4532401980322602570c7050ad128ae5158f1095ab3c94740448992f2122255ecffb1fc2106c74c4ab3893212747c74aa381e24a4252ecff3092e3ffa52ccf211e52125c79147278e4e148252aca551fbe3a5c20b8fe694ab295420d84151d1d295674684191fb11a7e351869f0ad1294e138866d077209841b6893f03d92946136855f0589293eae6953c94973e1424b8f7c94933aa4830841b2089050601181408da70db40f646c78d8e1b4c2904a179eda285c7b44a47ada228ea522c31d15d9290e0ea81e313ce058a520c1531286289a514ca291dcd28fe73b8f5f082e3d82260c05d098102f604480bc947b1ad489e4a3b9e2a28e6a8f8ef7082a3c0213dd56d147209ec75c4a39882a105c75e4a1982ba057c0f64027804e28648984a379f2258447ba4a35a9ce3d92519c6b50ade342a518d1a3092e46ba517cfb9029e4292516ca270e9a1102515c14f1fed28a60a78fd2944f19f4512c7770e55287e3a687430dad287626e86a69437129c2714a19a282106c7704a17883639e250ad323096644d2509c571290d284681d841b1d4112b65fb8ad5063e2ffa255c8ad1152225444e84ab095a1cd40df84f4941f4a0ca244a0d94fe29ec18d8a8e9417551c1704a09927a132a503c02f0b5d2816046802c9407361411341bb98262b840dd4a01988e0c6460e49ff8af255524fec5df18ad27eea2497170f5527e61c38b1c93ef061c04641858312061401644c189824e724facee7082e44fa4f7c1d5268527b61db813303d902b605a80ad08d927a6a729612906704d4102883302c5279e0878117016d27962ad945093c71c0cb79844a86230aec1ca831093c30984a72416582ca05aa4efc20f026a594a4edc3952705275e2bf956893a725344e8c0b70525273621181a280b7016c02b81ec9393106c94549c1809e10640a7803300e926f61b881ec93774ad44dbd559092126be2bd92de933b1a6426a86d892c7022c0f649458dd20e24b8a41b58412060c1cb81b482770cac09d492f8d32134436e464da1123aa231cc68312021934327863892035a2c34148e98af208a2054c0a9135d1676054859c919302a4480415b8152056a452c0a91bc917de05485f690fb02a4a9546578152195a43ac0a9223520ce05489628cab02a432a47c181525b2a3afc0a92d411d5e05491b48ea302a4b6a4749815239ba31cc0a90c711c6e05493e881e302a4078471181524dda320c0a9253916be05489448b2702a48fd40e38152038a290c0a90ebd07b605481ec8a3f1d8cad1451d86925caa24ac7790ba25d42241c96f0db110c680d82e9200d07ae05489af0819001600780050125079ea708682832703540c9810a83b30b441be40d1a5d200eca2140cb8b261fba054c1eb196e02a451180d0815307ac06583170a3a148420981d90b5e120c26f92a50d9a03dc0548c9683b307ac66381eb19aa104c068851d0a4232dc0ec94ed198624bc26f86410d5221d20ecc41301960c5c0f3851d0a4207640b184e083d710c420985af03d6032c0688035062e1d2428e85210eae147c26f84e10d521b5c95288e929da26742be822b0fee239424a866f0ce21c2428881b30e22379c3898e128e23105c9a544958e36190420b8e1c8863034451181eb006a147428f8e170afa08ac3fc87b319f2384c6fd871100fe35f404b41eb81a207ac24a8a231c0907ae06581eb01ee20cc452843083d7032c18b81e703b2058c0f584838a3a148420984e1092907ae0688a2301a2032c18b8e051a6221f40a789b681a335c464f80cb090603440a786a91ab626ec3a888e90d9a357c6c1841711922d52068c4830d52327c69181eb01a21d4447486cd1abe360c6ad88c9092e105c78644838a3a) (ReplayFast.packedGroup 6 0x297a8f1cbc916ee36a45e651d584820a9a146c28d054d473612095588eb31d143ac4fe99fd240828e5c2012b413b7605082b09dab3b7476784971da92a9612795589537257c0b54a778b8a09241294a71954a29c454d838514ed0c2e185936a83030604046519da33a246648c904b0ade411a8a9d153277a41fa6d3c5711b4d44960c38ffc9e0f022c8924ec79d8e435420b90de9d8b10547624efb9df63c1c20a8eee9e133c4c24b8f08a22f445c01651c78e6e486a4bac20912e90a960fe82a4989b046462651c58ed618ba8e1c76d0d71336e32a8cdaa37f3d2446f8f70a37b462c79151bb8966124204cc099289546e6a6d86bc9dfb115477e49a18c0a22f205ac0b5134146d60758656a35f1a34a5b5197a0b6125c832518b835e06a40f64cdba54613e466d8658927b023449e4a05a316125c8cb44018802111c50251a9816a023282ccd05092e346a82ad055092e41628d2c84f0de9467648c857d0ae645ca32cc655252d0dee3a2919c86f35394b09837b06f21964aae49d38582274a8cec74d0eaa2d428c3c00f2e3d1d663a687550eb22d424f4c9e928cd46160fc8e12a3074c2c6ed517f85761a843a6837aa2fb2f0c5cc8387170d401680285f49f4f3e9c9648ff1092e3f7a8bbc39500a545666b88d5e8f271e4c8c39159083245ca4d2c5e906e6269432b4ffd92f213f2559c037009a544a52cca5915663ff47bd516596b64d045cc515184d2099c2af80232b3d45168e58d4aa2832e845ef831b16f544fe10793b8a277250c39551359a4e2caa892c0a903da0224016511b812a2c6a88bc93f00c144561d382cd0e0d444e1da8c2b2de144265bb8bcd06362e6a4d4c1151351258e04489629e4b290c14947118e223c92871c541245623a286ec699230913ce8648b1e80671ad42b7803289df2e5c5c28387176d06760ce84ef09e5392e76b8e4b22153d8634b8f6080330a8c00b86110c2600621ffc3ff080a1382868cad32b9e2e9a867c06d04024336943953ca1932ac418c8b1aa0f741ec53050bd974e349c5f05089a1122b3285dd2392be60322850cacd257e2b02844cba106322dea83dd49714fd41e6add8ac2827b2c841c48b84817304f405c4c6198c22b9283ac5e122ed41ce74a849d1e25392e20b9114817302e4b23497d92fa392a57dcafb187d410e53f8d2715150676886819d1d9d381e2f08e06a03b18ec1295005a43221524a0c1e312813fde53f8a8f063e29827f9c1f314d5297e10081f714bd23b647686b69fdf40148914cff806e010c74f4139858a519c09c448d8caa12325a1d14b226e125c8a24ae585ba51d417249f593ea44da4c5c08d12be262a2b0c56119fe2bc41c28ae496772cec5a1427384e61bd2140c327050208aa7b2d6d11ec93fa694590fa8f0b08343c283ce898313042254f1584463c527f3c5e118ad3ede1e68c2d0a413e6e0ea92c49f1f166460e4f8584ca0a4a7bfc2bb061d3df63a485689ecb55642048df50b420c4a79ec6211e793d8634c840e9ea30c3c260830c9e7b02ec1494f25a6d615a2765c64d14464a6c77948b784c63b2a262c4c3116e1312791c0132dc51a7e34f830e9e2b3c3421741eb88a6033c0f54f0d8bce17a42c949b7936e519a785ca270e9a5792185c1dd05250a3e1e683cb185a363cb02828f0a420c2c3694f0181d60b1277ec41108553bc614396209dd3181490d4ee18f06221276cc2110f060f3a768cf3903363eb26cecf2b03363e6a62dd629078e30be6138c8296872d0c617838918b5351e6ce8d469d9702dc2d64ec1965605cc5c74ebda0b6192c80d4eb997c2366c5d04eb3979e2e6c1c58b249cbb1dc43b28c7a96872cec5a141b19cba08aa0d5c1b1035607b2753c18709f9321e3aa8c86901b385427140ef80822032075c0eb01dd3a6e3c091829d331ddc36b4e93817e538a747d54f0f81283e2f08a0e8cf719ec2d74e5d80863972741c73726c135c66b88b969cdf17cc72e82269cd310bc6524e65a2d63fd424e91aa9cbb00ec01f8f209ba337445604e538e2648b224ac345092900ce24d80329c87183caff4647868e191a15cc31d05710f8e0fa83e29c271d8c721497582a625d260ac1fb2d61064e01c819293c715e4a4e46f18ede1bc200fc653003d229e31088a68bf70c7c2fd49598d4a2562380c7011c2511f630c89e2866b0cd423e465b8cb63052320c2310c81394628c93ba9b1707cc6c54e4983e24eba1ebc3d726d10f8e28b83e29c870c74a3642b1875e0ac2042c21d010938b61d7954c8cd31dac3344e21875e585a70ec389237d37666ec8ba49b2f365c5ce4e178c86204a1b4c2e106d20b92522c85707d1144e2898a4481df03bc0f64e1385860dea4a8c15312a1383e3b3964d0a5d38165da8b9706362dca6ffc13509aa05aa6fdcacd17be0c7c5d04b5196a214826dfcdbf158137c61c493189b6336c45d04de79762349c5cb4de5878e2e826f1c79b226d360e6c18ac09bb32cbc1c58be69baf0e14a584dd5822a5bda6e9cd2717bd37466938acc9b7f2b4c1c38abe9b6356545f04d9b870e2e3a6cbcb2707162f5a6c2c111023200b26c1cad307162ac26b8cbb707162c8264fc74d193d35b608b810f005935ae03e80d09a5702aca57497392e634aa6afcb971ab74afc5d849818c22184c21789808c83150c3204d5596ce2dec5e8959b1779))) (q (ReplayFast.packedGroup 6 0x5b6570816c86ef43f4881849721f50576110805f005904be9dc816305c204bc8da954f0589022eadf952912a5011e232840d0852011c066845902ba25dc1bb86cd01150dde1d9895a81170334023840d085211644bb84d5041602fc14b808b03be0ed43a981b704ce09a48a880790bb253a4288870906ee416449c84971c9a03446b349399afe4c847354377876a24e2045c15d143221f404583771de217da4bbc2a319ea0a5c134826b076a022c50c4459881a10a402383430416598436286d108a6082c0b181312cc204d40978cd5019a0114111820b05460a5c2e585c308b2449428894030b5d1036232840c92b7082c14d86d300a510360238343052e0a7c06682a304a6114c2cf840d08c2520c105895b12ee056c6168d2306ee0dcc50c82da92ef520c111966109be057450c887d137a06342888d55147629445bc495b84a6082ca41895b02ba286443e86d306e20b724add3b9034a363a023c465008d25569078162870b2e645918385170d24e68098186921f55641d484de88b32a8caa78c2a808f118402340af859e0e02023c047052e0a7c066834308b202bc48782d112721b3449bc93722b124e615184df085a21c46aa970b126f02fc129840d1ad5243e1a18047019a0a7c14b8459015e082c0b1812f27720b6c00f8510815f054c14f820b0e1219f4340966109be0b44087811710e202bc6aa465b84a6365451d904f04f6085c5bc40af841659840ae84df019a0a8c32d824f19ea175c4bb8599131e2b7405789f72855196e05f82531f1210348279387254911661c1820b08a60b649dc8163254e3354b30811d026a19f449c8459267a0e9a023c461008d0dd618d8b98830f2f2495f8b9a808f33a40ae829f019a0d0c105804709aa061c12785cb0b86043c08b865b02a629041ba80af196e24dc105890f0a21196e08b810f0d8a13540ae820b07060dd4057856b0cb624de0ef898a8cb707b450389728ad7256c4e2437588a65c320c3c047053e0d0c26a80bf04a64c8c0c38a2d1ad645620c3c0bf070635ac6af404799d2057414b829f019a0d0c1058143054602fc9f084df030e16a41278cf50f8a556408781170cb60b74a3d8ae51aaa27a40f6835106ea06244aa898f008e02bc20385690c460fb425c856b126e1d8450791092282149c456886d084210748f0806f1b1a1e84807918120a9283e9548ed523c23634805902f141e3cb232dc117021e137caac815d01ee082c05f838318ca02bc65b8d55131601e40b7865b147e3244068952c98cb0e0c08b82a30f8a33d42d484df01ee082c0a180bf07da166425984b929de15a42b59115143202344aa840718ca450432d92bf03822e8c9238b9898cb150c5748d5318ca3b5288ac1df0e4e261e88a8510830f137c1a18ce902ba0a5c0668987030d35567028de68cb735548a04187822e043c15193e104160b7412982310a8607b432d8247030e373c20693fa8cb708c42a18d9513d2196c26587450eaa1cac32b94e50a21261e07b829f019a082c1518383059a094c43882310a8607b40b789871aab4afc5d292c3163d261e5bd8ba117be261c5d88d4597ba16d45ef4ce986860b941a1820b2cc2058c09a811d19aa4a9c9dc8297053e0e0c6a285cb0b861b1467482250922281c1d382c306d617dc27e8953127135161059661143e0e0c0b181350262047495393b904a633a464684910eee13f422989399272355495f8d44a41f01144af4a518e121a04391871d16a214842ec84b92642413a075c08b01d60dc45284df5970a2eac5b98bad0cea2eba3acc75909951c0607287009a5715d42fc9219241d30f60ed936a9817114c6fa413d827a2eda5fecd27163d24e65fe92bf181624e461d8bf7187a2cf41d78d2a97fb30fc62f8bfd168e318c94a8c669ad7413c13d8b791ad628ea206c05f0b4a1184229840ca5574c8c1498f3d2c654a9651d8b7926fe09ea950c713147501860308972a53b3e3c94dd32304a54a5605583e2904b1784412484f8b6a213a380c7010ad12b8e3139560918b23145714aa1918a4a540fc8aa0952b1a3454a4ff383e23fca94ac8c515c62bb2943cb2b17c20e245c75283973a2dc45cf8675170549fe2a9884c95c7080457151e3a3c62b1a710c0a101562a0a699ca8514de29ec5488a8f2c0629825c6cb8d1c422dba574cb9b2a3a2f2255acd33156901de03b8ae8a4ef49a47cd808ca4db1904125526b82460c0a38ac7630e29279e0ea81e313ce059a92ec5732c7a16e24a0c941037130362ea86da865f247c1974a01981a280286ec57d2955305618f8c149f0b1e0486e40b381663e1272cc3991cb1229e05d88a69a5f006c69743638e6a0d8a3c6c3ad0f19279630189e48aa70c742a949838a2e260a4c8c3d51321085e2bc8216993f1d5464f48758e4a21d2197c69b065d18e62c086389ca30ebc728411b8632046a92cc5ff0c021fba92acef11349494e2128060981b0c7c6064c018c063002922cee92e462d7a49ec1db03c624f24e9c2c313a5097603e944b24ee0972501c03b140549065ad8d2716cd48ee1228292a45f54640f193e2a45b09044e8522b849a3cf415352159de21482906c87109c547fe3018bc0a2732c7c5958b2d125229ba51eca3d227147ee8fb87d31ba147de5b88d2716f526964d28520a3e70d2437751e7922a07049ea4a5f83fa) (q (ReplayFast.packedGroup 6 0x7e42278a6f165a17f459192390f7e2384318850b0eca2cc230ec01908ca2caa155cab10556186c58c86191646006459584690c6a2c82155cab100322cac2348b210556187c30e8b19164618d61a28f85164e2c9472185cf88ca29ba23dc021163d0aae4b5842f0eaa1d1c36b8ab10c6e2cb42348b210672560c0978b1b163e11ec53740198a4a0aac558804714de11a459087470bfa1d544b58019165a53dc2d4834f20be1b5c26a8b271b322c8c30e8619085d006629282ab1562173c598889f0eea2c7c1a686350031227e29282ab1562011c53786151646028c30b8b19040211a459085fd0eaa57e472a8b2707da569a2e7c52505562ac40238a6f0c2a2c8c0518617163208042348b210bfa1d9cb2595f907da1e3c59344698eaa27e445d8b2d08d22cac44f8b2f0b9e0c5c1a68bfc913f27e45f6804711762cb42348b2b113e2c8a45dc8bb1e0f117459548bb8c4a3c1c4fc8bed1646011c44fca6f014608048a28f0b018d0fde1fb8b2683871a2c37384712812224c44a889f1176070c9634f07965e175459787470eaa27e402384dd0dba0c5c1a6845d227127e6558845d05551846093942885572cac1558611165d0aae59582ab1e0e2cb2155c1fd0bfa53d459089f914de4bac45782ab23923c2c9c84bed887a185422a8b2b17da0aac537804713f22ac25f6cb2f17da29bc023861115612fb65978b2d1f02570c55843f7982a403a155c09503f22c8c3108b190142185459685fd12da25a428a953f2436447c45488af0b5649448e4926711fe5d04064807d0bc200c4026809717da1eac8e8878b010a08fc15582b0812b2c8c3108b1901422ac404a8b2b07ee0e468a29740812b188458c83b10c2a2cb43b585fd0eaa1154a7d8b21164e2b7c2da88150a321a2c46d91f1046223bc1c88317265a2c6c04a8b1f13b647bc58e86e916610fde5588b230c422c640508615165a17f43aa820129ea2c849278b271a96447c45688a9115e16ac44a9251239223fc0648231009a00c403a93a30f422c6c43183f7266d3c2e1009145247200c4051876d0a2a17f44b689691a964f14454807f24a221e422183ed009e3c2c55882f3163e025c3d591d10f16047c861831d1c5a505a861c5fd14e60a5482cc8ff16313c2e6a588ad112a01fc018875512da25a49df8b27164a1a2c04b96db0f55184e9d893a28c2325ac82c8b2d0c22184c2178f0aa0b31aa47c08a6f13f30a8c59681fd02861dc4292874f0bfa1d5429688af11ba18c42d49059165e0a7c58f8a0f1a4e0e0c18b90c9145a29b44fc8b30a0b30bcc807c29f163d3e060fe87710bfa25b44b492eb243622a445788b524a221e48e488dd0c6215b40938b190c422c8ca8193c519124e44033807f29824d4c04b41278ada07f428a83b1014223fc9339741019201342c585e1006201f403685b9118247443c58085279e049c3f34f19963218845914f0b8eaa17442339583062e2ff2783c2f305422c7a778c2a116593b561ca8b1c9cd70a5458c4e398c0a2c6270ad2351f0137860fe92e502ad374e21294d4944b4f2c90a45c18b82289212fc5e104bd37369ee93269b5f558c4994d31840634c26c6cd55174535ae0db8cef1aa659ec6d74d55808e0a8cb8e8b7c94131a645044ce9ab0e2b3266ad10b0f3640aa480c581120132dea17929a82cf4a4494b80ed02cd0c962a18de1064a3732632c03528353066a6594d1087a53c2605c6cd085218e2603c5b521212ffe20284c8970f01b46e84b53a99a3bca57bc94f170105760ae84bb1e0d2ba627495ed09c52b869a0963115fd2b76039928d29812b6e3b6877117c52a8e39d8e3894a31a142584a41862e0cac1524a0f96564afc58f412f868a04bc14f831706561194152c047054647dc4f78c271ba20a9450781fb1741283e4f78c27054a154c5d0884d18b504be1958297053e0d140974a07808e13a2097c46507060c5c230924123ee04bc6aa860513de16d456f868d237127be6e98ba4938b2e64b158b9c92ab2ed45b98b9706022b0a4a8d5d7174524de29891a0896f12dc55145a3980e2e9a2a6c07f00fa430a105cc1915ee04b456d412f808e0a8c5678bdd17c64c445d140478a9a011c09781e506864a62097c047022a168c128820b052e011c151968f13de05a409a84290a62137c36886cd27da114c09745a3808e04542d1465b836625448c545a38b4659641058297008e4ee49f682531b1e25522d1c34f2bea118410583430a6259822b5c7470e9e1caa2a6c115008d079e8cb9044808f079c023801083cf011c1a181e704164924934854d084a4a722a6c46508c20d0c32d804702d2045c105815312c201e414f816b026602fc2b5854d0b45196e023834302d2045c2328461070615ae023829f041602fc2b5896100f2357c2a6d5350a9a554a2d1cd551e1635c22a6c0d11965079e0238343041605ac9248461181611942308343008e082c14b816b026649a41298757008e094c2d18557053e082c14b816b026649a40b489c505b20b440f3927516a6515c6c7893683cf15642a6825303ce10b46aa8d8f0e12196a4e2c047053e082c0b581330db63c0c6aa459d8b3a103a35ed2af0d7926f603f96d8931f17846954977a2ea3c6420b918892b7124417049399c2a21c23a9d10915d1116602f842704a510365d58b73172e2ed45908bff176d) (ReplayFast.packedGroup 6 0x49c59887670a2a54fc45688a9115e22d447788dd10a656f458f809916360ebc18e868d2aca1ae414a8ae328522c6204cc02116560efc596845b14de54fc45a88532b7a2c7c45791c9115249440fe82e7052a2c642b2860524ce23fc050911f00ce530c04c80c688b709cc2308b2084e70084595812716621d9c1df8b2d2a7a22d4429845b163e09cc37a445b853e116a139c31700422cac0938b310ece54f445a8853028625ac58f8a0f04e643241c18387165e1a6c58e8469acd629b438282490e860cbe651832e88b70084595812716621d9ca9e88b510a622bc8e481fd028629bc0368565052a0f1c58f8a0f062e432434483830482107eb358b1c878f1d9c1e38562877f008459583bf05422ff21dfc0211656049c598876703fa14bc45a8853062e0efc597877f054629bc0938b3100422cac0fe814305422c7c22d90c8877f0a8458f831f004244d215cc8af038e4c12093c0211656050c00c896b077e049c58f92d1116a214c15c8b2d227256f48648b2f053b0a745f442b9877e00845958127163e4b4445a88530eea29bc15c8b2f0ba224d4507831707ef0e0c51642b980422cac09382f3163d049e15083bf14de0084595870903fa2cb43b892eb115222bc92891c911ba049c14a8b190aca1814a1488ff223e499c2b694c30bc25174400412780422cac1df8a6f25d622bc46e91c91152494445a8771077607f428a896d12d20ebc09193e5052a2c6430294290d1e028488f9267163a1f5c093835b05710f1e0e393d0877f0a7c0108b2b05462cb43b8953d116a214c0a1801912d62c7c1398b2f0eee18248648751053b1bdc37c897b088109ce58f80212d522caa010c27314de0a7c010427388ba0efa010c273163200845938125163e0f1c537829d08ba2c8403693cd0fa24724459429d80422c9c14e866107ee2cbc1e38a6f0f0207ec1398b1902860c5c864869b08ee19f45908b31083e116e3b480190ea225ac1e2868907062c74b358ca30e0a0924197441f80da5eb21fbc1fb0d160c7ca5b43c7853a0a8c5968021164e11ac5908b250cc209cc58c83c708b62c8c0928773015627940fd841f0ab6053c20d888b09490f1e2358b2100422c9c1518b2d0ee609cc58c81fb078e214444097830c690a761fb8a6f00422c9c2348b2f164a09cc58c8c15163e0a8459682ab05390fde2348b2f164a00841fb446988d229bc2358b2105462cb43c08021164e00641a285bb091a287c3a88b1b09e61f5431a44f3828613ca246c5bb068a11a45378143091a1a6c3628ed709e70a7c279448d88d229bc2dd878100420a8c5968b2702860a7c58f81fb091a432437a92fb2651123658f85c30b962c94593801912d60edc3a885af194625e45988b1d074e2ca4246838708e23b922ddc34508d229bc1518b2d0f0209cc58c8143003225ac14f8b1f03f616ec86483b70d361d4436b85a90b96170c2d78b3119462c741c38dae8b7711a4537846b16420a7c58f81fb068a09cc58c82a3165a18143c08021164e049437a884d112a00ac2d4841914a21b5a234c345077e135c60643bf964a09cc58c8021164e2c84721844f16450aae050860512fd09ce0108b27052a2c7c1398c15164909ce597834505562cbc2ea84d7077e104c14b8a6f052a00845938477181a3a6c342869716362cbc58f8271024a25ac33e842f0bb2449c76b806308d20d4413190a704b6202c3ff87911b2209cc2dd446996622c7c58e83a7070e43fa1dfc2ab052a2c7c0a18317063e4324597869b08ed0aae14a8b1f0772050c00c896b05560c5c18f90c9165e090434d87812b82148491785e912f6094a155c021164e2c8414b8a6f052a2c7c09293cd0f9e213435d829b85322cb2010c29d0b9e050c14d8b2f08c607e4036844f165a2c8c051860300422c7c2858b310eca0d2c7c285a925d90086978802107da57ac864429b85360a7622e8b2085370a7414d8a6f012a2c7c77886051cd50a6e1518b2d0b6a181458c82ab05362c7a155c31f23490a7614e8a6f05462cb42da82aa853b01b40fc8095163e11a458d894f077e2cb43e8829d239215968e08b1888d3025458f846908f708c4a464469812a2c7c23480a11cd511a604a8b1f03f201b44bf80c9165a1edc14e925120b102560fc806d0ede0c7cb619312803317f42348b2100322cbc04a8b2d0546185430b8a6f16462c64051847b156201b40fc92390f761edc3e7889524a20efcab988ff16362c9c1189559062e1594a468b1e88f7025459686171632185459182a314de11a459085fd0eaa11ec5959619164e5e0c35f88831636207c309447b812a2cb430b8b190c2a2c8c1518a6f00322cbc2348b210bfa1d543b693812a0622b445488ef24a221e447f9341054208c420c8b1f2746446a04ac019165e11a459085fd0eaa2b7c47088b1110211ec537889f15620254b158c89164e0fb4a9b92eb1655227e23d8a6f00322cbc2fe846916422b7c47087bf00da07e44bf923901423c6223dc019165e11a459085b50bfa011c55882ab853e2c7c0fd831f005500662348b210bfa00645958637165a0aac023820f09b629bc44f8b230146142c598876508f6417c2d48dff0c6256b4593447b808e29bc18b834d08f5227e00c844f165518d622d8b228c3b028c91c855b0f6d0aae15585a9156218dc00c8b2b08d22c8430e8a6f00da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eba4d7c4172eb125b62098a228d3b3fb47948fff0bbe3f8c2bb807f244a4c8420f87f10e12064429891ed0a2213acb6c45238832013c01a8c650456244c9b8852303f21fc43b594712db9122634e848892d74c8c79e9697255525a610f947884b70d4c12d49359c6a3982499c6cd120122ee1518d8c8ffb1ff4a6142af8dda0abc9d548b3808e2b0a44fc28304a51b4e08a820527d9077e0ed81df0da5202e51e90fa842308441e74801989a038a3eacd9d20050eae1d783ab16e11eee0c292848957117428841418282258a238c47109564b4225bc67d096e28b23d7c77307560c6c34694230d751de633e83451d311b5e4bd8a1e8d7f4ba43fc87b30fe247b401d85df00fe10e4990809709d635f2261c579007616ec3fa822a86f70dec261400b8016018c90042618046005413089d08d4712744d746a192564c8a33dc5990c6b1604a49461783360062309d4c1294e5324a1f8d3b28d5184621196d087930a9c1e482528c17407c30587f10ff247b43d9885f21f2436c0218d93082643a47668dcb21ee43cc31d853118323d72305d01f1eba4ba487c4609809e105cb6b45d39132073ca6784ae8a4715cc9b984190a45173e2b98419009e31922e3c419294d170634d8e988b7f169402f892b0846103a2ddc07d239e1ebc4669445012e0e24a4e45b79e2645bc20d91aa8acb160436684a52df1158e7ce9023093240a22adca6b15da2b5c9ec8b0e8a03054c3bb85c30b9644ea279cc8318a62ab49ec8c0489831d14ba744b782a61702252c7230e3a1f047be4495a55647d2246c243054d11de15384758512094a235c4b703d9116e05a8a18883f00ec6c39224800f001c4f143bf86965caa1bcc1e30981063e1ca818e866f28bc75b432d9e460da214dc119008905f68fa82a68133094404c412782ea4bda010c2310a86088433d401980422ac40238a6f00322cac0938b2d065a2c8419b8b2f05362c9c97a8317069205f458f429b824e2cb41968b21066e2cbc00c829b16550cde1968b21165a006459580211562011c53782df069e2c6c97a8b27089e59fc591432d80323c1a14dc44f2c562c8a0bec84f0d75049e00c846316550266127901c80330084558804714de080428a896d12d20064596809916621d9c91988ad115222bc45a88952392214c0938b1b05362c6405082a1163e22cc49a93670d120c5c18d8b2f0efe1744592817d164e1a6426a86dc82fb00c41d7812d0aaa4cdc05887d708ea013c0be429b80320a6a093c127163e0084558804714de080404c8b31246622d442988a924a200645968525066e0cb414c8b1901421a2458e917f2cd609541188278865b0e0c507412780323bc204cc019165a14941508a0f0706026424a8b2e81330084558804714de080400c8b2d05422c7c96882991632349c18b8525141e0e0c454925112d61aa418d8b1b076e52ec04c82530462376c2288b2281331de42d485d30b7e171c464913b0d0a198495840198132006459780211562011c53782010a5a22bc46e88a90c4a14944b58127163e44e4507831706360e0c58d83bf02660cb449996ad16321984a8c94bf0e8a1a8c89d432d8e1216d42d585b10d5e2c8458e8b1f07561dc428a896d12d20cb4305844d16450cb631385b6824f02643848019165e0084558804714de080429688af11ba472445492510ee20a5458c856524ce028488f94290bc2031c2d885f900624df204cc12716362cc40108ab1008e29bc100852d116a214c45492510ee21454196841f164e1a94aac809904620de4a8b873b20b1107e00c8b2f0d16049c58d8b3100322cbc0108ab1008e29bc100852d1156235445487710a4a14545928379163e283c2808b1d07060efe0108ab1065a011c537896d12d21a3cb35824116310de61888295163a38e4a13412780422ac45988019165e011c53782010a5a22b44778127164a0e0c0108ab1008e29bc100866b15321bc43748ed5163d049e3468b31115222b447787710a2a0de458e94270c0a049a1bcc02115622cc445688ef008e29bc4b689690d1e049e58c8b250cd61bc414a8b1e80330084558804714de080429688b510a622a444e8879115a22543b886250a4a25b44b4896b00322c6c0938b1f22725a5418b8383077e2cc43448b1d0d1e2c6420f8b27026a1a6426a878f1b6a0fb41bc8c8904c62c8c5ff842f0db625ec93495d8883f2c942aa80b108de5bc459443bf80422ac40238a6f040214b445a8853024e22a444e8019163618942929139164a0c5c45688950eee19f44ce8b2701621414594412780422ac48f780211562011c53782010a5a22a444e88b510a6006458d88ad112a2cc41df8b1d0dd2049a1dfc02122ee2ac2093c02115621e0c029820d075e1dc428a8647164e1a4c99b88b907da18143018b1923ea2c8a00cc02115620cec969869b003202641068053059a4ee200cc02115624b4c00c8be90dfa1bec5928b1d1652584c4868db5164d026658f80211562011c5378b310d121a8458e402180422cac0fe812716621d9c1df8b2d08b629bc04c8b2f08ee0ce4296846b116a0a541208853163e5a543448383083d11de0108b2b028611dc58f90c91a4d11de14a846b80422cac0fe83bf165a116c537852d115e23748e488a924a222d404c812716621d9c4b6896916321814308911e8133008459583bf165a) (ReplayFast.packedGroup 6 0x15fc01e822b0ff21fd446687b30fe247a490b848f11e500460cc809900de00440db8c9d19320b54aa58cd2833302641698010810715c49ed406f836e0044037854303ae020c5fd81991a22346c675841b14660b4c67741d780de52042a1804d036e00dc008823103ae106c0f480bf00e61ea4430825305a60b544898d1f0d4635fa0f4c1b700de520400881d703d2150c11883b9079107a62a180370c4a2ca20ebcd7303ae02fc0f441d783ae07a6a1a86251cc224d462b41d78a861d2c0eb83b92a5e485c20984171b6e388c2298d0a813301bc9874011802206dc04c8bfb19ba010c11687f51a3633cc68b88cd0e2647ac6804099836e004404c8d7903d2106c66641e9944606da04cc011036e0ed41dc80990bb217841348d4d1446106c6534099836e00f4008809911a2234c42f87fb1b9608b464e4099836e00442b8806f0a8608c41db83b30bea1894a1a846504a60c5c1a282a4802301bc0db8def1cc224d42bb8d73008608ac3fa88cd24c2399c03785430462094c6b983b317f6315c00886250a621b3c520943480df004403784290a62281ca2a406f8132094403781b703d200f410b86a91afe0bb4a3d857b28d218fc6b384971a7d07a666e809980de02645fd808304a20b7204cc25103d2160404c81b70a8608c480e8cad0be61fc48e8879b042e288c20987c50bae166465c8a7305d232a4a3494771982126464c42178d9a00420f4c06f04a202640db8cd30f36125c660946905b9026612881b70a8615fc11883b70766407404c81e90b02377400886cd0852175c2cc8e27082e306c71f41e980de51ec2a18231203a06dc2af83b50be61fe43d98099077207a4137821700fa36e210bc1b70be61fe43d980430c12024a0f4c01108520b9402180790036024c9b680bf03d102662a18231203a06dc021806f076a0ee49748a230ff21fdc3fa8413082e00443d98837119a026421d82e528f6085c2af80bf00da09bc192801b26da07a60f481912c1d10ee2c086cd0bae24042cc870923d638620f4c75d03d251ec2ac87c509aa136c207849e864b0ee41da807900fe09bc6f485d90abe33d493094770d521b341924217876a0ee4049807904de157c67a86cd28f5026697487f90f6606dc2bf804328aa02fca6892171b6501be2d481b7076a0ee41c1809901ee0b3403780430afe094421d822b0fe21fe48e888210f66515405f80470f46288c90b809300f2099c6b582170c1a329a247c1f3091d085e2bf804304561fe43d98dad042e23cc0f994488c1b150c02683b707660ba49e7823b0a8a151c3068c57056a003c0028a0300da4c0c56c47a3859a06dc2a18bfb1a36324c6758cef131a07240088d0519f650c40d98f22891f488496d944511e652743b297990fc2490a10bc57f008608ac3fc87b30fe247a46d68217288a4ecc479443b836e02640378a230afe010c11587f123da20848e882cd0826150c6e48ccd1bba105c17480111c4e4f3c6fe85450a8e393415a80e90966123c007970d09d610f421d8e3a80df02640db8cdd00de182605f945480df150c64e804d007a0ed41dc806f1af23584b1396b50826105c21e8cf91ab901be2a18c9d009a00f46a68609289215ec3d687b52a2a1e8c4308413082e01bc1f580111aba050c24b853109c212cc6b34609807a150c64e8d4d1afe013403e944905a21eac3d68d4f0f460f643048d670022357433dc65128650796259970c8133079404c8251036e150c68f8c9d2922354c026814f1af215dc48e87c90826105c6bf80110cf635720f2c1b70afe066491287f90f6652a40eb81e52d1e0e0c2d483b507722e1c59882671d2651525c3c79b0afe48943fa88cd0ff21ecc3f891e907a60ecc90b88f317d23f9c96d944513c618143b28b870c62552c47087e3017e283cbcc4be997d2150a5c3c57f244a1fd446687f90f661fc48f483d30a861e6c4798b8717d333346a0804d01fa5c5a5c3cfe725b651144f186050dd21d94318926524e52cc60db8a231662104c00886cd28bd2cc6694954b1b75190638e87230c812cbe2599498965b1ad4a604b2b875e1a346bb485d87d221643c8885d11ca19c42a3928087cb372c43087a910ae474420d858b009a5334a618da707ca3b740394b29883637aa592cb251ed52c9e773819b1d0123d6b4d88f52ac92c967ca87131f252c8e0fa94b291cf239c2a48d2a95bb10640278adc91cf15d433988e724dd032e1ea80ca9643106c1288fd4956307f4a7e4aa1ac0a2ac21bcc87d1a4658141bc852093ef181413f4969868a1b6a43dc44310f64d62412c57910491eee01289f68acf054c3dd43d987b225a20efc1dd03bd125605d84948913159c24443798eaa0de2462caa10a4a231258fc1f71fe502ce30d80b2963b080c2928ab7008e472a58dc11518991e3600a8d2e86b70d6c3c64b19a47e316a4e9c22513a52b5e2bb90048e23054c3884ab187663eda0f5c46103d527de00d89f693071d9c4c147d3863a1f4a244c55909112ab60a9913a94df3cb45118f5e94d722a492888b507621f9c13f811d270926061958f6524b517462e88345130129960fe923294a30ebc3b1868d0e8128f615c934e936717344d94a0f83e207cc0fa8a648f87011c9ef418f873e063a06ac0d50f86064a4fccb87208527965d08be11b9a2e3a4e8d27520be17aa34ecff90d3a)) (q (ReplayFast.packedGroup 6 0x47f464543fb8a3614541fd845d089a2d2a1fdc51b0a2a2d142278b4687eb113c5d44041808233da086c64b01c25d6a020cd0d01d2010446883f51a25010668c80e9021a01042c0966c821b03a428b85190c7e19443298d0719da0384243888707f6340a020c7091a32010466c80e90866344c16c8cdf02a6010c2f98a070fe2176443185690b361664672810d19f910ce3848d190aee03a428d85170a2a14c4282871d1a06293463785f1089a254c631815b0b6a32021fdc8730865010667b804101d212646838d0d0ca214c41fa8d130852160446886cd0e3a1c8c39484df0c12054c25a874a87eb3464681843323da215c6e58c94808333dc0208d031a3209ce533843281d303a468c8d03086621dc3fd80e919be03a459890dd192903a6074851b0a2e09cc27f83f3889e31a2139c515179103a607483f51c06146c71994cb10ee1fec2f98d6e81d32cc41fa85750a3609cc07491dd1bf103a61398b3107ea15d428d803d090212741f980e90ca90fce28d8866821b146c28c83fa81d32cc424e83f304e603a429886150a2e1454224804702c2005c0868117016a1d7427d8c6329d2144495184b309aa11448f794bb0f8a32046278c2306360672224c5310c2a302425984488c2b146c28b851518ea141463744498a6247d4224844b0c2a1f342b5802f12351f360de81cb039a14546338b131636114c55744498a6213a40de81cb039a1454066844909f21ddc6338b1316362aba139cb3107ea1c4c1f9851b0a2e07140de81cb0e6614542988b5104e6317c5818c6f0a0e2d2c080819f0fbe1f743e7884b02aa01b4554829f078a3112139c53107e62cc41fa8b510a2e145422982730a0e2f62139c5310e2614545f4827302021f345d8806d151509ce1398b468f9b07140de81cb039a14540aa87cd0fa21f748e4819f168e0cec53a4be98a2a2b325a8cb510a6219ac28a84d517bd2d4629885190a2a2f42433d1dd1c5d19568ee8d3487eb384472d8b310af60fcc1fa8e290caa393c2598e3d17d2350c94b94e90ab2302427d815f0ebd1956598857b092e2e1c71e43f587ea105c66743f5966215ecb738e3c87e7104c1fa86550852108c6f98e09196a0fcc43387fb26e6356232ace0307eb19541fa4b3396a22cca32acbed08262cc42bd96e71c7a15ecb73803d1666215c43183f31c350fd65f6803d082619542148e251cc6332c599922907e91956209865497db104c2118655966215ecb738e3288d713ec23544f98caa196495184b509f214825f4c49d170f5b7c90993ee90bb15ec42e4b51a4520fca17bc4cd0f020bda598ce6d1662360259ac03d166715dc42a4b319a3a146c5908e4087eb146c28c804f082e0fd2594c51b1643532ca84887687b70ba41ed44f590f22274221873709e92c6e036833b269a0552582c6e9185117a62f485f6954309a455086f10aae157c0998d0e944b141c5124ad99d9e288c74f4ab589ba3032551c6bb2bf632220acc06d03f222b445787cf23920564539c1c7067529061a58ee0946725ec93a40a981525352512c93909c128662f4815a941f2ddc18c8ac6940f15e459a4a0185160a9a30fc61f054d26969b9900a86c305cc1b0461f8c3e48ea4d0d1d92939258e153832b245d25265d28ac11746253c5b846a7803207d40f98a7e86f31a9c290401180220de249ac0111e012006008880081c70044071414180220502479c01112c5129600884a48acb00442b2437b80220dea147c011051d239e0088a2491a30044605459d802216720aec01102b9196e008865a81d7004407548cb80224952464c011134919660088658914b004458d487d802246f243ac01119b52026008918a8ffb00448da47c9802230aa0f5c01103d51f060088f8e8f5b004478a47ab80223c320d5c01103551ea60088e8e8f4700445a8472780221c9a3bfc01110e91d7e0088c1c8ebb004450c47578022304a363c0110d8d016e008805a8c73004431c40a9802202a23a5c0111191056e008815a8e93004445245f7802217da378c01110f9195e00886568cab004432a46cf80221f02351c0110ebd183600887568c1300443a440f1802203c22d7c0110b5d164e00885928a43004429041ed802207b2235c01108d517d6111826b048a10ba2ebc1f7279249340d045c9809e24722d1c0112a9e195223fcad10b6a2b3a1d4c21311950cee0fc9354860b19f41a78e9885bf04cc1d492d308fe0ea412485a30b920ea419d83050efe011c00b94bb0cfe25243a8867d05be25e4288813308cf0814b4c433b8d360cec2e492d305a2119a2e4c3a9008e47522d1d2d3059e1a6c1d4833b008e119c8ea457f8032116e6eb85a282271e4c9508026821b004408681130352116a2a1c1f12ae1123ea7a85b5154511a6aba94050de110ee33c86810ad10ee62ea892e876f1c4c47343b586a2523a057c0af074d0c967e683251d150ece2bb880911bd0c967cf832527ae3f52192cfd30c7610a41928fd70a6211b478f843d25d23f4465f87f0864b3a2c7e683250826106c20b8b211faa3f3c7e983b30b020b92192c3251f3d0ece15182510b32175c36682e4864b288c7e642ed82a61a6c23442a588a62cca137c1f90b924f32116c3b11341085e72f902a83d3162c3fe41d78d6a1a720dbce011a7101de50080771609066650795d11569026634691c280df) (q (ReplayFast.packedGroup 6 0x492c94d8f02827b54cc377813d052a1e143de80471346269c5408bb1176613d45ae4059896653a427d94330ab2249ca1880590eba21f24f6c6b52ad526660518895091525362cc89268c83190421645c18baa1702499c60516b51e2e58e8071167d1b8e298847889eb1a3c97544799dae40ac8858a231ec61b8c893824f20ee24cc060902b22524ba43fa88cd0fe247b42bc804d043200c48858cd507a6105c88e85df00fe1b44a65922323d610e43c581710c06475c23c84f511ad24ce8158f6322524ba43fc87b30062534488e46e392661b8c81549338836442a371ca2322151a1e34386e30cc61d8c1f99458924f109caa141a7834e06b40f647ed8aae1fb248dcacf14c22aec88f8acc8c1317dc304944e91f7557c5b548f58a1a0062468c4a7271122f62fb944e917730042f248b9ad3a2fe225ed6f1097a48da443c2a7049e16b2439d5d926d626ca433cca30bed1c7e8e888211a924f3a368c579083d18d67df8fc91e3a3a2431a8fc708361c7a31ac63b1d121c7c20984171f823f142cc86350da249bc43087fb25d23e723f4c4d314391c7e5118f9c8da316647e184b30a621c7c36847e7807a00dc0218e728c6b109c31a46d1a86212cc00e87c90da2137a3efcbc1158a0c7c5cc47d983fe07e456047d7824a55fa3e8c71d0e46148230ec12503f201b430e47cd84aa09e23adcca324e9188e2d4819c8bd30e84b8345e7872a1ef2071c75d01c516568fa846c830317a44bd4055ac3a0152015c453052e06040154369974236bc5b341eb97ba4afc5d1402b853e17f43aa85a9008e0a8c232824f00562e8c5ee8d27257e0c5c45d8f7f26e900ae00c8ab729fa2e845669303187200ac18c8db1062e2fc45bd4181854611942fe85a9008e06045d88ac315622eca0c0c2a32a9e033c0c880bf03021d6caa9953513fe32ca0c0c5950546011caa780cd019e188c28395570bce060412782512c5a1b3460495590f9a07ac0d483688f9b0a8c628829b14111d463a886c724da094a12dc5e104b51ebe8ae88df216116763a686990b39055e0ab8a7a8f2f3ea424e90648e972a3c53d815715151d063fb85490f2d1cfe5618bb516e636a45d8473d841e27b22b2c6cd124e33d43e285648e73584c4cc42a59e7a0a92399c53b04291c9657492088e3f1114204451d808e147415346cf84e219b44a6422d850e5812020c04104591ae60208a508cab0104535465180822caa325c04111e90f9602083e4838701040e1462b80821eba2e9c0410ba518560208ae286b701041ad45f18082498a158c041056115d602091f08a370104b4d45198082382a28bc0411c5914560209426896b01049e9448b80821f62243c0410fd1073e02081ce890301043eb446980821f9a224c0410e8110ce02088fa87f7010445e43f3808222e21efc7250e3e1482139c0951741072e33c81ca839b36f489541c5868a28b20abca6103fa055c456852a82af01040e2868d063a048c3b681fd0f9e20b447781572aea1ae407b82a90cc20b8c1d0839f072a0a8414a8a91003229f45468a7927921ba4458822c838b29fc18e81232a3a4b446f08383115a03dc41688ef08d106f60ce8de682cb16043678568821b2edc548806d15a503a62c085991991010602084ff02c9010602081650a36145c1f940418082059428d8517089e14345a4404182ca043407486610e72146c28b81c50e66146402083830e52113c6388c6d1c922c041a189de80830594298810d1a7a15d402041658a2a145c5ec851502ca2f220d8c41b019105960868041096a059424080412dfa12647178b291ad10596282816501d2146c28c851508de11240d88b4f16960fec5a6848b08a218544998432836303a42828041090200f4330873f0e721ccc28a81b118d631ec2288c790f3606f40cd8717120a23746b18273170e15c431541bd821a0104240803d1a6a09cc6a141b1821a010425a851b0a2a2ef42408041033617c41ef84490a0a11440de810d0902010407481b1090e1fc449991ed2dbe38dc20d8cbc837b0104240803d01d2198439c851b037a07343998d631ade35ecb5a893323ba35d438b841b240517c62248515176115d60cd8dec82cb05942268191090203a428b85190a2a141c28796e118fa31dc2f884990c2a23442198e632dfa10542598e2888670104240803d086638dc71785752dc918560208481007a10cc71945f1821a0104240803d086634d22cdc5e104b9122e086848101d2350cb7e848b1cb62cbc4688e29082a398a0b2c5170a2a146c2838c6e821b03a416c80e9021a141c168970302ca00620e5c68112a50596086850502ca03dc07486610e7207140de87330a2a072c0cf87e3120e1c5c5f041cb82ca043428385150a0a4a1a086c10d0a2e14540b2851b089a31ba086c5170a2a05940868b0b0a3631bc07b81bd03960734631845316362aaa086c1650a2e145428d8c6f0a3231f4074942b0cc21cfc39e87331b6a320408684d318c611448a38c7e821b03a4a15804105a238cc7238dc72dbe4794086416581d2146c28b85190b36083c22784ff18da133c09a81648b37146c28b845d089e119429884ff16023174553806d198915d60208481007a105459944b59a6a350c5948d20890f38cc5948e5a890338440208df916523562224c44d0a3614545de437b86f65c4ca504433adbe) (ReplayFast.packedGroup 6 0xee61898acf09aa5bd2199c1b1062647bc567432983620c4c56786a50d322df45f1966f23de2e8a182c1b106262b3c8f78ba3060a349c35286992afa2df2182c313159e06c428e8205022a04d45d1968f2a2e0c145be966f17c506c65e58be506520ccc00c81b106262b3c2698317279222d4429932724962e8a0d8c317065200643b38313159e011c5468201026a2ecc29788a9115e22d441d91c910a64c9c5d1820d08e2150c0298b7d17c61a3433592b302c60a5407b8b69111a02840d8433380322f941898acf2af62e8c5e5833f0ece0c4c5678047151a080429784791152135441d8be31e1e150c5be432986262b3c0238a8d04020ca418b8d2717460d341998be316fa3c3c5e5432986262b3c08a813525310c4e1dc8bdd077e2f8c1798ba3067a0ee45ee83bf17c654fc454925105e62e8c1e18a8d03fa0ca4b958be507fa2f2c21f941116fa1a1439d813f06264734118899c87fb0ee45ee83bf17c60bcc5d183292a7e22a4928873102860c745be8871239a2da423d8bbf07fa54c4283880c8e630f0c54683b917ba0efc56d8be303fa2ecc036815927024fcc18b88af16fa47248e680c901422da223dc47b1bb50f0e1e1829f17450f0e1dc8bdd077e0bcc5f143bf86520ee45ee83bf053e2e8c1e1850f1aaa2f9409f892529ba2e421e1cd2717b90efe1e18bb3151a01b41dc8bdd06521cc469383c717460efc5f2473187720f0c5468bdd176607f419483170a1e2f943b39233115e4724b5e833b17460284b608b7d239a2da22f4c25115490f0e2ea869907722f741e187430eee1e0c5f28ba303d6349c1c18387062e0c644ab43c387722f74194892f062e349cb5e8ba287731434194c01907862f941948ba307722df418c95f117950ee61dc8be307862f9400c832917464c9c42588d5109220ec42887e3274207d21dcc3c317ca00641948ba32c1a2f2a194c3b907862f9400c83290f7a0e0c1ca8b9102e617a45be854310821f8c3198bca8bd300641dc83290f7a0e545c8817307862f94374838303e217a45f182f717960a7c33082d9020218cc9d98a8d2b2e18d43ed82e90e620a54928899d91fe2da22f4c3c317ca17a400c432987862f9400c832906822df45f185e9ac062f2a1dccbdd07722f2a2a1c99d10e10ee600c83c317ca07c45328101115a22ac3e787dd2f322e4400c810107862f940f88311072a2df409185431c26055418b8be31db21e0c546806d07722eca1e1c019078617a45d1877b874207122f4c5e917ba2f2c69392cf062e0c645c88725ab1a2df22f4c67d15d10f0e5e5872517ba2f8c00c810107862df418e8ab50f9e21345918b2e87871c945ee877b17c629b400c8b310bd22e8c9ba83c296631bf4abc95770f2a14840c48290965f59c45d1472597c629b400c81430a4a2f2c08097a7115a22d43e788532d522e8c55a8b7d0e4a14145ed4ab5863a150a392c4eb027e0ca443896130e4929b600c86a50d322df45f18123063a29b45d18b23109a1f3c99d8bca94db1a945be869900320e84536965d17b929b65f1831d02462b6cad48bca83eb00645f28ba30ed225440fa8b91074e1ba4bcc935707ba1c5a4cec2a905764d5c5c84471939e272c348847092af2df45368b9088e30e545c842f99746405c4a88383062e267417c957916fa0c6418d8acf17c619f455a42f9862e0be40ed81dd031a06245ed8925159e49a495384dd1ada2f8c5e5831b08e22df41f68956924b0c7c492499d974600645d98b2f03b6267456792fd124b0c645f1892516f92cbe5d1957916fa0c6c0e28be2933b2e8c3ba8bb303ba06345ed92ad1a4e22b418b8895133a2f4c5e5847101620fb45be96150eaa0fbc2258bbe933b0c5cac68b7d06362f8c3bb867d13392cb61e582a696570a545b045a38a2a235a078c0f10b451cf69348f9b0e79257647f93a904f91cbe39781c72511049e09387350fad1c7638e8510917b3c24779409b8136070490e82928f77194c49a45c1a3064e022b7cb5916da0e1c5ad456b869e30322a8c3390b8104c6098816289f315bc59640cb8436032a147c283051d12fe00a87ba81db03b425f41df83a2077a075c1dd01d512262a88488899713042b584f909c6132c213872b0b0625723c6c4291179035603d80d4804b00943c6415d8442057230ac6290c292c661dd8b18894b1604252470182a61c02075c1d101d52ca64338c610bed0c3615d830c86d70e9c1b582e094af1ef452b44bf897e2fbcb534b1389b205a22f2ce830bc909be0369787038e09ba585d32707164e4c3194af787065972574c34505ed2b8e2748aaf841a5982555c09d14052aa62ab8ffc954f0a54125402180423a62535c0a107e3447c97585a907e222a2533c0a103fe1dccb4a8daf109216a41f8d25107e2094a41cc6050f6e1efc92888e113ee08c441c4a51878a4c5c6174a4da6463c0a50eca9115a62edc5f28af717cd1f9e3f3938723be3a8a504c5b3174127fe2c48082924f148493a87ad0db1168e2d1849281e3564407841e5884e0792484c6870fdd05660ac93808fa72deca8e8b708b3b2dec3e98bde8a031ddc991859d00425b3a0e2c67d0a02071243ec76f0ed62e8a3c2c76912125dc20b5cbd515a22a3c5da861d178104f6106816b026a078c3c287bd008e11b410683cf0e8e112c0ed87c110fa04f408a978890fb)))) (q (q (ReplayFast.packedGroup 6 0x59411687ed0df2164a116c165008e005c25241658aca09447cd92690956011c31d824f12020df4116816486fb159412886e6845b1d3c2e182d1002e0b641be9453045a16b421741658aca094431d89010b863e6c023801702ca1eb4443856504a205a4373c2d9027912ae373856504a21bdc925938924d2171402380170b023ff408a82d90dde12aa37bc6f70cf21b9c08b810f0aca09447cd8047002e26cc1279453016624fc929802c8def09442b286e70baa49a42e28115008e11742c0946f002e3ff428846e784a21b5e2b281688d9b07fc1018a8a86f751bc1bd468f91ae475a319cb0309ee2c422b2c4290c7618cc00b85648c8f20e406344f78c0613da319c4290d9a1f0a2f8d42b05b5165e2f484e289ef1dac31843a98dfa0e7451341e983d223fa1a0c2f117922a1409384f7068200641d48b2b0ee22b1c1d880a1178a26d44d892eb240a05cc5c483950d1d0ea609384f7158e2a14295829516c2028497588af23920cec5d54341950a13dc1a083a9024e29041cb83a30ee2104c56381f90d520a542958b61076218140508ee9223e4bac2b68bcf17122f1445488af0dd249441f991c911fe1a4c0f480c887530bc45e4434185e22f2409382f10a1e397427b8ac703f20a545b08bab014201b486642f18a1a2a14178845d17550bc627b8ac7003207c4b92839506820ea4093841300da113c5e7876517122ee41d681730c06028c30e9239178a1edc26689810a2a120423c82f116ed13de2cb88f5024e17c436984f71cba2a145e78b8917921ba4100829516c218146ea82df16ee0ebc26a9233178a22a434983f28be300642cbc59723de2f3a2cbc20d0f06049c3b282df0b2e0a545b0860516ee2a140f980a109fe113c5e380f102ea1b9c6da8e511789165e0938783041a014c14a8b610b2e45dc5c445978c0a0b7c3b281730dd2191c5e481f716ee2a145e280a11ca115ae26e856a8a871a3418e91c285730804a9e82b9149d14ae2ea834b18691476a9486ce85d70bac24043e38e5a1cdc31840d180da0342105cb971752082c5db8a81175e028c1f14509a6822ef20dfc4b3037d12be5618019172e2edc6188b0a82af055c5474487963e297c678447b8df21bdc36b416582ca1b243d840898112112a238d2690ebd110e1068a9a887f10fc7628ec8887f105c20d90e088171abc2c38da28813327c643859687fb0e2c53343ef8192472424343c3941e2e6a1dfcba1264e2f821bacb7506ea2f021dcc6030ee24f121a3c3a10f7a4e3a19fc00f04bd0cce17282db0cee0b12197cdf70be650847ef432989662224a1843138dfe1c0c5194305a932256a17cc1730dd217c2108c7832d9d07d651490fe83d74afc95e8c492e4631620dfc4090816156444441b1874a5baa0b1d24d2f3104ae1cd966b0576579c12491b70e0a0cba093c12b159e06c45e981bf17ba049c345816317ca2f2c5328c150cd610fc4568ba316fa225418887d717222f6c4a285070031058e0d88bd3024e1a2c0958acf037e2f740fe85050a562f2c5ed88ad112a1f5a093c1b117a604ac56781bf17ba04945f181eb0032058c5f2850517962f6c0ba9711255a22b44548895113a049a0b1cbe303d600640b1812b159e06fc5ee8767279222a4455883b0fba23540fa817307121ba49ab89451be24d8c31992110c8619c4467922083eb06c45e993c9115a22543b3878317220d041ca831104222df454683af0aaa11bc14a81b117a604ac567812516d20284b0396f117b507aeb5e816382562b3c0df8bdd1746058c0f58d2707060c5c287831917ca2df41c382ed1721058e0df8bdd174606c45e98163257d06fe0df845d176506fe0958acf03622f4c232844f151a18745df412b979606c45e9812b0032143408a820517ba06fc5d192d11a4e22b418b889503ea2f942848bdb01624ee45be41f58256006428681bf174607ac1c386d3172106fe0958019073e06c45e98bcb025600642868bdd008e2a340298be30d16352c45688a9112a22742838bdb213a143c5f2412b82562f9428591ef03622f4c5ee8191174607ac0b1c2f91a4d04ae0238a8d03e6050c0d88bd3139e272c0b18bdd279222b445788b5112a47244299327174607d45f181bf038e04b4094812b2e8203245be8091011e48f492b897083eb4f2445a8853264e2e8c0238a8d08e2014a0dfc1b117a62f2c5ee939717b61a2c33584af128a11bcb788b9082c72f2c0d88bd302c62e8c9938851108e4be40fa416382c611745d9830517c606fc1c19382860b011c54681f3179606c45e982df09fe113c5be8bdb177e0ebc0588175133106fe5e581b117a6058c0238a8d0d16113c5df952101460fbc449889711aa21fc28f87370885058e1078bcb008e2a340d88bd3023a06fc0968b7d05be2f8c345816317464e541c1944703eb13fc5ed41638ec60e2c47c8d8b062e03dc0b141b1979606c45ee8313159e07d43c38047151a143400c81f3041e47bc19f89db27062f944ef8b910706191c07b86e92f322f8c3f2851e83eb0c4c56781f517c60d1c97a41f59746142c286801917ca4c9c42887e3109220ec42588d503ea0c1418b831b0e490c161898acf174621f4285850d00322f94993884b11aa011c54681f312a219ac38b8735296d06c60d8830500320ca41998ba31a4e0c5c1dc8be32cde41f45be96151721) (ReplayFast.packedGroup 6 0x11c83c831e8283050447344ab8d163212252c2a3024d124e5d0846b03f62b32235c2771175115645c8c448813180c3028c0287bf11ac24943b7909e1bd21bdc77310fa2e921b9c16d00863e221a0ce9b0d36010ca0a431f8546049c6e884f114110ae603682b885130a7c1a0424b8512092a189c0f306090c3e1dd828085df0dcc1b782dc854b16442ba429b8d5a1acc35a8574851b01f49d392da847b5d9c00c420b893a0eda0f1c7710e161c4c29392bf115222c45cc8b7116b6494402082ef1bb50776753851083b727bc6f3848f174258a442789ee83ab174c47041bb8ae607842a3867081d310643099230815f18f43c440a9a712124416e40778696010c172834b008601dc2148c0c80ef18ec3de8ed908da010c0298ee105ba1e0c1e781d503a63c8cb078153049e172c0dc80770d8a138459488cb0c3236844f4875880ef329436c8f61089501ce14388c8808701dc20980a90c7603a412782510aca11e4b1d96390086411482690630aee01cc326891c80e7401c168901b0862208c2de88d120b5010e03b84130aca18ec054824f01d258ec01a963903b61fe43d38073017e02bca298565015218ec12780e904e206ec7798f111d6a3aa477f80430af2556a0ddc565049e01dc20981bb200e288c83f41bb815218ec12780e90aca58e4138825108f201dc20981bb03ba474411e93bd0a7e4134a318fe483bb1e843f881db0c9a411401b8074837702a431d824f01d21594b1c827104a211e403b841305a206ec40291d110be1fc40ed90452ebe418a0edc0350be659f48b641bb84764ef417490de82cb18144be4077815218ec2c095db0fda01dc0a984a50c7101de054863b03b6077405780a90c76093c0b282510aca16a40f1955908f2118428981bb14c6113436f807683c711342d48165015218ec05781dd0956104c128856508c20e0c33088c50416078c16c8eca8417231410588db11c2238c47788b110a614b45288c4b18a61a2c61386b684172314105860309ee53f4318877318a5082e1058c45188e5ab454f420ba57e31cc18f863283bb1174054863b03b71dfc31c406183b6077403040b79b7a11e2057c28d041602bc14a80a9294209a405b428d853e18ec0578017015203a42b2858106f5082e0578295015216041ca86830abe193c3299456815f082c054863b01d209442b280af051a0e8426294670a0a17c2146c399098a141439c40af8b5219840b280a90c760a7c14a9671015d082e14a829f015218ec127816504a219842d495590416117405740b784a2159405b8478841709442c080a90c76093caac8295053e005c0b286610b521fb434f82cf0f7a02ba0f1cb0f162a2c2434592b081cb1dc430286312ace53f205bc63b015205942c080b704e20a5c33682951b7a5704367840912c502de05b863b04a2039415387bd0f0e1ca431d80a90b021a0c48084550f51039623280b78c76049c05481650cc216a407280af053e23ec6fd86051a6253f2057c127123602bc05b8bdf17a21daca0f40e58c76049c05481650cc216a414b88a7052a23146fd8ff729fa5ab48ff40b78c0a2ac2057ca7916ce5ab45b540a98c76049c2e186c904a2039400b828d085e02a405796af02220464a2980b7110d02be12886c1049e0b4418785810b860b6438085d5002e10bc33e8565015e1ef428883130b261bac23640af8032005c2e185d50d820594128856528a6221c2bf88a70c36078cb118593099227d4189820a815315942ea82510cfa0a340728017049e02a423686eb054a164cb5e83130a2102a605485650baa12ac51582510c9a170c0728017085e176414686a90cc202bc1dd829506825af43de8383236639bc50380190fee1d940f88101106e5664191812309fe2a245b28baf01422c6a057c5c3002e10bc33e80a904a215942c09453110e186c0ee85930a1a328c057857f03e90a3607280170f5609442b285c30d921b04734892681cb170c2d7853704a20a7c12786c102ca0394167830f08ca422425540e58a6e17542e180a9051a0a5c14f85a902a610bc14d801907be07c416880e50afe11941b4429b82a605941278251053e12ac23290890536250229bc0a903fa17542e1828d052e0a7c2d485ad02a614dca7e85fd0c0a164c651856e8b5f175436086c904a2159401589268b5b02a40fe8297053e16a41c18537a9fa12be95f893287bf054c14f85d504a215940fa802b0afe328c2c9428d8d82160401583df02a616ba054c16501520a3414f85a9052e049c560837d840653f43028aba851b02a42ea852508da0a340b285a912350a362e186c10d9209442b288a70c42249a054c16501522b342b2850d089e11941c185d50d92059412886610b520b64394853709fe46cc1be85fd095e066414685ad0dce2c5c9818ab88dcf1da43c283c5161a29a46848b008b5b2bbc5788aeb23ae49949f544af8d5212ba1bec6c90d5209442b2837d095f0eec14a834101e2467c85f8d570af20a021bec0170aca09442c9875b074d0a3657e8af90f0a2b9a054c37d0a1a170c0a9842f0f5619f42d680bf04a21ef42ea81650aca221c1538d8303ba075414688a726d602a42c9831313ea12bc57a45ad82ca119453044ab84a2159423c437d82ca2b32116cea91e223aec740416584a215940b484ab04a215940b2863b045a46b4b1a422d8956)) (q (ReplayFast.packedGroup 6 0x5409b826d848204cca8b8b55061a1d5413693e2802b381418b8277052e473411b801b002a50bc2ca42779c0a090418b8252826f2bec00ace05062e259412081370266545c107875504ee0054479922c84ef545c3aa824102660c3413b8f24844b2d744b28e0504820c5c0999517061a1d54792822504ef09b43f68252844b3814a8b8755062e14945aa8237052e473400d8225093d08e614c8b5c846f118c7028965046e0c5c6af8133152e598c6b895792cc908de22882370472381418b91cd095a55641188af31bb6207445892d104ed08e67028237062e473425682a31882114411c827788c62bea11bce05062e473415192f5046e31045fb8c3f08a208e654e9559046230ec6ed881d1162352a11bc3171c0a08dc352863d0c6e14842288f6512721bec6b88d5a846f556409f811508cd0896991840f0b424cb2111c76903fe0f1442888810f7e180cb4286b12472322498180910bde245a110c1f303fe2cf2103c5f3044e37dc01d8f768407457c7778dc31fb507ae18c940a823f047c090879883c705cc0e741d98d1a0fea0dec02b2996526c9114183a56a5db4447417fa0e63bca0a9d2e30c6904be3cb904482375564248976c819f556424893c72521033633593ea80d7471c70740478b522ac2017cb3511d639da015c02b0236095423080cd008e119414f8ab70546049c035802f174a2e5c2da829701ca2d6a035c2a3024e11940238dfb03b500be96888a924a203341518127005611840238465053e2adc0ed802b0236095414f8047052e23ec57f84530fbd00ae08d825504461184066804708ca0a7c55b802b005e0a8c06780bf068a01acaf285cb19560ea40e2868512de0e0c0978127211241e411293f5257e14b4454883b115a22545c18b71173a4cbc9cd93390aaa2e7c1f68b9908de11f2097c3450056033c23c411b852e0a7c01580cd023607141a2806b070616a40238465156e0a8c093801906d212bca7f411b82361184066804708ca0a7c55b82a3024e36f40ed411b88c20a7c015802f019a1e5405f8453008e119455b82a3024e00640ed89650fbe37ec2968603116a53d44298b9304722e9205fc91f053901ae01580cf28c900ae14f82a3024e114c2308465019a02fc6d8806b008e2adc08d8c55187e31145108aed0eca180c31788e111020a5c0a98bf908aa4d04bc1823107da312c18a8c11046e314c1a282530056219caa9411b88ca0a5c23540bf80d603340238465156e129405f8453025e046c00c412fae462f0a08dc38b0bc902fe0238465156e114cb918b9880d7129403580cd008e119408d8ba715a60bcc85e92bf017e2f9a08dc0cd0032046c151806b106a0a5c0238465156e4f2445488b524a221e4429932715822d6c302845329fa53d45cc9165174a57e46ed83ed082a0d145ce82310c4655640f18b9b0202223208dc06b019a00642308d71267e2e5a05fc345070615fc17690d080d711942308bb1094a11942298461019a0a5c0238ab700d60cac7b28db100322d9c1df8bbd06d221442d48881004e5e0c1d3959317a101ae252846508a603346d88297008e2adc05f81bd00322d9c1df8ba1159a2dec5f08bbd06d2213442881230bde16d43e78881023601ac56e9340819b04bc066415388ca011c5d0831f0925033614f80cd02a60e0c1124153808e143c066829f02a608941108dbe82a70a5c0a981eb019a011c287846111660a7c10384650546049c5608acd15a608941be87131b7e16a423f85b703064fb43ad81d8819b07ac2878191017e0334229817f0406000c3da87b310c21fe4474827728721f9c8228a4910a909de02187e705ca0b7482288f10222079c32e8daa84070a8c093829708ca080c2d48043164a2f842048ab084073dd451b8a231e6905fe23080cd02a605fc088811905de196a0bfc46108ca011c06684e908a6081c9f6817f04063d941994203944a0cca0dec047211103360d981eb019a2b540c880bf06e6555432640cd819a06ac1cd8383053e011c0de850f08c2141c604813f052e080c2328319257e2dea101c20308a611945d08b0503fa4a3c0f1c2a303c6049a101c04721a107ae19682a304ee080c0fe829f0a1e114c093921b2e461cdc8be81ea865b0a8c14b8277040607f414f850f106a14bc45687cf019a081c9f6871b01ee0474110815522da049c922965f1dd2115c20d8b5c8443081c1cd8153019a1c6c11093ec84ef0a5c101829f08ca2e8414f8047037a143c23281fb04ee0e0c18f81531bf604ac844427788ca0a8c093827716cd0c7e6cd8be084070a7c23280470546049c5608acd052e080c7748aba844b119402390a0837b0a7c14b846108ca0a8c09380471ba249043028225037a0fb418f81fd1a4e14b4454887908a6459218fc2a3024e011c2328dd117421bd4428888108a61422112c5a91562152c5d0422188c20bba0d8c0ad0119033e0d88221005e033c0d886c704a508863a68778836319f43bb86d5005e17dc02385c30b9611ec556822503620b82067c0cf0daa19f4110802f08f617da067c44104421ddc017867d008e033c09782970ef211ec96b831f0ea2183434a832c863f0e9451642ef825e119408c804709c213a418f802b008617dc0d9813f18c20bbc49e431f808e1194270813f097606447c4811d01ee02fc18f8b792aaa413a18fc29f08ca) (q (ReplayFast.packedGroup 6 0x9ca3a0c63b22e2288c833473985a251f49064293ada2588c149410783361f1c3d99187020d1cd603897550c251cc67af8a350e611cce227970c8e63288c79646dd9db63b4c23c8e771d3e14c435f45a1a9963bba2aec4710b32168436e41c38ec61a2c3eb81c30aba5b24448862711d91a5e2e186970db91cb608083e487a300c403194f282e3181405083b1040214b49448ee9223e1b0445488b500c6019c928926711fe178403e851b010b02140b883d08a37146c24094c3023e20120b8c0a102e10abe026825e82e305cc0b8895c84bf178403e803100ea25c43d087a523d21fbc2dd82af04bd11562d584548d7b53dc296873b0d791bce345939b038e1b022e8d2eb115623543ee88a9107622d43b383ad0e324d5c0b981a10dd2210c04787170c861bcc37585d109011ca62fe827e8e4b142c05f46758026006c791820f0a6d174604f828c8aa301b45398154817f07141c183a1073a15442e880bf0e4e1a642829283257e2f445c78b7b0cea2f622e8c1c50bfa1d542878019074201c41c185d10ef2049c2d494fd0e374c0c5d04551838a0e841c181868a53117c0e283a500320e741d084dd070619f42a88187024e184c38d85290ee222ac45a87dd10a60f145608b8302024b2a38dcba1159a4224a6b461f88ee187a382c149240d0a2615082888d9b08142869660868f47bc1a3437b942240ca13bc38904ed0ce6312837a82570ce409543bf89a61b32110c1ff04410d361a683be890f050c24345f78bee1d42280c5a50a011c0e4a484ac87cb07e458d4037806e0f9206ac03901a91c060a7943a83871d8c0e143c780da0f1a364c54f0d911bfe2bc92e90e824c8237eca19085d127e056849e83b30ebc0ec46fb83ee07cc26246c1ad6e5d02204c117008901c60388b1d08121b0237bc28917351bd62488d46835b057c1e581ad04290cce199910c8ddf229c35843dd984a3d8a04cd53f115a23bc416876d063a048caba809907ba505a327c64f0e0a11f208dd5591376046c27241d783ae18d2375c3b1014211a20d5c1ab03da572428846e7834e3c8a366c20d06924922204c1ff081100ae015874a84e700ac139437f80560dfa30fc02b0c3d077601586cc802f005c0ee41578056055a030c01700c10bc601582f0890f00ac2434443802e110a095c017025503c601580f08877005c21d46df80562cb236cc01716511b5600b91168d93005c554416b805605aa045c0170115127e015849e8d8f00ac50e46c180561e2a241c01709051ade00b88668d67005c439459580561652358c02b28a51ab601587328303005c0c0410d80560432353c02b0d4d1aae0158a008d4b00ac4b141cb802e072a0ccc02b03311a7e00b8d848ba3005c2e84683802e26ca0c2c017030919b601591d48cb7005c4004639805627e21e4c02b0791156e015855a88ef00ac23b4633802e35b2279c02b09e5188e00b8758891b00ac246417d805605f230cc02b2455184e01588c48be300ac69945e5805638822e9c02b1529170601594408b7b005c89240b5802e02d22d7c0171149100600b8400817b00ac05e45ad80563fda1c0c0170701164e00b8ffc8b0300ac5064577805641ea2b9c02b208515c60158a708adf005c4c54569802e1e8a2afc01712e5155e00b8832885f005c2174071805601c22a5c01712f5151e00b89788a7f005c4b34537802e2582293c01712bd04ee00b813a8a3f005c4a94513802e250a153c02b054d11b6015846c842b00ac10a4509805624c227bc02b125900b600b802c89e300ac54244c980562a42262c02b151512be0158a60895b00ac53f44ab80562a3a252c02b14f5124e0158a7c88fb005c2b4447b805629e2235c02b1505119e0158a8088cb00ac544446180562a1a204c02b14e9005e015801683c70eb40f142f788120bda207c557081e112a229c4531dbd0dce9378857007a15c41e9821d1c0e263c2d5837288af01fc64581910bbe215c42d91ed119a10e48f584eb2a09114e7508e7908ae0c5422987fb144658dc2988eeb063e3b8a22bc45708523b9a22bcedf0c763a8477385f30fe247b422b8eea87d715241f586670bf1115e015853108da39e421e94cb1dc508de11b812688ab0f4c93c8b3488a715cc9b992251cf11106b1b9532887f10fc86b90d308323b0a139c8c513de410c6e889f904e6105651e953e87ef04cc54b42398cd612aa11bc463047210541dd82371a4e2ec2151d02d14464432110c2010442143461f42398c760d14129823108c60fdc228823905462ec45d48a810eea17021fbc3f7054230fc15182a1153a080411c863b08a230ec30780a1188648cc454925104fe08c441443f787ee10561508b9687ef18ec1a283f71ab510260218f84877f135492543a98086094a1c5c38b17850df609181b686e7189c1b4c5ed12110cce3cd902c865b1e6c24c8f271ff601bc7dd43278d56498218ac31522910c7e2bb886110ee234c59a841303790c567b6914d207614c435f9142861b04045b0403b9eda03dc81d914d25d21fd446687f90f661fc48f685790076450c03f85df29a2322ca6592230bf25b640f981750c06067c3f091d685e7145445442ef97422e947878b9a85db0834550429f95ae1514509429d8b6a0e2c19342978506363a13bc6e90a3d04de0158015046e0a9a00ac271044a0c5c70282770fda) (ReplayFast.packedGroup 6 0xcac8fb41b7836e505c5d040078a1659a41188451000e03dc29480219b7a11c2003d669054e0914141827108d611442148413000e36f433e8a1f00421a5412540078a163e243848ad90b2a37444758007145d18f6153827123f2533231dc3952cb90e661cc81c48c6f07cc0f884ae8c4b56fc28e461f80860b92258c04b096118764b8804b009e4e6a30dc6210176587a30ac0bf0d6e0e9a04ac095074d1746377833a8a873a4420d8fea87ff056c38e83ff0a8d120e5208c1f15c50c7602b87fc856f49dc31942ad925649ea125c5eb0b0611f20d0d1691dee45c47f0803322e903fe5d88b85128a2eda02bc057049503e607f80f92581042e93a80432eb9042697588ab11aa1f74454883b04021dc437481a10e325e64421935707124844939809101ae4b6c1568811101e1f1c47281090ce2042c6d440ffa5d622ac3ee82010ba203fcbcc410b8d1a0ebc97588ab11aa22b4477882d0f9e22a43b8831d2aea30dcac785432aca190c06b80670b62533440288030f8e2394413810b0ce60adc30a8718874707141d1801885e316ac30094fe83bf199435a92f329fe17fc913408591fe013403e80310109063e8318a2322d903c60f982f8817b3a5c77a849d1e2d00761d78693117d006e1098787069614c41a087bd052a0bdc35483bb09fe143422780f105e21f9c00d80430b965d74652893702da079c89584830cea0a042f58143017a077c3a4401ba4ea094c9368757003600740c7461998c21caa307d4cd009a2c1a2fac6f90d020b6c4ac92d4870b301c1c243798cfa10ec33c861b06f1167e2ca88552046173c8824007a046001c887459590c2216c3fd88cd0b2a52748969373205d16564d290a88ab741448208b351e650f266ca83c88a6f59a423c44718c2647ec4f7422f9ca608ba1b3c9f711fe56ca1a7c08b06cd0a461488a190be90c3e9ab979905522a4a046c34f011909960b481170a6d023610784db0f021aa40a18bb70d2e004c97a8f9b24d211c47818e4b0ab602341ac854b04ca1eac35895350fce05b4187455b8c6605a2009c013003614da28dc271054d0abe15789f684bf1dc495688af11ba4724454883b24a222d40ba82010762181405086eb13ee499cba18029285253dc025858b00fa02442b6851b04bd059630181648a83412486c879d22d1008e011861e89e7008c37b437f80460dfa0d8c02303610bc601182f081e3008c07844c380461b7a093c023024d127e0118a50891b008c24f447f80461b1a23bc0230b2911b6011870288d7008c355446380461a9222fc02308fd1146011866c8793008c1e444378046156a20cc02308ed0fde01184f287c3008c246417d804605f21e2c0230c310ed60118d448723008c3e2438780462c621c2c023202d02b601180ac86db008c41a43678046167a1aac02316710a9e01182a68677008c236431b80462fca181c02313e50ac601189f0854302840fc82b08533030c9d9429380fe10da13cca53074d09ae819904b0e26412211ec4270b320a4a04fc09f019104c62648493070e12b204ac36d03d9008e312802308be08da011c45105320a84011863b04d6025423d846b0e9640741188ddb103a22c444093412f06106423086dd25a2131497a8f850b5902561358451053204c45af80a3047a0c5c1a18abb012a01b45b597870e4a2db211ec299026209ac11e8d2704f108f6228829902622d7c051826b0c7608f41818abb0c3a0cec5b191c91f0a22bc9688b66860708f42098451203a5b4414c813116be0b7c3c78b5716c6507413cc46316cd08f6228829902622d7c051826b03fe0a840118b6b11f61dbc35a831b16ae0fdc231801916ce4afc1c895030336106c4468b60826309ac22883550262118c1f08bbc82630d54228806d158a0d0c228835502622f0c0368ac50046106413581ff08260a8480e82312da20d9c5ba823d17764bd43c78bbd06ea349a11ecbc30ed2179499b8693025a225c44d881b1062214c13c8303078a4c9c12a82a9070608f48be436787ee118c00c9365177904c61aa845100da2b142f2826b05421c940988367062e0dd480e823108c62ef4a0692bf11520e0c1c292510f9a45fa1b3c4511a4e118c5de435580460d5420c93411106207c1b38dda86ab183c135835506cf08c43a5901c84d7114414c82a100462e645ad84ad08c62e84100836721764724457826a86cf12b41008419268221e4454826ba4662e9c6a58725174904c614c863d0686045410283f713524074098872124d9008e22f845100461d6480e4023ada2189411b80230c76413a01fd7a922f1008e3ac901d0c76008c3a0845108be291a011c0230c4a177c67140238c761894011831506ce00fc7c38c5709860a6487185d9218209a413587090e2601e48cd8a0303220b44b8184630a2100fe31d802306ce15e43128feb045200fc67187f920ea17643d990c10c760c547c3875b2e3d0d9e31d9198804718ec8cc863b0af218940118feb007e323c67190750fe215242ec90c1104218ec14c836704d20ed487340238c7606cc2bc862508c63e1c8af92e918ae1fd43a885d9119a150438485110c760a8414c863d0c6e51fc1d38c2d00460b6488985830ad11d6e03c947e8eb3117c31282370e97118c18b82a10e9506fe7d381bf14aa12743c947518fea23343fd9221063e43023a5c343068a))))) (q (q (q (ReplayFast.packedGroup 6 0x6c5b58b610cd6040c07d847b0b6a253c0368b570662556443887bd049e0b3c78b410396c22d8c0e184ff16c9037e06f8b5c81f711745ae40df920a237448188ef127501ee06280fb0192018c033814908d201ec04b94f30f6a037c43084a1094615ec47540fb838e03040aa40c5829e03ec08180c9018a027c0bc40b9882618cc1aa833b049e02e212ecb6b019a0a9a112cf9b04a61b5434183ed044a0b1420e40cd819a05de0358b6c819b47bc55d847b019a4ccc1d091ef0eda0064093829906222d641d6817316c2056697588ab0fba4e6439780c10e09033619e83a12526074c99991ef0efa006423d876d02b211e41008525024e2d7414c86bd241a16a4066830d0c69033616884cb04a501ae23d8b6b054e01ac0668349073e26a2066c06b15760cf409382010ece54fc45688af11de2374158848f0d7a11e420a85b10b56018c033898516ba0334a00862f0e7617fc21191d3221e199c88c40cd867a0ac41cf829906222d6437483ad130a26241008127082a019c35e85ab0b6254fc454883b032217b4066862706d205dc38984ed0fe22d8c114887105520d9412e8f2c8563049ca9f88a9073e1d9c06682b10e260a64b5683110c4e1abc28a8b58856354fc45788dd115623543b3862d0c5e1ad439b8714819b0e7c100829906222d643748a9916c101ae00c82a705622dac1008767024e262497582f1115222ac458883b11aa0c0c5ac839506222d5c3468b610cd64ac4066806b0c4e1c340ec40cd824e19ac06692b116ca16d45ae83bf2e010c0e3b386e90712175c4218df126ae1c5c3348e1685630fc41588abb131226145ac838901f10ac615883030d220c6a1f8c395062214a214cc4f31575092e10081fd095d077e23d820103e623d45b341b98cd6077a0d4c127158206a425741af8afa08ac3fc87b30fe247a45fa959d288a0a64a2541a9ad262b1209fc40f0675022e2ea824f0bd206e402e8cb681132e045698be101322f9a02dc161035e12141e787470e86597408a8a4109c60a54999808b035203dc129805b0d3e0224ac68a77027e1ce4ad786f104950226118802b1b2a18342ac842d15ca4f9c12a808923c60fc429f8acd17be46145bd453f824e248c294cabb16d613ce04c8b5687e3049c5b68be10bca0fc2242c08b035206bc08c811502c203dc153853f08ba094c118805b08a2196c26880208907118c6df4471a5062e6a231c68906322dba0d8c53108ed05760938b9720f216cc5614111acba120a045c1a9035e0464088811502c2094c02d869f28be14c419d8c090362022c0ae848c82c314c41a28161067a03dc093833908e1115e29495590e72132a223cabf07122b4a222c5ab06d110165bc8251147d0ffe852825104f50a8e7c482a31446148c882437b8fce0dea1e3c4472c450dee7c486dd06f6167c475910c86f7165436e426f824e15cc6e88de7217a09bc1e38ba0807b21843da803d08ad084650784f283a3413c524841303a2133494d41d19492104c2708a490826413c19d8447097620245a080bf080a12cc22280f70a220ffcb7885930b4e08440e88761070a06ac1bd43858ac22cdc15c857086ab413c524841302c204d426a929a826b29240b08115209e104c1c5825306764c8c02f9539088e12e43ae80710c66062c3e8851081c7101c209861f0cf205a417286cd04a61a0433080e3209e0dec25c95390fa202bc2889237166e2cec2b8806906a9038e20992f50286187c7c491b304521fc43fc87f523da23340718135157a0c9e7ed829d837a3c8209ac14325ea187c8d98f8904521fe407181351f1208a43fa88cd0fe247b43fc8413053a041cb3981bd22650a767c482290fea23343fb88370e62285c7bc8f731ee25d8c2ef9223053a17e209ac3151fbe041c7bb40e381c6106c18a8135020e12147c54135957a3fac35f8f2681c7114c0718abd0a861afc73840e3820e121473f4071a5ea04d454b825305ca0b742c180e70d4a057c07b858308260cec21e8f89080e01c409a8117016a038c0b7832707da12e42d2953900be05742de8185024e006419c84630a22076c2c08709228214bc9608915115a22bc1c2909110da2374b2f96ad083a477434b905520250c9e2c18f89209e009c51d87930c46176419346a581ce104c19d865d2866147c225811701691a0620984df14990b16203841300860e2c16e8017092240440f38e450d7e281200bc04305ba039c19d8391049e045409a85e9194202e4162944f0c66045c34092710e9a52fc00b46819b9e2784153438b8d02101c227850d0a16049c00c8dd906864bd46cb89c52c560e2a34bc6310c5a17fc19346818cf21a0412892f50d2e14c44fa469788261cca340c413004e58dc0b084cf253519e61a1853102d1187e128861e880f104c1a4820d079e47cc3de813d0e8619e408a811709be101c3404695824e2f9c5f084c922f62db2203c4b308260cec20380168d030d243de84130cf2045c087820d079e1d1c19d80b5089519e620983490f7a2aba33ac71323b919ce5ef8201095519c62288dbc87f70ebc34983fa8ccf230c4c888630cce2912336c843128a175c33388128aa304042a84665a4be42ca0e1c66b03850f460608481028a034c4504179813a53ca0bbc1c102ee05e436083d1251115460fc855081f305cc3b280f888e30c5c6e881b70246) (ReplayFast.packedGroup 6 0x459a019c03f040e1fd446687f123da00ca0dfcdc303431a740eb81ba8067160c298833b087a05dc0198f5f2996441a019d19d02f20cec21e80450342070452c94cb006506860bc8dc3053a080a0bbd175221e3de477b91610d6a07842a294ac807f160c022803f02ee1e6c0df81c11f4d05de20d879b1d0a03cc18284b30f26552c52a403f840e1fc48f6817722e645c47bb8ef5221a3f7c0a788f722ce03ccb09830509d612cc4de803e82ef05dc0d08f5f0a621afc88341a182ee160c0228531067606840e0c0f30cba0c1405a851f0966112a0d0d19d040e1fc48f687f5119a05e40d08a590d7e00ce8b18fdb0066456a0d0d19d067610f40bc832702f71c0400780d9298e456a0bcce7b037a3bba0bbca39221e0684259831282d7184c0b140ad815a12fc288416383b6049a0acc1370fbe049c2d6816b0c06028c3ec8864824307e409041258ed618148a340f18d16049407841558c6e049c4ea8b9315a230cc9db8040825b098c1854069824e16048a092bf00d22e92094c02b19d200a4093409d824e09bc0c383ab211215dc1b692bf2512359456081c1013a056404b4121876202841f7411da2e219947bb41099ed2497c85540638d5e1452020c0a10c0a0ec43b28389008203243db87b924a220ec28a848111aa09fc090811c80830e24050860507621d940318109103a2104483804104fe0476908836282131f8c0e781452f31041626e842a82070a5403540fd898a47bc5d08127038a037c07e91410d7621443df884d105a2dec15381ff17be0aa417f81c70a1e006461c82c3020652f4367410386863c945aa837102061d7423c41038c6a066c06340fda3de0d0cb35850f1871037e26291ef174207145ef81270462037c153845116f6450435d884d105a0bf49fe82a9023a09341418a97257630e206fc231098a47bc5d081ff038a2f7c093849f109a20b41538451049a0a0c1388b7b2282428c9fe91012042497c0e39330819b131495f84ac814f00e4153409f89e22e6c5518bb8812312b426285811a4d02160ee892917c22f7c5bd8bc90cd646ba01cc03923de00e422e806b024e12bc2098acd128e252c0428ad10746141412f8aca810b12bc0938acd1296251c209808480731174209806b007212bc093809f159a251c4a5808515a100c604883890061027e035803908ba0d2c295809f07061aa409384af08262b245668ad3128e252c125809100320e5c55f86e90ee21814b9b802925d653f42f788a9116249441fd81e881231dc405083b1279200c4014809127a9027e3c1812700d612bc050845d08260ec41e7888503de00645668ad3128e252c3b884f50a5a00c401493d5088e024645481730122023c1e892c0807300e406680528073049c22e8039013e2f8406f80a70031037e08a81b4814f2f7c1df8bd10d161d940358605077e2f4403583b1072a2f24b8088bf17b1027e01c806b014e027a018c60501425cdc0148ce725d617b401888a924a227dc13e804d24fa54ec03a40a786a201ac20980a70142080497586c112464a2477488a90bc249f40189251102227dc3d38dc0814f0efc1a4839509e211844d4970100324e5c232409f86a213240508201223e1b044918ee90ada17844d0927c807301ac30283bf08ba104c1d880df0ee200e45ca8bd713b22f9c4ee84c90d16028410092eb0d82248c94488a904ae00c41f9861d06be04a4240403980d6117406f84130072264c4cb84931726021605082010d82027c774403980d603f41df83490072006437487710c0a02141008673094a296c0ec4085952e04743b88605246622a445a92510a2a029c05086c1124600a4375821d04b202140bd8507137d029e2e984aa80731dc40b9838903ee0ec49e49301115222ac45a883b0fba4d5c9b1819f01ee035c01c93c1023a120437580a70a1227ea07ec349041a04cc4038a9701ee00649e481f702c5037e30283bf0692037c0998a9700322f245f08bdf171e2f44335876513d5037e1df8b8f17c213145bd80a10dd21d94302841307622f7c4e189c717a2377c0ec86b91132211c440881b13ee499c5e48235046609643358519266e155412b890d0b6211cc9b78990813f028430292eb29ee00a4454856d0b56494441d82af24cd01ae03582a70c76027a035c2a7020601aa066c5d505be13741e4842a80d7037c0358311054d01ae06f810501fa03dc1538b67019a01ac5208019021214ac5b0970116c64e5c5b241098ece2d7455d82b908f503f65b380cd020a0a9c5b0806b14820064093847b0ece2aec5ab83af0246040407e95a9064a065c0ac410596ce03340358053054d033606f82a7019a0e645b640fd8202479a066cb67019a03f2081c395013d03f612e8c0481f31ba407c40fb863207aca1286ba81f30c3c330927281bf0a9c04fcb5901f203ec55d809f00360d3416f8b6316ae2d9c09381df16da262423d80df2d7a006206fc6e90ece1a4c09683ad1be24f242f78109115219b41f9858d2735027e5ac80f901f605dc5b3812703be2db44c4898508f62dac57b850d0eca1ba400c817308ba2d845ae866b04ee565c48380df1c3a4ed408280fd0f7e0a34032809e81f747bc55d40f981f22db407d850b16cd03ee12e80f90ef62db207cc0fb01f22d9cb5e806a81f300645ac80fb024e2d9c1c48989130a03e423d40fb824e)) (q (ReplayFast.packedGroup 6 0x114c18a913d101606ea03cc05705a2007c129812704820a2c1218295083200cc20980790c660454353808112d20e2c88481da81030454073875d0312195c8098539030d01e61e18ac70dba01b42784057803e094c0938241113e0a54138803300ae01e40408bab0e1e11745e484f1173644244944081958e3e24945832f0ff21f1c3f891e923660eac04783370dba18d4887925f253e05140a581950012020425a891280f3094c121889f04e2104c03c81690362033e0b48413034632dc6da80e280f30cbc3f891e9158e1e6c03c408f8422513203cc33711be3f6c19b88df007e053c883405784a60cbc3fc87c708a60c9418a817f1392335c87d8d890b9e370c06c91310826285200fc01f067a0a9a00fc01f00d600cc02b8115054e1ef45208079011e049c015811f08f1023e3de8a41022a073c127805a80f3015c01982a7270e0b443de816d04561fdc4228837003e22143a2876114820eec08c819100d60ec417382bf027601e4047812708f2181419180f30b52093c2f480cf071a0e4c37480552b0a15d2079ca0307b9023e08a859700b5015e00f82a7041206d40198a4105ca0ea43298057003e00cc17283a9048e01144ba4057926a190402b40899fbe03cc77a401f838e007c04782d10066075c1538089028604f6053813c81131ef403b85a900d60aa40ee8e5902ea09543de80770b52049c015860524ce494446b91d7011105d6a728127003200ac30294f716f62f7c5668bd902ea0a820eec7bd00ee16a403582a915ca0e4401c81270056447c5bd8bdf1d820a820ecd10f122244420ebc1c7049e00cc15380770f7a070c0e7d66909d1071e04782531b2a08c400f82d100660a9c3de81c70db63c0c215813d0e7d071e01982a70f7a094c00c86fb024e08c4047801f01ee01ac0e18193038e00ac535859c838f00cc15387bd0386007c1688a1f2b061e0c79185f6811f023c127804300d600ccb7f82bf038e0a9c3de80cf0342072e94984c12c7d033e6f180cf1685071e15380770f7a070c2cb41bf8bd220fa047c01f05a200cc04782a704a609242c181c70f7a01acb7f81a10881023e8ce825304920b9c00f806b00665bfc15f82290ff21fdc42f8837054e0eecb8381270b06071c0d08453062a06fca198dcb011d071e3be8aac837f0c540bc8323101616d4511408f862a023c229417988a60c541bb890b21f5023e40593712261007e01982e50086023c1d48d95003e05a4781842b02f22b0a00fc03305ca010c153965d07760064093832f0fee2114047806b0552070c0c9801f037e1c2433e838f005605cc5358b7b05422f7a0e1c127054e01ac0a18053014e101c0e0c46714d62ec200fc0332cba0eec00c8127065e1fdc42282e50752064c0df81a106a20e3c00f85f114d62f245bd960317bd007e36186cb003e144208fca6b19d1007e160801f069e48da047c2bd057600cc172804300d60ea41248309065e1fd446682a72e0e23f47c4808f023e0684384843b0bb211e40c985f91455047eb1b81f500722b0a047d70711fa0b941d480190c6e01ac093860507760cbc3fb88450ff208c48d98219032606fc0d087092cf2295c3be838f0bea05cc29081cb0bca1ca432a881d0a5a1f8c0f18bc9098a271c9cc808f023d06fe2298325062a335c08089c88343049c2e08a6b250d064e09384af14d62b320bfc453064a0c54b1b8dc31fd100ce16682cf006505ee78191a92da105e6511905d1de503a68dd8fa681a746ec7424033858e034c4b6803281a700cc20991b302da08ac3fc87c70f4e034c779905d135601d40bc824f01d105e67da80011f6103a682e816d236608ac3fc87a7082601d400487f711ca1f1c3f891ed0b0610ac8b582530b4a03a400081a081d34684b0995b709d6176421c915c81a700cc21491b30066034c0b6822b0fe61e443fc87a70fe2218c2098179084611740bd8635221e44447af9105221a126c35f80e882f746cc0bd817f0d3a3f7c4f68fd882ff32ec8ab86bf229d05ee7908cbb1edd05e68d980d302da08ac3f987910fee23943f884130432108c0bc910f22223d7c88283330dfe06ec1ea85c70b12198c49041798fee23943fc87a7037e3f7c079ccbb22a9034e20986dd1df23bd44f684231dd900fe73d8ef725b63ada019c03302da00fc03f91b304561fe442f879b1b96399412780d280ff05fc3cd403f80663bcc0b4905d236605b411587f123da00fc561824f0b52034c23c8fdd02d2417425791b302da45b403f8f7481a74684b0989b709fe0e540d285d080ff0304061822b0fee20dcb6987f90f8e1fc48e887010326034c245846910da238c83f916f22ba10749de86ff13fa18148eb403fa0ba05a41298ac31e062fac51b96d1087a532c8ae4033a36605b411587f5119a1fe442f87f123da00cc022803f13ae14c40798e851f86296403f81bd0c0e32bc24e919080ff2974657849d234d00fe8d9816d04561fd446687f123da00cc02280f30a620cec21e816d007e05e403f817b064d03ce298833b01e61974b098dab016a0ca427d850507be0f2c3568a0b049e15ba0bdc14f02f6296435f916311ee456a03fcf5f037a441a01fd175221e3f847bc8ef722c2053c03f843511ee13acb099168806700fc511803f040e1fe43d3919d006645cc77a910d1fbe518c0a78cbb009a23dc8aa90810346) (q (ReplayFast.packedGroup 6 0x3aea668dcb1f6103a674a8f05164e107a073d093235615e401a9261045e1c4c2a285490bb617749e7866f0ed61942069cae12995029628d94cc813f429496d910e8097146c02540858c2600ac040c127010202145b84081824e02141778ba680f3050c09e82a680670a9cb2e81c2804302840528092803f18141b3400d80420944019802100860b94073801f052a093c03c8081022e045404f80b701a603ac00682c3116e1a0a006c021008600cc00f85a9052a01e4040814305ca045404f80e7022e02dc069816d04521fdc47287f1024e0864572946701d218fc8848581168622f42bf8c650a1603f4006925929ed03ae00a847881a7007c14a81270672045400c8021049e039c02185a904e200cc209838b07221fb419d8ae508f21884884914104c24ab44378224816f49a41278043038a329408580d30cae519c3c09548813f007c14a80330042010c1728081022a1a9c00c8117148601e4127875d01d61bbc79285fd013e02dc21481150676044e285840c816f104c1c5833a813f049c2d482a9038a172c26d89d329fa2792040c079003e0a54040809f016d03a60198ae528ce18fc87f912b2516076204fc08100f20084127801f052a010c01981c5194a1754069809f20f213bc87f40d3858604b42a5409f804202040218ca5006607143548079003e0a5417280e701ee2b94a3386570c7e0d643b0809f1b7e04c415c8eb8813f114c5a18035285a452a040c079003e0a5401082a9010236f4a5c842900e5020603c801f024e0a54019802100860b9407b85a90d5207142ea86d9011e1474310816d058608a43fb8837010236fc098917d00da028c36e96b907ca048c1914081811e049c22981a9021a01b43b284ad094a15dc1be40798042093c00f803300860b9407382bb00f2290ca8b96b3022e0454099874d0eaa26ec916808124d21cf427e84c10a21020608b815f0eba23cc66386330daa11643f64079804217a415d82bf049e007c14a803300860b9407b85a904e201e4040809f01a605b411487f123a2288c212915281a72ed45cb8ac30bf62eb204fc4130fda11e42d6809f23ea27d40ac833b00da142c6df409f996e4c244b54081811617541a0847680f317a403884e508ba20fa038c51d0d360604917404ba0fe2d4c8b5402180423e241268317003e0a54138803305520b2c164834306560d142c191b304561fc48e8804b00e201e432e849113d2519c367826308fa100c03940799f663e9ca668e8480e7049c19c846716e62e5c5da8ac30fb23694aba40718066007c14a8021049a0b2c164834306560d147c491b304561fc48e8804b062e01c422e8b77179a2b1c04c8bc880e3049c19c846716e62e5c5da8ac30fb249fc35d404b862e09c4209816b0a1611fc0898057009603a406984e5299a12cc7d94057ac6e16dc3898bea80970c5c0b5804b050a03ac27284bb097207b429e807280970fb40938317078a027a010c01f04a609041458243113e0a5401982a9004227a402582d100ae01c4319927704a6045435380190286039c07b801f0482227c20c875d02de062432b876100f215ac269845d0c3602bc208870906f60244093914106ea2454b9186bf077101e600c8467172e59946c5407184a6090444f8081046201e48ce82290ff2217c22e807102f2016c003851129ca15fa038c23100f2117430981271b7a42240e284d10a5a22b4416807101b3016c28897010afd01c62298315257e00d45b88ac1081649aa02bc04b05a2007c44f803304a6090401089e904860a5420c841300ae18cc038926902f501c608a841301ce007c14580330eba062432b8539067602b424a81c500e1015e02b808192d2073202bc0810a62049c6de81c521a21d942bb841301ee1384844811309760ae44048ac11b064afa025c01f113e00cc1298241004227a414a83ab024e0a2c122827105520864172832f0ca61fc402b80d9028605a495381190e1e2c4c26987e91f12012c36e91211fde31943e8862713de003422290bc80973e240a1832f0fe247a41d581270b024504100852d115a22d444a811f02723194024804b0d8211a40cb89a9003104e6511803e823f0cbc3fc87a72366114c18a92bf18ca51ac20584b117390466330846716e62e5c1108119002a46bc5da41198d9619fc21784d50e221b246fa40d985ca094c120828b048a08c444f829500f203646ab8dbd021603ce2f5842e81b3049c22e8613019e44847f786291ba247dc17d882f105622c4424852d1bc9033e3098661024e15dc6de9089038a19fc268815b25d6434437085470c9e22d49478853090611c203cc12708ce2dcc5cb8ac320f21aeca1282fa80af00cc172801f113e094c120802113d20a2c1218245052a1064209805702d2033c071842f0f1e136c09f4057882600cc1728653003e227c129824113d2090c122841900ae3c0c6ab8cb71b7a1a647188139187a10ba02bc03305ca007c138805700f2020636e85310c7101e609380330aee36f40e2867f02b6434432787650f76116c6df853b2112433c555934880af114c18a841b02123452010c01f04a6090c44f82950066015c07b82d1233a08a43fb88e500f24a2c0408021022e045480985671d650086129928b233a08a43fb88e5048208c41e186dd222244340dd86a9011e1174010408f96e605740918ac28103) (ReplayFast.packedGroup 6 0x3d240438f7081a33cfc7af8f531ede263402c8f7280fb01ac20980352cfa1fd446687f90f6615e4001800d04a608c4350819d04f62de403e8021289648845fa959d01a220541fe828080eb049c0a1806d289a11b41db84aa8093227c0354009824e01ac153860501420e8447f881524a21a3c5f34001800600341708001001201d40248a23008645c203ac04317d5012600080090b52002e5f5818e8013003400182e10752093c0008009006a089c3fc80490af2217c70f800b22d50126006800305c20ea41278413000600040b4800d05c20ea4781847900be169445186a110e2034a005c003000200240738169001a0b841d485a90016104c78185a50d42117c44f802c8017000c00081690012039c01a82270ff2173c25785790f4e01d40938ac30092002c314862708ba11340f98acd1caa2b12073c14f08f1034e44f82951b7a00b64e8842e801300040048003001a0b841d4824f1fe900260008035044e1fe442f8dcb1fb90006001800d05c20ea401a82270ff2217c0008009001a0b842b28d931b96104caa28a3b157a068c65791a280130004001800d05c2159401a83a9044e1fe43d387f123d23f848b8910f1382455c21186a122c209c444f88df216900060008003001a0b842b280350752089c3fa88cd0ff2217c3f891ed23d21e6c6c98dcb082e002424c802d04e2227c02b89cd231a237c8624057882606c2016c4130af2159400686a10a622de40de91788013104c001800d05c215941d48a55139a1a847f8889f065900062bc8003001a0b842b280350752089c3fc87a70f8e08c416d802d00ae049c00483bb052a0e541cf83a100d60a3c00c83b10c0a007c40b881b103e2354069814f28c600e41408001176e09dc5c240d38af2089c3f888210006003488690cb214a18a406b8bf50c9210cc2c3864524ba1ae469b4009800600341708565005a015c2bc80350752089c3fc87a70fe247a416d8383054e09c444f80a51976518c004929f215a02f62118611089e357a052c5650006227c1388035044e1fc48f490a511be441a02bc02d000600341708565006a089c3f891e90c6a3f7c20581270c52189c0528057054d0296696800d1f7a15e401a800305c20ea411387f90f4e1fc441091e904620b6c14a839500d60a3c00f8fb910362fd4224835d067e1922016c579000600341708565006a0ea411387f123d20b6c20980a5017a1aa401683bb052a0e7c14486a100320404140819c805b000c00682e10aca19f41d4841305b60a9c23583e10832227c1228025801a01141bf80250abe112c01689cd2a8603d205ec0350006003417083a9044e1fc48f480a5082615e42b287f7106e198416d8383024e02f41dd829500d61a840ce814f05020c843468124817b000c1538271113e047409385b5174a12acb4992bf1782113c1da40a58826000c00682e10aca0ea452a86a100af3f6c138889f11be3ee2025c3830a1611440344003809617cc3fc885f1b26000c1a1834504a2104ca2f8bea8097000c77b8035067a09441268f8922e218f4841400384a2029400182d3009623a43fa88cd0ff2217c16b8d9302c2015c8f58f04814b012c00182d308a623a43fa88cd05ae3be493085df1ddd012e128824d009600d4b3e87f5119a1fdc47287f910be1fc48e8800305ae0b4c18b8dcb062a0584073404b84a2000c1698161009600d4b3e87f5119a1fc48f691d105ae03dc18b824d2a6602948b9915f0bbe4982052c579001a029430590851ef6148c8b1805101a65332052d2610bbe457203fc45d0109012e01a967d0fea23343fb88e500060b5c169857902c216dcb1b8057243e49842a485df20a619ba001c07f068a0d0c8d9967d0096000c3f888630af209340528a2301d2104c1a1834528bd02967408e750a62517c27184130846129c91a8e7c800701fc0258251236659f43fc885f0f660d0c1a2824d014a02f45118dcb062a066c083806d000502f6128967d0ff2217c05e8f91146e0f9a05ec2512cfa1fc44318343068a02f47a2853128be138c2098423094e385205ed67d29b21fe2052ca231b96104ca2f8ff480ff01fc73d8e8d0096114c0cd86d11ddd01fe006804b05c6094433091b32cfa1fe442f87f123da474418b824d00fe029405e913703361b448ae40bd862e46ccb3e87f123a247b43fc885f00960034171866104a2093403f80bd062a066c368915e817b46ccb3e87f110c60d0c1a2853128be1afc2718423094e50fc8a740a5a36659f43f891d104a2093419e8f77014a3cfa03fc579001a0c947de8f211fbe0144075852315c2532c7ed404b85aa094402580fd00fe3bd405e879a81fb45ac7fa954b235501fe12891b32cfa1fe442f857906860d1403f811f04a201fc1268579001a3ddc84090d7009a035c1eb915e80ff0d0c1a28fdf2972288a025c2d5009603f403f8ef281fb012c07e824d05aa46ccb3e87f910be15e41a183450232047ea5c8e1e823346cc0068ec31df23ac4321858b1aa23bba025c24d04a246ccb3e87f910be1fc48e8833d0232372c025411981fa093416a8383236659f43fc885f0fe247441a18345067a0c5c1538271299a372c410800d210a41c429884a91ba227bc6d48301174103f607e8fdd27ae3a5207ec24d236659f43fc885f0fe247441a18345067a0c5c153827101d63a34511853104e5)))) (q (q (ReplayFast.packedGroup 6 0x146006800305ba0e0c51180352cfa1fe43d9806b054e0e547ba8021020e03a409382690c0a176413e8a0724a21a3a019c003006609c444f8015004e288c01a967d0fe247a402892db21610146511967d0fe247a48df40338006094c00a800d0066017c2d282ad0d4100ce00082a700d6000c0938027002a086421589a708ce00cc16c80790f7a2b0c0b88bb08067000c1298027002a10ac23380352cfa1fe43d381270462007c40b883d103a1f8c51187f30f22003416e80fd072a0e7c1d08b85018600641878bb6804f00540008027006616a412780430006014413880352cfa1fc48e891e90ff601f43cd8479011e01bc7a1909725b6125c837908d050e21d4043908a811f1e6c01a967d0ff603dc006860b1eae06bc24b909f21d60a1c43a90e5010f14d418f407d806a59f43f891d10006003402bc47920fe01bc86a4051801a000c16e841300d60a9c26183cd072a0e7c028800d00060b741c180352cfa1fe43d987f11042474409380190c0a039c01080e904fa427c40b925108f241bc41e88d7009a0f6c1f193f080a300446854033802a00d4b3e87f123d20004001800d04a6034c141827100660b64b1b87af083643bc8c98e57218d00ce0018253002a034c13882950506090c12080352cfa1fc48f480010db601d451b82b725b619c422f90a8804f005401a967d0fe24744001800d1e063b1c725802704e2093c8a984172c720144843402780d600547818413000600341278043054e0b741e583cd072a009c006800305ba0e0c78185a901ce03a464b8106804f0044134833b00361fb200ac001001a000c00a856505ba0e0c12780f7004e00cc14a8057084e16644a68b971ea24afc1e3808f1762069c26d811280af000cb3481b080670034001856505ba0a9c1d08395079a01ac1c1824f01a210a40194027801a000c00a856505ba00042098027052a01f4142828700ae25340d380870a1614ec04a4087834e06b430a81ed0fda338202bc057004d01f62098027024e000414a800d000600542b282dd0706093c2d48f3d00ae3d442cc894d047a25ac0f29623034e1d542fe874f0d4e0064981865f29fa14745d084cf08d901be026805185d208ea013c015001a000c2b282dd0826000415383cd072a00cc01383ed074201ac12785a9006a59f43fc87b301ee049c302805100fa0084037827d01ca494446b8adf23ae2f9c00d8be080fb000400a85a9049e1594035800d00060b7420982a7079a0e54019802707da049c3028051073e00641c180352cfa1fd446680f700fa278c8f58f4a80fb475cb2188e080a3003400182dd070600d4b3e87f90f66032c20e802101d24c6c4344033985a5814134854f0c11009e0068003002a159416e8001054e0e7c035824f0b5203dc09380190c0a009c20b879b006601bc5708b21217100ce0938413001a292c2028f411eaa14c408d82e929fe2dea013c00d00060b741c180352cfa1fc48e880cb01d241b41ff90ad132a426a00ac00d000601f416e8253024e000401a967d0ff21e9c3f891e90fea15e407b8027144600cc1388241113e0a541d5811d0212189c3148125014a102c1f988a9002a01442dd8087084642b2043c03528d65214ab540519ea6096c7a44015824e119c047801525d626a426d81c51b6100ce006800300fa094c15380330f7a01444958d95066a138a028c07d004e0004153806b0006094c09380352cfa1fe43d38231003e2074458800d05ba198407b82a30f7a00cc0c9815114461fc4431811f0a5a04645d8402780fa000c12980352cfa1fc48f687f50af20004209809f04e2227c01381a32da210f40288315010e16eca6590c0810f00347c58f59104a3d3a028c4132da210f42bc80350836042404385bb299642ba013c00d004e10fc5bc805104f5027e209800d00060b74129806b054e00cc35087bd02220d1cb0784e9004e0684148978e80fb000416c83830006094c01a967d0fe61e443f891e900fa09c444f829501d6288c08e80bd01fa4b6c04f90b709f242b2075c00100fa0a540018253048a0a2c23a841300ae4c8caa184b90a621c9c0d681aa80fb000416c83830006094c0938231006a59f43fc87a700d60a9c1ca839f07420a3c00c807d01d6288c00f80f5103a205c31488b10fc620f446a92ad025a00e40f88127000611745c780f917c104b62988bb080fb0a9c0018253072a0a3c03e41258bba1c34503411980d6117435f968d0231047e01a967d0fe61e443fc87a70af2000c7b78f772462171ca358629014207e43234119a2be53248a741078006094c85885a901d103f67bd8f5f1eee13e47b740f581d242ca075c24f144600d4b3e87f30f22000c0068a6f1eee3dec27c85bf1edd034651183b1006a59f43fb88370fe220848e88003001a094c2d480cb01d242dc84d90a520da59a4321804d05d208dc5db82b3047e0ef430286e90549032e00182532cfa1fc44108579001a3dec7a98f491e7e190c2f080cb01a103a601a967d0ff21ecc01083b10fea23343f891d123d215e4a22944b24422fd4ace86e902e618148eb87650186235c2ba9251107627dca07835b0b224f3a073c0352cfa1fd446687f910be1fc44108579000600347ba83d308f23e547ab8f4d1e860fac2f0907517ea09d402682e9056646c48eb87650b45034e2098003001a094c3508f02810f) (q (ReplayFast.packedGroup 6 0x560008f371f56185c18a4011800a0584000800508461f9c7c4800d08260d0c0cc824d062e00448338f39207a3ab47d690091da241ac8288c172092127407783f910ba522c0608516802300043f38f8903320044153801904e21f540128015006639cc78d8f3b299a12743cf85028067000430b8e87135e3e8a012c0011e6240cc30b8fa0804301ac59a829f10c2181431487b5004209f440c881d24a222c4424852f070e0fdc21b85531821005600083d305c60aa42298325207e400c7978fcb093a086c06a80368023000479b8fab20d20c541059046801b0c5c1a1832b08ba0e0c09380191ba21f4c19c8123036e04043a94005867a000400282c905a60b5c48c824d20c2418c80d903920ca401c10f86430e26162c005c0011372415a002c00106860d141268317000a401c8318f3502d6000415382711d524184a66880510be104c59a9044800b000400282a704e20cac1a18345049a142c22e847f024e401c83090631d5250e410d858b299a189c03a87ff172e269c5b98bb508ce1b943154005854e0934000827106860d148d9900720c23aa422f860e800740e4000c005270e093c021816d04561fc48e8800100061094012400392da0006001800d000a00442cc804305c20b741e38001089e374cb86805d25ea1b9a000c015000200440029387008605b411587f123da1fe442f833b0016003400182dd05c206cc2cc83c707da03dc1c185a9129a06b421081ed10d605bc3ee80190df6067a008c005049e4e1c021816d04561fc48e880250ff21ecc001800d05c203dc16e85a90002288c3cd801119663c240198035072213fc9514035994a0bdc3c0865880670cec019839f02f900ce0938383003211dc03582a7004218141ca94ff1d82334426240118a62000c0008005001a010c16e82e1049e4e1c0b6822b0ff21ecc1c18183067600d4008839f022a0272008c005049e0034001804305ba0b8419d8035035a11dc28882a7072a0f340088032806b0e840be4033815a009c27484e10b86172c244851f0a8e1e32013c117021e02d436a40258006000436e800d1d623b0c4ca8eec801710f46c98ef70b4239ea002c00304a6081c3f891e9000a169402f8001001a00942098a230016009a012c00304a60014000800d0d4209c4141822d00060014129800d0d420a5499180010dba009426692f50ce10096002800304a61694aa18001040e1fc48f4800d0d42002c3fc885f1b260a0c1458241052a0f1c99181270f664e1c02f83ed0dba009407b8809006619c410a90890a0207b43b88511013a06341c240338d4e006407b8127022e13543ae8339228205bc0c2935b21224b02012c003001a0b6cb3b8024804f24ac451401580023c4474086bf1e09001600282071e061fe442f8d9300023bca002c0050006094c10387f90f661fc48f493870462000436e8127002a288c77b8cb11cf63bb477a800b13da102c313862900d63be401082d913ee114c40d81250891005610387f5119a1fc48f68f890002104c5bc8a3b1df614c40de40058a62003400182db04a6081c3f987910ff21e9c3f891e91f12000436e80050826113451180891dee39ec77694a70c52002c03582a70bca0e541cf8039051e20e419b848701925672005c271050600fa002c00d00060b6c1c182e104a6081c3fa88cd0ff21e9c3f891ed270e3e2400086dd024e00140058a23176e02245d884671abe3bdc313840b04020e545c28765001f0bcc297400b96f228ec0de8efa800b0e8433e81370cc20e8433e804a800300540008005049e010c7c98015001a000c01a816d045645b43cd8ebf08de1fc48e8800b07da47b4410847921e2425402683db05d201bc38f93cf001e15142c79195295a10e4055887a8017000c006955314460142002c0150015000600a8001006a000c0068005004e1594127816d04561fc44108033006a15940b6822b0fe247b441091d1084e0054000800d00b2015c03c879b00fa021c84782e9279e14c42a2833b0526463a043c4971bfa0ba484c407d8c16125c8764079a1b2420c4c6916880af000c887912f1a4a448a019cf471eb63d9c4c680591f19009e0028015000200d4001800d04a63e2402f85a504561fc4410805705b219ecb3980271446443c86c91690a8237f41a984231b420b9c85a86fd154e3812013c015006a3e2411587f910be009c3d987f10006094c00684130d420a0c2a6809300ca00cc1e98dcb0fd643d407091a280af005401a8f8904561fe442f80270fe247b40018253000a015c51191710c2210f40bb4057801a000c01a8f8904561fe442f87b30fe2094c00a84130d42068c141854d012601940198dcb14621e6a019d0d907b245a2013cf791b963e5a002c015006a000c00680270aca093c0b6822b0fe21fe48e8885f006601440028d9280a3443c86c9157132a420a002c03502da08ac3fc87b30fe220848e8800d00060b741c18015182e000407b8cc3192225dcaa8864307b60ba403782b5075a0084007800501ba036c04b80c309024b82019cf991e8e3de47ad8f6703923e0a013c015006a000c10c8f89147608ac51187f10ff21fcc8878e0d1ef2455c8b888630f4e1e4402792310b8e51aca64956b287e030c060840b0292180c0ea91c4802b009c00a80330b52093c021805104e2003400180352cfa1fc48e88a2300ad) (ReplayFast.packedGroup 6 0x16002802108ba008c010800d049e14da006c023001a0084003825308a20042011c00d0042008c02585a90ce2184c20981271bf60094a7e842502ca0172025c00d0ce2094a011c00d0ce259a4010400d8042008c00684790baa02ac36e86a90826108c6e88573017602f403389fe80471174010400d8042175428d812302ba012408c8023001a00b4606400d8baa001c25b90d10046104c28d84d1019e0b9409d80d90fce0032010c0210dc6012c28d81370ce236f4129811d0fda01b427280d080db04747a88cb7024a0aec98440218096146c0b58dbd023a139c2d68671026e37ec3098127010a00cc1d4806d2cea01cc19d802115a22b04564843d082e4afc379867500f1012e28d804b0a160bdc04586dd021a0314127807500e211e4021806f017615ec17b87810d8a023c3898533135e026405e8141024901c60388340818b049c024815d0246094c0928119046206745cb846715862dcc07d8bac8117012c17b87810a62042c1a0907901a2113c351407181aa01c2025c04b017e09ba025c613024e146c0628043011641e42bb90890e4a1dc486880eb01a20cec02580f301ee0ae456093650032202410880ed023d03ce097821081d7049c3b8824f008616a428d852d29fa22a439b85fd10761adc36c8383257e2b045c1809b219d022e0458130818b184c28d804902ba03ac09180bf00460464868908901e6000406240f3821603cc4b440c5824e1d942bb852d042222d442980c529ba4afc1c182e50cfe056c3278463157d0316093852d115e472445687cf1582266c4cf82b90aa20312083c2d12712041c00a80252e3201fa075c0bf01d641e413740eb97622e5c5db9365003204ac2778d5e81733c8c07540b584a64c8c06b40a98176023c7c484550155005e08b810f00860e2c19d80b507222b9400b84df0eba062405c401780860e2c23c9109002e02a408f4027822a0cec056802682ef083c97a87c082eb1d54246400584a2001201ac413017633fc01a416188261b7405d8ab300e9057e36b82e4806b0264047806f0e26482c2ef8034816f0b4c16c86da801309c4004406b816e01aa038c07100d50576312806a800300040e8415980020d5201cc2710071054e1388694814f09c405341458c3601aa09ac001026902e600080b8827f00042ad413d86f201aa09dc00104d504e613c806a825f0004097413384da01aa04dc09b00d504c623b806a825b09c4176412592d601aa091c47500d5047e00081e6823b4734035411b93ce01aa08cd3e300d5044e0008a4882233c940354109916e01aa059c0b300d5041e0008ebc81fb000485f40f5800254b2077cb5500d503ae1388c8c81d309c493640e78aae01aa072c001086103860008dc481bb000472f40db84e21bc206bc001209d0356ae0806a81a7545c03540d1800254d2065c28700d50326131806a818709c413340c180023e8205ec001204902ee00090228157000481640a5848a01aa04fc0011d3902760008fac81330004810409780023ea204ac0011d45024e0008f1a811f0004817408980023a1a043c0011d5502160008ea880ff000480d407d8002405203cc00120ad01d6000900080e70004832406f800240c202fc0011d490176000904c80b300047d1405780023ab2028c0011f55012e05d806a808b00047d240358002409a019c00120c5001e01a800504a60a9c12080330a160e0c05f839d000e050c2698187008a450495f850525050116002803e806b001412982a7048200cc00094650a160e0c23c8dbd228205a416c8217257e2e92019c00504a600cc02584d709a20a9c22883e1083211ac44f8245006a06b42d78986806b00048d98b4109a2135c26e8383082601142af8035059e056c1c0854727f211c495f81872112158a01ac3ab009a0f0c01a404d80021bd4170404b806600141298c0d054e227c122802c806700141298033054e227c00082a708ba09c416c91b3008a012c0c8804d0ce240bc805859b1e5901362938a9680970b3c1d387072a0d00fe7c48413084600fa019c00504a6104c019839b054e11441d5846b052e117412280af00960b8418e82050ce246cc01a404b88a20454026403380660a9c22e80af000a094c122889f08d60f841d384510fce160c02582cd0702061408b804d8ce20212025c3ab074e104c170836b006a0b0c29087e91b7900fe00086dd204a172481140358002054c01a403780023aac35a8eae806b0004816902f201640c4796863520460dcc42e40338002001410b80332eaa2b440d9864c806700040028217174a00645f3936508ba2f7a012c001200d00860009044802b0004830400d800240f480683b3206d001619e8005001a0d141a1832b062e14c4008c613024e0ce44f791f71ba202642a9939f174100361a2800d062e0e0c1d283430656004423f81270672005423683c1109a213c3e78ad116fe4e2c2554015958601cc5b98bb512aa2e5c0fd82f5190a19ac5d54011868a00341958343074a0c5c03f400d801a0d0ca2f8004801b0004006845d06860cac1268005062e004416582d7002a40f47688018802b000421187e71f12104c0cc8015004a00d40108f2b1e66138c253851b2b0100860008199166a216c2dd802104e2006401987d4806b00041e98453064a40648018f2f206a3f2c06b89af10aa09c442b97170041))) (q (ReplayFast.packedGroup 6 0x284944886517bd005e00281030002050c01c84d5016a001a000c0050002040c002801f002e0e7c02d4017802e094c1188193024e181424380230156052401094fd0989008e00f801709d2104c12982310046023c21180bd09c6129ca1f856d10c602ec42b802e8047001400c84e90326052401084c5005612ac18886b50926251426483a10efa4a4c0e9845709c500860028193090e0064093860514d6028447f8ce9103a0c440f18b8e802f007c36e808702520034003842300be162400b803705a2483200fc0050326049c00f800d000e008421191b30046143cb57839f0ec20b9433080270c6a02f40a58029098a12ac27685e28053023c0938605076229ac05089c317c22f7c41c85ed0d0e02a4063402782a2053c50d8028804700140c984870032008400f800d000e049c01383a114ae129c014810100462f22014d1b3013a0304314842300b21624a1e85e310c6028442b8839166a031a013d1b31f1200640108193003e003400381270c0a0ec4013808f0c6a02ec211810107a602f41f48589009e215c42c948b0f2229aca1b89c306d22f82013c193090e00640068007024e053c0a4809d018218a42118059009e00945359514804b00140938605076213145f08bdf19d20284357831105f22e3a010c0050326007c12981270c0a1b7402b8089025218a40a3814d062200842878209073e0b6c229830701b6027c012852d14d622a4255849300c61322012c4c5171e0d5c09040218dba051c093801902020084011ca6b09e100862628ec10241007e0558087029e0142006c127076a16d453584aa800f07040934001800a5af43c180bf0d52040c00c863704a6064c003800d0cc20b641688f232c1e0cd455382910b0a5e3c000892f27ea104c12991db0462049c3028f89002e007c01d94fd250d007e3f381270b72230446388630f4e217c00f813f103a532456e8d9f14d63b0200bc7e7010e020c04a4001800203fa006c0052d7a1e0c05c4007800a5af400c8289000e040404e8051008a0304049803d1b95001e0448101024e12bc0148acc800b001400b850d041e142c00680070686146c127811b02d249a4132811701660084012868300460b341d381391935009697a92690a1a142c0bb80d1009500861ac854a802f003400380050686050c28d8043049e05b40b48117021e009c00b85cd0b8a0584012802105ba13049d19109023e56dc084946680430094002834302860034127800702d2010c0b6801702c2009c07b975507060b341ce92b5024e006419c91410b0238ac010817317050096002834302860034127800702d2010c0b6801702c217142e68027021e5d54934851b015e008c16683a7256a0e04064836f2212032c2b487c9023d008e002800706865d54934800d000615fc35980c92bb21a0a00bc027000e00141a1800d0e6a05a4127851b0fda049c0ed8137004a008c00b4027800a001c1a1800d049e146c16f802705be0d0c0b4810f2eaa010c03582dc804f11e40b4802387060b3407280cd16f638ac5b8400d800a003410780070686008cb338efd04a5008e0118007000a0d0c006820f0026143428592f5196e3c0c0254023800a0034286820f0a16001c1a181430d520bdc3c0845d0aba0234781812708ce00645cb8d7104460fd2006c007000a0d0c006825308a2146c024802302d2043c08b873524d210ac23c83ed024e0ce48a085810a5e22a443c840119120dd2011c005000e0d0c006851b0ad604141d485a5009200b2006c007000a0d0c0938735001a076c09b800702250036002800706865d5400c816928ca02dc0ac800c802316d400a400d972e2ec49b28bb6800f001c00283430a36093c077800d0a16136426d84cf041e143402580110046045c3ae80170272049403040238aca0014b47804d129a442407a4011a27e4ad4166838a801b001c2148007049e146c2b285a9024e00141a180110d4e006400680bf07221fb40118163004a450429694fd11521cdc2fe8111004e005c0d28ae4804f20ec1d58383073a4afc5b88b8306c205cc04d82ea804b0d0c069806d02ea04ca008c0070a3600141a18a97129a04c2006c0070aca05b412785a9000a0d0c353800d0046058c008861f121e005a008c0190d4e049c1c183a7002245042c0806929fa4afc3008ba51336267c0dc8b9a80230aec95a400d800e093c28d8565000a0d0c16f84d5001a1b640af80cb024a009a006c019000e16a41c18615019a17f40084007800a00340038143014e0d0c129804908a20f84012850f000a00341a1825309b2050c0538049004a037c05280ef024e137419c84d30032024402e80f7022e1d743198567007e05bc0c59109028a4a0c1ba92c120fa028c8488b8d17150176b36851309a60b94391813c804b001426c84d309ba26a409383390d4e006404880812282442495688ad115622d444a88d510a600945b88ba5173a2e9c0588277173e53945c1402580324afc9938c0f1bb100360068005068600942858005099e143405a804b8d4e04dc5cb8bb5176e2eac5d68d710471009600680230a3600141a18253016a012406b83e108d6068c25c80e7004a1c9c09a80e2804b02bc05685110c6612f41d380e2804704dc6f340219b164b045d04011824e53dc38d400d800a0d0c26d80bf001a135405a400d89b6357c8ac86d309dd) (q (ReplayFast.packedGroup 5 0x49c5618467134e2e1437481730081002e002801b095613fc0aa4009814225fa003c5310001000e00281270036142c2648be715a60aac5db4001800a000408181270c0a16a400180550989000e00280010086093c004800700e600cc23c8103024e18142d483b129ee2f84001870b05362f7a004c00507421df40e58e590c31001e0028103024e181400085a9000e1314005800d095e00e423394fd0012101a006c127098a1814023400b800a049c2d496bd00321beca7e4007800a040c09386050002010c0b685a9014253dc4e38be10eca000c5ef800b00722b340038407102a2b7c1c1839f072a235c00c8ec1171e20ec28a801f00ca0d8a005c005024e00042d481030c0a53dc5f0800317be0284021824f0762050c274800b006a06fc674400b800a07e40938765073e0e5400c8ec1002e192c5bd4003800a049c3b280010b52040c30294f7138e0284021816d0baa01dcb5e800707060e5400c863110722e3c76086fb11ae4704928883b0a2a01941b188fe8003001400081030762049c302800d0072050c00184c5002212ac0ab831108f2124c0fe81270ee213dc0198015287216ac357953f001e22a41f986ed001500460028127098a1dc401c860512d202fcb5e84c70a560a2433084c9003212942308101003a038423283832e021702001c0050006040c00680210071000e00280110206003401c8413000211e4002814319d20c445c7812717be1dac4e189c703f2040c0508605076200cc00a80dd0d5e008c0c89333073e2f8400185150e1a1f2c3db888b0866031c03d8bc8804700140a18ce906222e3c00c80230742000c5e48101012e583c16880c300fe0d4c03e4023800a00645ef86b5028633a418881270ed64a1c012814701c100460028103001a00e40a1841300021aa44b4810b0f065af4263852b051200640808479012e00cca1c81071e4603a2006c127000200342338023002212aa011c005001a131408181270c0a00041d88969021602fc82f87832d7a198429084c900321a1434c89450df6124c4c183952e021192006c0050002040c0118015001a001a011c0050002040c4b4810b20be1e0c14486770a421a64011820d00a6059c05b80fc80470014b5e80190512131c050812714d62ec45668c210e59008609392eb115221e4491821d02e20f54644844d1359005e00281270ed652341888bd101e22e3a004c39f0df60062000c005002e040c0008143007247bc093860504a6001c118800d02a6101c8eb839f0012238400c84c511621bec296401f800a049c01c86fb003e2ec44d18467134e00c45db401f824e181400f84c529ea12aa00fc1270c0a) (ReplayFast.packedGroup 2 0x1419e80050002001c3de81030bce006c004845d000604b420484428013000422e8005020600043de80070426179c00d8009002604b415b81688013001409386050f7a0e7c00c83830bce18dc005800d15be238446b88d90fc620ec46a80f90926002455f400d8c6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37477 : (runProg 6 (evenMask 217) (s37477,get4 s37477 0) p37477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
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
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h68 h82 h84 h86 h88 h90 h102 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u110 (R u104 (R u102 Z1952 102) 104) 110)
  have u98 := (R u110 (R u104 (R u102 Z1961 102) 104) 110)
  have u118 := (R u110 (R u104 (R u102 Z1964 102) 104) 110)
  have u70 := (R u110 (R u104 (R u102 Z1965 102) 104) 110)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R Z7176 u82 82),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R Z4444 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1798,Z5484,Z1798,Z1798⟩,⟨(R u63 Z2811 63),(R (R Z6550 u44 44) u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3686,(R Z7359 u98 98),(R u1 Z206 1)⟩,⟨Z1155,(R (R Z4789 u22 22) u86 86),Z1155,Z1155⟩,⟨Z2104,Z5864,Z2104,Z2104⟩,⟨(R u90 Z3009 90),(R (R (R Z6726 u44 44) u68 68) u70 70),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z472,Z3875,(R Z7641 u118 118),Z472⟩,⟨Z1366,Z5031,Z1366,Z1366⟩,⟨(R u110 Z2377 110),(R (R Z6070 u70 70) u101 101),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3163 127),(R (R Z6854 u68 68) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4180,(R (R Z7789 u44 44) u118 118),(R u79 Z646 79)⟩,⟨Z1499,(R (R Z5351 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2569 113),(R Z6231 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3296 127),(R Z7006 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3553,(R Z7227 u82 82),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4538,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5639,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u127 Z2852 127),(R Z6584 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3738,Z7422,(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4855,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5966 u68 68),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3061 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z517 15),Z3926,Z7675,(R u15 Z517 15)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5078 u22 22) u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6103 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3213 110),(R (R Z6891 u70 70) u98 98),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4272 u22 22) u86 86),(R Z7836 u44 44),(R Z695 u46 46)⟩,⟨(R u90 Z1539 90),(R (R Z5369 u22 22) u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2634 113),(R Z6276 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3351,(R (R Z7043 u82 82) u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R (R Z7248 u82 82) u98 98),(R u1 Z44 1)⟩,⟨(R u84 Z948 84),(R Z4664 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2001 u40 40),Z5715,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),(R Z6627 u101 101),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z354,Z3793,(R Z7465 u101 101),Z354⟩,⟨(R u90 Z1267 90),(R (R Z4941 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2235,(R Z6006 u68 68),Z2235,Z2235⟩,⟨Z3099,(R Z6807 u68 68),Z3099,Z3099⟩⟩,⟨⟨Z562,Z4036,Z7702,Z562⟩,⟨(R u90 Z1433 90),Z5145,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2510 49),(R Z6162 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R Z6923 u70 70),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4296 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),(R (R Z5395 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2681,Z6414,Z2681,Z2681⟩,⟨Z3399,Z7109,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3641,(R (R Z7284 u44 44) u82 82),(R Z139 u68 68)⟩,⟨Z1063,(R (R Z4735 u22 22) u86 86),Z1063,Z1063⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5766,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2965,(R Z6702 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z3831,Z7602,(R u1 Z426 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4988,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R Z2290 u106 106),(R (R Z6036 u70 70) u82 82),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3124,(R Z6830 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z607,Z4108,(R (R (R Z7746 u98 98) u101 101) u118 118),Z607⟩,⟨Z1470,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1470,Z1470⟩,⟨(R u113 Z2535 113),(R (R Z6202 u82 82) u101 101),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,(R Z6973 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),Z4320,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1727,(R (R Z5414 u22 22) u86 86),Z1727,Z1727⟩,⟨(R u49 Z2707 49),Z6490,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3455,(R (R Z7135 u98 98) u118 118),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R (R Z7186 u82 82) u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z787 79),Z4460,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1812,(R Z5591 u106 106),Z1812,Z1812⟩,⟨(R u63 Z2821 63),(R Z6559 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3703,(R Z7368 u118 118),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),(R (R Z4794 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,(R Z5886 u82 82),Z2121,Z2121⟩,⟨(R u63 Z3023 63),(R Z6736 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z483 u26 26),Z3879,(R Z7646 u98 98),(R Z483 u26 26)⟩,⟨Z1382,Z5044,Z1382,Z1382⟩,⟨(R u110 Z2384 110),(R Z6080 u70 70),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3177,(R (R Z6869 u44 44) u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4255 u22 22) u86 86),(R Z7796 u118 118),(R u79 Z658 79)⟩,⟨Z1510,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2597 49),Z6244,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3316,(R (R Z7022 u44 44) u70 70),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R Z7232 u82 82),(R u65 Z31 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4576,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u104 Z1861 104),Z5658,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2870,(R Z6595 u118 118),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z318 15),Z3758,Z7431,(R u15 Z318 15)⟩,⟨Z1235,Z4879,Z1235,Z1235⟩,⟨Z2203,(R Z5978 u68 68),Z2203,Z2203⟩,⟨Z3071,(R (R (R Z6759 u44 44) u68 68) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z525 15),Z3976,(R (R Z7680 u44 44) u118 118),(R u15 Z525 15)⟩,⟨(R u90 Z1421 90),(R (R Z5083 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6110,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u110 Z3222 110),(R Z6900 u70 70),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4276 u22 22) u86 86),(R (R Z7846 u44 44) u118 118),(R u110 Z704 110)⟩,⟨Z1553,(R (R Z5374 u22 22) u86 86),Z1553,Z1553⟩,⟨Z2647,Z6290,Z2647,Z2647⟩,⟨Z3359,(R (R Z7048 u44 44) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R (R (R Z7255 u82 82) u98 98) u118 118),(R u1 Z89 1)⟩,⟨(R u84 Z952 84),Z4684,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2013 104),Z5731,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2930 49),(R Z6656 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3810,Z7567,(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1317 90),(R (R Z4946 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2240,(R Z6018 u68 68),Z2240,Z2240⟩,⟨Z3108,(R Z6815 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z573,(R (R Z4058 u22 22) u86 86),(R Z7724 u44 44),Z573⟩,⟨(R u84 Z1437 84),Z5167,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2518 49),(R Z6170 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R (R Z6936 u70 70) u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4300 u22 22) u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u88 Z1643 88),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2687,(R Z6442 u118 118),Z2687,Z2687⟩,⟨Z3420,(R Z7116 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z154,Z3652,(R Z7291 u82 82),Z154⟩,⟨(R Z1071 u86 86),Z4746,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2073 104),(R Z5818 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2976,Z6708,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z441 65),Z3849,(R Z7611 u101 101),(R u65 Z441 65)⟩,⟨Z1343,Z5004,Z1343,Z1343⟩,⟨(R Z2294 u106 106),(R Z6042 u70 70),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 Z3128 63),(R Z6836 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4125 u22 22) u86 86),(R (R Z7757 u98 98) u118 118),(R Z615 u68 68)⟩,⟨Z1479,(R (R Z5324 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u113 Z2540 113),(R Z6211 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3268 63),(R (R Z6982 u70 70) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4344 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1736,Z5431,Z1736,Z1736⟩,⟨(R u113 Z2744 113),(R Z6502 u101 101),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3463,(R Z7146 u101 101),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R Z7193 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z4476,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1817,Z5604,Z1817,Z1817⟩,⟨(R u127 Z2834 127),(R (R Z6563 u98 98) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z258,Z3716,Z7387,Z258⟩,⟨Z1168,(R (R Z4798 u22 22) u86 86),Z1168,Z1168⟩,⟨(R Z2133 u106 106),(R Z5935 u44 44),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3036 63),(R (R Z6740 u68 68) u101 101),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3883,(R Z7651 u98 98),(R u90 Z491 90)⟩,⟨Z1390,Z5052,Z1390,Z1390⟩,⟨(R u110 (R Z2397 u106 106) 110),(R Z6090 u70 70),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3192,(R (R (R Z6876 u44 44) u68 68) u118 118),Z3192,Z3192⟩⟩,⟨⟨Z671,(R (R Z4264 u22 22) u86 86),(R Z7807 u101 101),Z671⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5360 u22 22) u86 86),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2609 49),(R Z6254 u98 98),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3320,(R (R Z7028 u44 44) u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R Z7237 u82 82),(R u1 Z36 1)⟩,⟨Z917,Z4628,Z917,Z917⟩,⟨Z1887,Z5667,Z1887,Z1887⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6610 u44 44) u101 101),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3762,(R (R Z7448 u44 44) u98 98),(R u79 Z335 79)⟩,⟨(R Z1256 u26 26),(R (R Z4905 u22 22) u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2214 u44 44),(R (R Z5989 u68 68) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3082,(R (R Z6769 u68 68) u98 98),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z3987 u22 22) u86 86),(R Z7688 u98 98),(R u79 Z543 79)⟩,⟨(R u84 Z1425 84),(R (R Z5087 u22 22) u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u110 (R u104 Z2491 104) 110),(R Z6132 u98 98),(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨(R u63 Z3234 63),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u110 Z713 110),(R (R (R Z4285 u22 22) u86 86) u106 106),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5378 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,(R Z6310 u98 98),Z2658,Z2658⟩,⟨Z3376,(R Z7058 u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R (R Z7263 u82 82) u118 118),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4700,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5747,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2946 113),(R Z6668 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z406,Z3816,(R Z7586 u118 118),Z406⟩,⟨(R u90 Z1324 90),(R (R Z4950 u22 22) u86 86),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2276,(R (R Z6024 u68 68) u118 118),Z2276,Z2276⟩,⟨Z3114,(R Z6820 u68 68),Z3114,Z3114⟩⟩,⟨⟨Z582,Z4072,(R Z7735 u98 98),Z582⟩,⟨Z1447,Z5189,Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z6184 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R Z6960 u70 70),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4304 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,(R (R Z5404 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u84 Z2691 84),(R Z6455 u98 98),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3436,(R Z7120 u101 101),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z163,Z3661,(R Z7322 u98 98),Z163⟩,⟨Z1129,Z4756,Z1129,Z1129⟩,⟨Z2084,Z5831,Z2084,Z2084⟩,⟨(R Z2989 u26 26),(R (R Z6713 u68 68) u70 70),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R (R Z7625 u44 44) u118 118),(R u65 Z450 65)⟩,⟨Z1351,Z5011,Z1351,Z1351⟩,⟨(R Z2316 u46 46),(R Z6056 u70 70),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3139 63),(R (R Z6842 u68 68) u98 98),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4132,(R (R Z7766 u98 98) u118 118),(R u15 Z619 15)⟩,⟨Z1490,(R (R Z5341 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R (R Z6216 u44 44) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R (R (R Z6993 u70 70) u98 98) u101 101),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4357,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1782,(R Z5447 u106 106),Z1782,Z1782⟩,⟨(R Z2774 u38 38),(R Z6534 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3488,Z7160,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R Z7216 u82 82),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4496,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,Z5611,Z1828,Z1828⟩,⟨(R u127 Z2846 127),(R Z6570 u101 101),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3722,(R Z7397 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4838,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2145,(R Z5958 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R (R Z6746 u68 68) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z3910 u22 22) u86 86),(R Z7658 u118 118),(R u90 Z502 90)⟩,⟨Z1400,(R (R Z5073 u22 22) u86 86),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6095 u70 70) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u46 46),(R (R Z6883 u68 68) u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z683,(R (R Z4268 u22 22) u86 86),(R (R Z7815 u101 101) u118 118),Z683⟩,⟨Z1530,(R (R Z5365 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2623 113),(R Z6262 u101 101),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3325,(R (R Z7036 u70 70) u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3586,(R (R Z7243 u44 44) u82 82),(R u1 Z40 1)⟩,⟨Z937,Z4648,Z937,Z937⟩,⟨(R Z1896 u38 38),Z5707,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2903 88),(R Z6620 u101 101),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3767,(R Z7453 u101 101),(R u79 Z344 79)⟩,⟨Z1261,Z4920,Z1261,Z1261⟩,⟨Z2223,(R Z5994 u68 68),Z2223,Z2223⟩,⟨(R Z3094 u44 44),(R Z6784 u68 68),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4004,(R Z7694 u98 98),(R u79 Z551 79)⟩,⟨(R u84 Z1429 84),Z5135,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2497 104),Z6148,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3239 63),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4290 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u20 20),(R Z6342 u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3393,(R Z7072 u98 98),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R (R Z7271 u82 82) u101 101),(R u65 Z127 65)⟩,⟨Z1038,Z4720,Z1038,Z1038⟩,⟨(R u104 Z2064 104),Z5751,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2955 113),(R (R Z6682 u44 44) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3827,(R (R Z7595 u98 98) u118 118),(R u1 Z415 1)⟩,⟨(R u90 Z1333 90),Z4980,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2286,(R Z6031 u70 70),Z2286,Z2286⟩,⟨Z3120,(R Z6826 u68 68),Z3120,Z3120⟩⟩,⟨⟨(R Z590 u44 44),(R Z4096 u106 106),(R Z7740 u98 98),(R Z590 u44 44)⟩,⟨Z1456,(R (R Z5315 u22 22) u86 86),Z1456,Z1456⟩,⟨(R u113 Z2531 113),(R (R Z6195 u82 82) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),(R Z6968 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4309 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5408 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6474 u44 44),Z2700,Z2700⟩,⟨Z3446,(R Z7128 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z194,Z3680,Z7347,Z194⟩,⟨(R Z1150 u24 24),(R (R Z4784 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2090,(R Z5847 u106 106),Z2090,Z2090⟩,⟨(R u90 Z2998 90),(R (R Z6720 u68 68) u70 70),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z460,Z3868,(R Z7632 u118 118),Z460⟩,⟨Z1361,Z5016,Z1361,Z1361⟩,⟨(R u110 Z2327 110),(R (R Z6064 u70 70) u98 98),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3152 127),(R (R Z6847 u68 68) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4164 u106 106),(R Z7773 u101 101),(R u15 Z632 15)⟩,⟨Z1494,(R (R Z5346 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u49 Z2548 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z6999 u70 70) u98 98) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4424,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1789,Z5460,Z1789,Z1789⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6539 u98 98) u101 101),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3495,(R Z7166 u44 44),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R Z7177 u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4448,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1799,Z5487,Z1799,Z1799⟩,⟨(R u63 Z2814 63),(R (R Z6551 u44 44) u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3688,(R (R Z7360 u98 98) u118 118),(R u1 Z207 1)⟩,⟨(R u88 Z1156 88),(R (R Z4791 u22 22) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2107,Z5869,Z2107,Z2107⟩,⟨(R Z3012 u106 106),(R (R Z6728 u68 68) u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z474,Z3876,Z7642,Z474⟩,⟨Z1367,Z5032,Z1367,Z1367⟩,⟨(R u110 Z2378 110),(R (R Z6071 u70 70) u101 101),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3164 127),(R Z6855 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4188,(R Z7790 u44 44),(R u79 Z647 79)⟩,⟨Z1500,(R (R Z5352 u22 22) u86 86),Z1500,Z1500⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6232 u82 82),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨(R u127 Z3297 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3555,(R (R Z7228 u82 82) u98 98),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4548,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1849 104),Z5643,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2855,Z6590,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z3739,Z7423,(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4857,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5967 u68 68),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3062 127),(R (R (R Z6754 u68 68) u82 82) u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z3946 u106 106),(R Z7676 u118 118),(R u15 Z518 15)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5080 u22 22) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3215 110),(R Z6895 u70 70),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4273 u22 22) u86 86),(R Z7840 u118 118),(R Z696 u46 46)⟩,⟨Z1542,(R (R Z5370 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2635 113),Z6282,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3352,(R Z7044 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R (R Z7251 u82 82) u98 98),(R u1 Z45 1)⟩,⟨(R u84 Z949 84),(R Z4672 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2002 u40 40),Z5716,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6628 u101 101),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z364,Z3794,(R (R Z7466 u101 101) u118 118),Z364⟩,⟨(R u90 Z1268 90),(R (R Z4942 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2236,(R Z6008 u68 68),Z2236,Z2236⟩,⟨Z3100,(R (R Z6808 u68 68) u98 98),Z3100,Z3100⟩⟩,⟨⟨Z565,Z4040,(R Z7709 u101 101),Z565⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5146,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2511 49),(R Z6163 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R (R Z6927 u44 44) u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4297 u22 22) u86 86),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1629,(R (R Z5396 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u84 Z2682 84),Z6416,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z146,Z3642,(R (R (R Z7285 u44 44) u82 82) u118 118),Z146⟩,⟨Z1064,Z4738,Z1064,Z1064⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5779,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2966,(R Z6703 u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),Z3832,(R Z7603 u118 118),(R u65 Z434 65)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4991,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R Z2291 u106 106),(R Z6038 u70 70),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3125 63),(R (R Z6831 u68 68) u101 101),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z612 u68 68),Z4112,(R (R Z7747 u98 98) u101 101),(R Z612 u68 68)⟩,⟨Z1471,(R (R Z5321 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u113 Z2536 113),(R (R Z6203 u82 82) u101 101),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R (R Z6977 u44 44) u70 70),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4324,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1733 u38 38),(R (R Z5415 u22 22) u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2717 49),Z6492,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3456,(R Z7136 u98 98),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R Z7190 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z789 79),Z4464,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1813,Z5598,Z1813,Z1813⟩,⟨(R u63 Z2823 63),(R Z6560 u98 98),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3707,(R (R Z7372 u44 44) u101 101),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),(R (R Z4795 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2122,Z5891,Z2122,Z2122⟩,⟨(R u63 Z3024 63),(R Z6737 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),Z3880,(R (R Z7647 u44 44) u98 98),(R Z484 u26 26)⟩,⟨Z1387,Z5047,Z1387,Z1387⟩,⟨(R u110 (R u102 Z2388 102) 110),(R (R Z6082 u44 44) u70 70),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3182,(R Z6871 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4256 u22 22) u86 86),(R (R Z7803 u44 44) u101 101),(R u79 Z659 79)⟩,⟨Z1516,(R (R Z5357 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2598 49),Z6246,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,(R Z7024 u70 70),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R (R Z7233 u44 44) u82 82),(R u65 Z32 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4580,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5659,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R Z2880 u40 40),(R Z6596 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3759,(R Z7434 u98 98),(R u15 Z320 15)⟩,⟨Z1247,Z4894,Z1247,Z1247⟩,⟨(R Z2210 u44 44),(R Z5979 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3073,(R (R Z6761 u68 68) u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z530 15),Z3980,(R Z7681 u44 44),(R u15 Z530 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z5084 u22 22) u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R (R Z2477 u44 44) u46 46),Z6124,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R Z3225 u118 118),(R (R Z6901 u70 70) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4282 u22 22) u86 86),(R Z7847 u44 44),(R u110 Z707 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6292,Z2652,Z2652⟩,⟨Z3372,(R Z7050 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R (R Z7256 u82 82) u98 98),(R u1 Z90 1)⟩,⟨Z969,Z4692,Z969,Z969⟩,⟨(R Z2029 u101 101),Z5739,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u49 Z2932 49),Z6664,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3811,(R Z7568 u98 98),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1318 90),(R (R Z4947 u22 22) u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2241,(R Z6019 u68 68),Z2241,Z2241⟩,⟨Z3109,(R (R Z6816 u68 68) u118 118),Z3109,Z3109⟩⟩,⟨⟨Z576,(R (R Z4059 u22 22) u86 86),(R Z7726 u44 44),Z576⟩,⟨(R u84 Z1438 84),Z5168,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2524 49),(R Z6172 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),(R (R Z6938 u70 70) u101 101),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4301 u22 22) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u88 Z1646 88),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u84 Z2688 84),(R Z6444 u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3432,Z7117,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z156,Z3653,(R (R Z7292 u82 82) u118 118),Z156⟩,⟨(R Z1072 u86 86),Z4747,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2074 104),(R Z5819 u106 106),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2977,(R Z6710 u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R Z7618 u44 44),(R u65 Z446 65)⟩,⟨Z1344,Z5007,Z1344,Z1344⟩,⟨Z2295,(R Z6050 u70 70),Z2295,Z2295⟩,⟨(R u63 Z3136 63),(R (R Z6837 u68 68) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z4126 u22 22) u86 86),(R (R Z7760 u44 44) u98 98),(R Z616 u68 68)⟩,⟨Z1480,(R (R Z5325 u22 22) u86 86),Z1480,Z1480⟩,⟨Z2541,(R Z6212 u82 82),Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R (R Z6987 u44 44) u70 70),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4348,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1737 u38 38),Z5432,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2750 u101 101) u118 118),(R Z6514 u44 44),(R (R Z2750 u101 101) u118 118),(R (R Z2750 u101 101) u118 118)⟩,⟨Z3464,(R Z7149 u101 101),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R Z7196 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),Z4484,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1818,Z5605,Z1818,Z1818⟩,⟨(R u127 Z2837 127),(R (R Z6564 u98 98) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3718,(R Z7389 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨Z1181,Z4827,Z1181,Z1181⟩,⟨(R Z2134 u106 106),(R (R Z5954 u68 68) u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6742 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z496,Z3884,Z7654,Z496⟩,⟨Z1392,Z5053,Z1392,Z1392⟩,⟨Z2401,(R Z6091 u70 70),Z2401,Z2401⟩,⟨Z3195,(R (R Z6877 u44 44) u68 68),Z3195,Z3195⟩⟩,⟨⟨Z676,(R (R Z4265 u22 22) u86 86),(R (R Z7809 u44 44) u101 101),Z676⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5361 u22 22) u86 86),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2610 49),(R Z6256 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3321,(R (R (R Z7029 u44 44) u70 70) u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R (R Z7238 u82 82) u98 98),(R u1 Z37 1)⟩,⟨Z934,Z4632,Z934,Z934⟩,⟨(R Z1892 u38 38),Z5700,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6611 u44 44) u101 101),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3763,(R Z7450 u98 98),(R u79 Z340 79)⟩,⟨(R Z1257 u26 26),Z4909,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2217,(R (R Z5990 u68 68) u98 98),Z2217,Z2217⟩,⟨Z3084,(R Z6773 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z3988 u22 22) u86 86),(R (R Z7689 u98 98) u101 101),(R u79 Z544 79)⟩,⟨Z1426,Z5091,Z1426,Z1426⟩,⟨(R u110 Z2493 110),Z6136,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u63 Z3235 63),(R (R Z6908 u70 70) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u110 Z716 110),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5379 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2659,(R Z6318 u101 101),Z2659,Z2659⟩,⟨Z3378,Z7062,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3619,(R Z7264 u82 82),(R u1 Z102 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),Z4708,(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5748,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2947 113),Z6669,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3817,(R Z7588 u98 98),(R u1 Z408 1)⟩,⟨(R u90 Z1326 90),(R (R Z4951 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2277,(R Z6026 u68 68),Z2277,Z2277⟩,⟨Z3116,(R (R Z6821 u68 68) u101 101),Z3116,Z3116⟩⟩,⟨⟨Z586,Z4076,(R (R Z7736 u44 44) u98 98),Z586⟩,⟨Z1452,Z5191,Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R Z6186 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R (R Z6961 u70 70) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4306 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5405 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2692 84),(R Z6456 u98 98),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3437,(R Z7123 u44 44),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,Z7332,(R Z164 u20 20)⟩,⟨Z1141,Z4757,Z1141,Z1141⟩,⟨Z2086,Z5833,Z2086,Z2086⟩,⟨(R Z2990 u26 26),(R (R (R Z6714 u68 68) u70 70) u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),Z3863,(R Z7626 u44 44),(R u65 Z452 65)⟩,⟨Z1355,Z5013,Z1355,Z1355⟩,⟨(R Z2317 u46 46),(R Z6058 u70 70),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3140 63),(R (R (R Z6843 u44 44) u68 68) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4140,(R Z7767 u98 98),(R u15 Z621 15)⟩,⟨Z1491,(R (R Z5342 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u49 Z2545 49),(R Z6222 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3273 63),(R (R Z6995 u70 70) u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4359,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1786,Z5451,Z1786,Z1786⟩,⟨(R Z2775 u22 22),(R Z6535 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3489,(R Z7161 u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R Z7222 u44 44) u82 82),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4500,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,Z5615,Z1834,Z1834⟩,⟨(R u127 Z2847 127),(R Z6571 u101 101),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3724,(R Z7413 u98 98),Z300⟩,⟨(R u88 Z1216 88),Z4848,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2146,(R Z5960 u68 68),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z6747 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z3911 u22 22) u86 86),Z7659,(R Z507 u106 106)⟩,⟨Z1401,(R (R Z5075 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6098 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3203 u46 46),(R (R Z6884 u70 70) u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z688,(R (R Z4269 u22 22) u86 86),(R Z7816 u101 101),Z688⟩,⟨(R u90 Z1532 90),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2624 113),Z6270,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3326,(R Z7037 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z7245 u82 82),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z4652 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5709,Z1897,Z1897⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z6622 u101 101) u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3769,(R Z7456 u44 44),(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),(R (R Z4937 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2224,(R Z5996 u68 68),Z2224,Z2224⟩,⟨(R Z3095 u44 44),(R (R Z6788 u44 44) u68 68),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4020,(R (R Z7695 u98 98) u118 118),(R u79 Z555 79)⟩,⟨Z1430,Z5136,Z1430,Z1430⟩,⟨(R u104 Z2498 104),(R Z6150 u44 44),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3241 63),(R (R Z6916 u70 70) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4292 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1606,(R (R Z5391 u22 22) u86 86),Z1606,Z1606⟩,⟨(R Z2672 u20 20),Z6346,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3394,Z7079,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R (R Z7278 u44 44) u82 82),(R u65 Z128 65)⟩,⟨(R Z1045 u22 22),Z4724,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u104 Z2065 104),Z5752,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2956 113),(R (R Z6683 u44 44) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3828,(R Z7596 u98 98),(R u1 Z420 1)⟩,⟨(R u90 (R Z1335 u82 82) 90),Z4981,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2287,(R Z6032 u70 70),Z2287,Z2287⟩,⟨Z3121,(R (R Z6827 u68 68) u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z591 u44 44),Z4098,(R (R Z7742 u98 98) u101 101),(R Z591 u44 44)⟩,⟨Z1464,(R (R Z5316 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u113 Z2532 113),(R (R Z6196 u82 82) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),(R (R Z6969 u70 70) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4310 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5409 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2701 49),(R Z6476 u44 44),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3451,(R (R Z7129 u98 98) u101 101),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3682,(R Z7351 u118 118),(R u1 Z199 1)⟩,⟨(R Z1151 u24 24),(R (R Z4786 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2093,(R Z5849 u106 106),Z2093,Z2093⟩,⟨Z3002,(R (R (R Z6721 u68 68) u70 70) u98 98),Z3002,Z3002⟩⟩,⟨⟨Z463,Z3869,(R Z7633 u98 98),Z463⟩,⟨Z1362,Z5017,Z1362,Z1362⟩,⟨(R u110 Z2328 110),(R Z6066 u70 70),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3153 127),(R (R Z6848 u68 68) u101 101),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,(R Z7782 u44 44),(R u15 Z634 15)⟩,⟨Z1495,(R (R Z5348 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u49 Z2549 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3293 127),(R (R Z7000 u70 70) u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4428,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1791,Z5463,Z1791,Z1791⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6540 u98 98) u101 101),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3496,(R Z7170 u118 118),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R Z7179 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),Z4452,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1808,Z5504,Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R (R Z6552 u44 44) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3697,(R Z7361 u98 98),(R u1 Z211 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2108,(R Z5879 u70 70),Z2108,Z2108⟩,⟨Z3018,(R (R (R Z6729 u68 68) u70 70) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z477,Z3877,(R Z7643 u98 98),Z477⟩,⟨Z1369,Z5034,Z1369,Z1369⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6078 u70 70),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3165 127),(R (R (R Z6858 u44 44) u68 68) u101 101),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4253 u22 22) u86 86),(R Z7794 u118 118),(R u79 Z656 79)⟩,⟨Z1503,(R (R Z5353 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2594,Z6234,Z2594,Z2594⟩,⟨(R u127 Z3299 127),(R Z7008 u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,(R Z7229 u82 82),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4560,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1850 104),Z5648,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2859,Z6591,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z314 15),Z3741,(R Z7424 u98 98),(R u15 Z314 15)⟩,⟨(R u88 Z1228 88),Z4858,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5968 u68 68),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u127 Z3063 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3950,Z7677,(R u15 Z519 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R Z5081 u22 22) u86 86) u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2454,Z6106,Z2454,Z2454⟩,⟨Z3216,(R (R Z6896 u44 44) u70 70),Z3216,Z3216⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4274 u22 22) u86 86),Z7841,(R Z697 u46 46)⟩,⟨(R u90 Z1545 90),(R (R Z5371 u22 22) u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2636 113),(R Z6286 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3353,(R (R Z7045 u82 82) u101 101),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98),Z3602,(R (R (R Z7252 u44 44) u82 82) u98 98),(R (R (R (R Z87 u68 68) u70 70) u82 82) u98 98)⟩,⟨(R u84 Z950 84),Z4676,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2009 104),Z5728,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2927 49),(R Z6654 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3797,Z7476,(R (R Z376 u24 24) u40 40)⟩,⟨Z1287,(R (R Z4944 u22 22) u86 86),Z1287,Z1287⟩,⟨Z2237,(R (R Z6011 u44 44) u68 68),Z2237,Z2237⟩,⟨Z3105,(R Z6809 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z567,Z4048,(R Z7718 u44 44),Z567⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5149,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2514 49),(R Z6164 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z6929 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4298 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5397 u22 22) u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u84 Z2683 84),(R Z6430 u44 44),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3417,(R Z7113 u44 44),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z148,Z3649,(R (R Z7286 u44 44) u82 82),Z148⟩,⟨Z1065,Z4740,Z1065,Z1065⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5784,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2968,(R Z6704 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R (R Z7607 u44 44) u101 101),(R u65 Z437 65)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z5001,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨(R Z2292 u106 106),(R Z6039 u70 70),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3126 63),(R Z6833 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z613 u68 68),Z4116,(R (R Z7754 u44 44) u98 98),(R Z613 u68 68)⟩,⟨Z1473,(R (R Z5322 u22 22) u86 86),Z1473,Z1473⟩,⟨(R u113 Z2537 113),(R (R Z6204 u82 82) u101 101),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R Z6979 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4332,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1734 u38 38),(R (R Z5416 u22 22) u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2719 49),(R Z6494 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,(R Z7140 u44 44),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3521,(R Z7191 u82 82),(R u1 Z11 1)⟩,⟨(R u79 Z790 79),Z4468,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1814,Z5600,Z1814,Z1814⟩,⟨(R u63 Z2824 63),(R (R Z6561 u98 98) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u101 101),Z3708,(R Z7383 u44 44),(R (R Z244 u70 70) u101 101)⟩,⟨(R u88 Z1165 88),(R (R Z4796 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2130 u106 106),(R Z5915 u98 98),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),(R (R Z6738 u68 68) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z486,Z3881,(R Z7649 u98 98),Z486⟩,⟨Z1388,Z5048,Z1388,Z1388⟩,⟨(R u110 (R u102 Z2389 102) 110),(R (R Z6083 u44 44) u70 70),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3186,(R Z6873 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4262 u22 22) u86 86),(R Z7805 u101 101),(R u79 Z660 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5358 u22 22) u86 86),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2606 49),Z6248,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3318,(R (R Z7025 u70 70) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R Z7235 u82 82),(R u65 Z34 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4588,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1885,Z5660,Z1885,Z1885⟩,⟨(R (R Z2882 u24 24) u40 40),Z6600,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3760,(R Z7444 u98 98),(R u79 Z328 79)⟩,⟨Z1248,Z4899,Z1248,Z1248⟩,⟨(R Z2211 u44 44),(R Z5982 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3075,(R (R (R Z6762 u68 68) u82 82) u118 118),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z3985 u22 22) u86 86),(R Z7685 u118 118),(R u15 Z531 15)⟩,⟨(R u90 Z1423 90),(R (R Z5085 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z6129 u98 98),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3232 63),(R (R Z6905 u70 70) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z709,(R (R Z4283 u22 22) u86 86),(R (R Z7848 u44 44) u118 118),Z709⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5376 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2653,Z6298,Z2653,Z2653⟩,⟨Z3373,(R (R Z7051 u82 82) u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R (R Z7260 u44 44) u82 82),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4694,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5742,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2940 113),(R Z6666 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3813,Z7572,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1320 90),(R (R Z4948 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2274,(R (R Z6022 u68 68) u118 118),Z2274,Z2274⟩,⟨Z3111,(R Z6817 u68 68),Z3111,Z3111⟩⟩,⟨⟨Z577,(R (R Z4060 u22 22) u86 86),(R Z7730 u118 118),Z577⟩,⟨Z1439,(R Z5174 u106 106),Z1439,Z1439⟩,⟨(R u113 Z2525 113),(R Z6174 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R (R Z6941 u44 44) u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4302 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u88 Z1647 88),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u84 Z2689 84),Z6446,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3433,(R Z7118 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3654,(R Z7297 u98 98),Z159⟩,⟨(R Z1074 u86 86),Z4749,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2081 104),Z5823,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2979,(R Z6711 u118 118),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),Z3858,(R Z7621 u118 118),(R u65 Z447 65)⟩,⟨Z1349,Z5008,Z1349,Z1349⟩,⟨Z2314,(R Z6051 u70 70),Z2314,Z2314⟩,⟨(R u63 Z3137 63),(R (R Z6839 u68 68) u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z617 u68 68),(R (R Z4127 u22 22) u86 86),(R (R (R Z7761 u44 44) u98 98) u118 118),(R Z617 u68 68)⟩,⟨Z1481,(R (R Z5326 u22 22) u86 86),Z1481,Z1481⟩,⟨(R u49 Z2542 49),(R (R Z6214 u44 44) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R Z6989 u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4352,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,Z5439,Z1765,Z1765⟩,⟨Z2755,(R Z6515 u44 44),Z2755,Z2755⟩,⟨Z3465,(R Z7151 u101 101),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R (R Z7197 u44 44) u82 82),(R u65 Z20 65)⟩,⟨Z810,(R Z4488 u106 106),Z810,Z810⟩,⟨Z1821,Z5607,Z1821,Z1821⟩,⟨(R u127 Z2840 127),(R Z6566 u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3719,(R (R Z7390 u44 44) u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4832,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2135,(R (R Z5955 u68 68) u70 70),Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R (R Z6743 u44 44) u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3885,(R Z7655 u44 44),(R u90 Z497 90)⟩,⟨Z1393,Z5054,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6092 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3198 u46 46),(R (R Z6881 u68 68) u118 118),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z677,(R (R Z4266 u22 22) u86 86),(R (R (R Z7810 u44 44) u101 101) u118 118),Z677⟩,⟨(R u90 Z1527 90),(R (R Z5362 u22 22) u86 86),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2621 113),Z6258,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3323,(R (R Z7030 u44 44) u70 70),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R Z7239 u82 82),(R u1 Z38 1)⟩,⟨Z935,Z4636,Z935,Z935⟩,⟨(R Z1893 u38 38),Z5704,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u88 Z2892 88),(R Z6618 u101 101),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3764,(R (R Z7451 u98 98) u118 118),(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),Z4910,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2218,(R (R Z5991 u68 68) u98 98),Z2218,Z2218⟩,⟨Z3086,(R (R Z6774 u44 44) u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z545 79),Z3992,(R Z7691 u98 98),(R u79 Z545 79)⟩,⟨Z1427,Z5116,Z1427,Z1427⟩,⟨(R u110 (R u104 Z2494 104) 110),(R Z6139 u101 101),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u63 Z3237 63),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4287 u22 22) u86 86) u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5380 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2664,(R Z6330 u44 44),Z2664,Z2664⟩,⟨Z3380,(R Z7063 u44 44),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3620,(R (R Z7266 u82 82) u101 101),(R u1 Z104 1)⟩,⟨Z1023,Z4712,Z1023,Z1023⟩,⟨(R u104 Z2061 104),Z5749,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2952 113),Z6672,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3823,(R (R Z7592 u44 44) u98 98),(R u1 Z411 1)⟩,⟨(R u90 Z1327 90),Z4956,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2278,(R Z6028 u68 68),Z2278,Z2278⟩,⟨Z3117,(R Z6823 u68 68),Z3117,Z3117⟩⟩,⟨⟨(R Z587 u44 44),Z4080,(R Z7738 u98 98),(R Z587 u44 44)⟩,⟨Z1454,Z5192,Z1454,Z1454⟩,⟨(R u113 Z2529 113),(R Z6188 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),(R Z6962 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4307 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5406 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2693 84),Z6460,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3439,Z7125,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3668,(R Z7333 u98 98),(R Z165 u20 20)⟩,⟨Z1142,Z4764,Z1142,Z1142⟩,⟨Z2087,Z5834,Z2087,Z2087⟩,⟨Z2992,(R (R Z6715 u68 68) u70 70),Z2992,Z2992⟩⟩,⟨⟨Z455,Z3864,(R Z7630 u118 118),Z455⟩,⟨Z1356,(R Z5014 u106 106),Z1356,Z1356⟩,⟨(R Z2318 u46 46),(R (R Z6062 u70 70) u98 98),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3149,(R (R Z6845 u68 68) u98 98),Z3149,Z3149⟩⟩,⟨⟨(R u15 Z622 15),Z4144,(R (R Z7768 u98 98) u118 118),(R u15 Z622 15)⟩,⟨Z1492,(R (R Z5344 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z6223 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4360,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1787,Z5452,Z1787,Z1787⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6536 u98 98),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3491,(R Z7164 u44 44),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R (R Z7225 u82 82) u118 118),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4504,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5630,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3733,Z7417,(R u15 Z302 15)⟩,⟨(R u88 Z1217 88),Z4849,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2156,(R (R Z5962 u68 68) u82 82),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R (R Z6749 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z512,Z3914,(R (R Z7662 u44 44) u101 101),Z512⟩,⟨Z1404,(R (R Z5076 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6099 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 Z3209 110),(R Z6889 u70 70),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4270 u22 22) u86 86),(R Z7834 u44 44),(R Z693 u46 46)⟩,⟨(R u90 Z1533 90),(R (R Z5367 u22 22) u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2632 113),Z6272,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3327,(R Z7041 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R (R Z7246 u82 82) u118 118),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R Z4656 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6623 u101 101) u118 118),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z349,Z3773,Z7458,Z349⟩,⟨(R u90 Z1264 90),(R (R Z4939 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,(R (R Z5999 u68 68) u101 101),Z2229,Z2229⟩,⟨(R Z3096 u44 44),(R Z6790 u68 68),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4024 u106 106),(R Z7696 u98 98),(R u79 Z556 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5138,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2499,(R Z6151 u44 44),Z2499,Z2499⟩,⟨(R u63 Z3242 63),(R Z6921 u70 70),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4294 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1625,(R (R Z5393 u22 22) u86 86),Z1625,Z1625⟩,⟨(R Z2673 u20 20),(R Z6410 u98 98),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3395,(R Z7097 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R (R Z7281 u82 82) u118 118),(R u65 Z129 65)⟩,⟨(R Z1046 u22 22),Z4728,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5763,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u113 Z2958 113),(R (R Z6684 u44 44) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3829,Z7599,(R u1 Z423 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z4983,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2288,(R (R Z6034 u70 70) u82 82),Z2288,Z2288⟩,⟨Z3122,(R Z6828 u68 68),Z3122,Z3122⟩⟩,⟨⟨Z595,Z4100,(R (R (R Z7743 u44 44) u98 98) u101 101),Z595⟩,⟨Z1465,(R (R Z5317 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u113 Z2533 113),(R Z6198 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),(R Z6970 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4311 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5412 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2705 49),(R Z6486 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3452,(R (R Z7132 u44 44) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3683,(R Z7356 u98 98),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R (R Z4787 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2099,Z5853,Z2099,Z2099⟩,⟨(R u90 Z3004 90),(R (R Z6722 u68 68) u70 70),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z466,Z3873,Z7637,Z466⟩,⟨Z1363,Z5020,Z1363,Z1363⟩,⟨(R Z2347 u101 101),(R Z6067 u70 70),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨(R u127 Z3154 127),(R Z6850 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z643,Z4172,Z7786,Z643⟩,⟨Z1496,(R (R Z5349 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u49 Z2550 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3294 127),(R Z7003 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4432,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1796,Z5469,Z1796,Z1796⟩,⟨Z2806,(R Z6546 u98 98),Z2806,Z2806⟩,⟨Z3498,Z7171,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R (R Z7183 u44 44) u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),Z4456,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1809,Z5587,Z1809,Z1809⟩,⟨(R u63 Z2820 63),(R Z6558 u98 98),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3701,(R Z7365 u44 44),(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),(R (R Z4793 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2109,Z5882,Z2109,Z2109⟩,⟨(R u63 Z3019 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z480 u26 26),Z3878,(R (R Z7644 u98 98) u101 101),(R Z480 u26 26)⟩,⟨Z1381,Z5043,Z1381,Z1381⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6079 u70 70),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3166 127),(R (R Z6860 u68 68) u101 101),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4254 u22 22) u86 86),Z7795,(R u79 Z657 79)⟩,⟨Z1504,(R (R Z5355 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2596 49),Z6242,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3300 127),(R (R Z7013 u70 70) u101 101),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R (R Z7230 u82 82) u101 101),(R u65 Z30 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4572,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1852,Z5650,Z1852,Z1852⟩,⟨Z2860,(R Z6594 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z317 15),Z3756,(R Z7429 u44 44),(R u15 Z317 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4878,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2189,(R Z5970 u68 68),Z2189,Z2189⟩,⟨Z3068,(R (R Z6758 u68 68) u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),Z3954,(R Z7679 u44 44),(R u15 Z524 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5082 u22 22) u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6108,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u110 Z3219 110),(R Z6898 u70 70),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z703,(R (R Z4275 u22 22) u86 86),(R Z7842 u118 118),Z703⟩,⟨(R Z1550 u86 86),(R (R Z5372 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2645,(R Z6288 u118 118),Z2645,Z2645⟩,⟨Z3357,(R Z7047 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z7254 u82 82) u98 98),Z88⟩,⟨(R u84 Z951 84),Z4680,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2010 104),Z5730,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2929 49),(R Z6655 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3799,(R Z7480 u44 44),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1315 90),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2238,(R (R Z6012 u44 44) u68 68),Z2238,Z2238⟩,⟨Z3107,(R (R Z6813 u44 44) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z568,(R (R Z4057 u22 22) u86 86),Z7720,Z568⟩,⟨(R u90 Z1436 90),Z5153,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4299 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5398 u22 22) u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2686 84),(R Z6431 u44 44),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3418,Z7115,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z152,Z3651,(R (R Z7290 u82 82) u118 118),Z152⟩,⟨(R Z1070 u86 86),Z4745,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5785,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2971,Z6706,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R Z7609 u101 101),(R u65 Z440 65)⟩,⟨Z1341,Z5002,Z1341,Z1341⟩,⟨Z2293,(R Z6040 u70 70),Z2293,Z2293⟩,⟨(R u63 Z3127 63),(R (R Z6834 u44 44) u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z614,Z4120,(R Z7756 u98 98),Z614⟩,⟨Z1478,(R (R Z5323 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u113 Z2538 113),(R Z6210 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4340,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1735 u38 38),(R (R Z5417 u22 22) u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6496 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3460,Z7142,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,(R (R Z7192 u82 82) u98 98),(R u1 Z12 1)⟩,⟨(R u79 Z791 79),Z4470,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1815,(R Z5601 u106 106),Z1815,Z1815⟩,⟨(R u63 Z2826 63),(R (R Z6562 u98 98) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z3710,(R Z7386 u118 118),Z249⟩,⟨Z1167,(R (R Z4797 u22 22) u86 86),Z1167,Z1167⟩,⟨(R Z2131 u106 106),Z5918,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3031 63),(R Z6739 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z488 90),Z3882,(R (R Z7650 u98 98) u118 118),(R u90 Z488 90)⟩,⟨Z1389,Z5051,Z1389,Z1389⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z6084 u44 44) u70 70),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3188,(R (R Z6875 u44 44) u68 68),Z3188,Z3188⟩⟩,⟨⟨Z669,(R (R Z4263 u22 22) u86 86),(R (R Z7806 u101 101) u118 118),Z669⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5359 u22 22) u86 86),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2607 49),Z6250,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3319,(R Z7026 u70 70),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3578,(R (R Z7236 u82 82) u118 118),Z35⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4624 u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1886,Z5661,Z1886,Z1886⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6607 u101 101),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3761,(R (R Z7445 u98 98) u101 101),(R u79 Z331 79)⟩,⟨Z1254,Z4900,Z1254,Z1254⟩,⟨(R Z2212 u44 44),(R Z5984 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3080,(R (R Z6763 u68 68) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z3986 u22 22) u86 86),(R Z7687 u118 118),(R u79 Z539 79)⟩,⟨(R u90 Z1424 90),(R (R Z5086 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6130 u98 98),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),(R (R Z6906 u70 70) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4284 u22 22) u86 86),(R Z7852 u118 118),(R u110 Z710 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5377 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2655,Z6302,Z2655,Z2655⟩,⟨Z3375,(R Z7052 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z7262 u82 82),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4696,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5743,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2943 113),(R Z6667 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3814,Z7585,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1321 90),(R (R Z4949 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2275,(R (R Z6023 u68 68) u118 118),Z2275,Z2275⟩,⟨Z3113,(R (R Z6819 u68 68) u98 98),Z3113,Z3113⟩⟩,⟨⟨Z579,Z4064,(R (R Z7733 u98 98) u101 101),Z579⟩,⟨(R u84 Z1440 84),Z5179,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2526 113),(R Z6182 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),(R Z6943 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4303 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1655,Z1655⟩,⟨Z2690,(R Z6454 u98 98),Z2690,Z2690⟩,⟨Z3434,Z7119,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3656,(R Z7302 u44 44),(R Z162 u20 20)⟩,⟨Z1075,(R (R Z4752 u22 22) u86 86),Z1075,Z1075⟩,⟨Z2083,Z5828,Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z6712 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R Z7624 u44 44),(R u65 Z449 65)⟩,⟨Z1350,Z5009,Z1350,Z1350⟩,⟨Z2315,(R Z6054 u70 70),Z2315,Z2315⟩,⟨(R u63 Z3138 63),(R (R (R Z6840 u68 68) u98 98) u101 101),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z618,(R (R Z4128 u22 22) u86 86),(R (R Z7762 u44 44) u98 98),Z618⟩,⟨Z1482,(R (R Z5340 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u49 Z2543 49),(R (R Z6215 u44 44) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R (R Z6992 u70 70) u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,Z4356,Z758,Z758⟩,⟨Z1770,Z5442,Z1770,Z1770⟩,⟨Z2764,Z6522,Z2764,Z2764⟩,⟨Z3467,(R Z7158 u44 44),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R Z7201 u82 82),(R u65 Z22 65)⟩,⟨Z811,Z4492,Z811,Z811⟩,⟨Z1822,(R Z5610 u106 106),Z1822,Z1822⟩,⟨(R u127 Z2841 127),(R Z6568 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3721,(R Z7391 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4836,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2144,(R (R Z5956 u68 68) u70 70),Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R Z6745 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3886,Z7657,(R u90 Z499 90)⟩,⟨Z1394,Z5055,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6094 u70 70) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u46 46),(R Z6882 u68 68),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z679,(R (R Z4267 u22 22) u86 86),(R (R Z7811 u44 44) u101 101),Z679⟩,⟨Z1529,(R (R Z5363 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2622 113),Z6260,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3324,(R (R Z7034 u70 70) u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R (R Z7240 u82 82) u101 101),(R u1 Z39 1)⟩,⟨Z936,Z4640,Z936,Z936⟩,⟨(R Z1894 u38 38),Z5706,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6619 u101 101),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3765,(R Z7452 u98 98),(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),Z4917,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2219,(R (R Z5992 u68 68) u98 98),Z2219,Z2219⟩,⟨(R Z3092 u44 44),(R (R Z6783 u68 68) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4000,(R (R Z7692 u44 44) u98 98),(R u79 Z550 79)⟩,⟨(R u84 Z1428 84),Z5134,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u110 (R u104 Z2495 104) 110),(R Z6140 u101 101),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u63 Z3238 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5381 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u20 20),Z6338,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3392,Z7067,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R (R (R Z7267 u44 44) u82 82) u101 101),(R u65 Z126 65)⟩,⟨Z1037,Z4716,Z1037,Z1037⟩,⟨(R u104 Z2063 104),Z5750,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2953 113),(R Z6680 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3826,(R Z7594 u98 98),(R u1 Z414 1)⟩,⟨(R u90 Z1330 90),Z4962,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2285,(R Z6030 u70 70),Z2285,Z2285⟩,⟨Z3119,(R (R Z6824 u44 44) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R Z588 u44 44),Z4092,(R (R Z7739 u98 98) u118 118),(R Z588 u44 44)⟩,⟨Z1455,(R (R Z5314 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u113 Z2530 113),(R (R Z6194 u82 82) u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),(R (R Z6966 u44 44) u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4308 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5407 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2694,Z6472,Z2694,Z2694⟩,⟨Z3445,(R Z7126 u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3670,(R Z7338 u44 44),(R Z167 u20 20)⟩,⟨Z1145,Z4767,Z1145,Z1145⟩,⟨Z2089,(R Z5843 u106 106),Z2089,Z2089⟩,⟨(R u90 Z2995 90),(R (R Z6719 u68 68) u70 70),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z459,Z3866,Z7631,Z459⟩,⟨Z1357,Z5015,Z1357,Z1357⟩,⟨(R Z2319 u46 46),(R (R Z6063 u70 70) u98 98),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3151 127),(R (R (R Z6846 u68 68) u98 98) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4160,(R (R Z7771 u44 44) u101 101),(R u15 Z630 15)⟩,⟨Z1493,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R Z6224 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3291 127),(R (R Z6998 u70 70) u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4368,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1788,Z5454,Z1788,Z1788⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6538 u98 98) u101 101),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3493,(R (R Z7165 u44 44) u118 118),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R Z7226 u82 82),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4512,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5636 u106 106),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u127 Z2850 127),(R Z6582 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3735,(R Z7418 u44 44),(R u15 Z305 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4851,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5964 u68 68) u82 82),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u127 Z3057 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z513 15),Z3922,(R Z7673 u44 44),(R u15 Z513 15)⟩,⟨Z1413,(R (R Z5077 u22 22) u86 86),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3210,(R Z6890 u70 70),Z3210,Z3210⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4271 u22 22) u86 86),(R (R Z7835 u44 44) u118 118),(R Z694 u46 46)⟩,⟨(R u90 Z1538 90),(R (R Z5368 u22 22) u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2633 113),(R Z6274 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3328,(R Z7042 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R Z7247 u82 82),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R Z4660 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1989,Z5713,Z1989,Z1989⟩,⟨Z2912,(R (R Z6624 u101 101) u118 118),Z2912,Z2912⟩⟩,⟨⟨Z353,Z3774,(R Z7459 u118 118),Z353⟩,⟨(R u90 Z1265 90),(R (R Z4940 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2230,(R (R Z6000 u68 68) u101 101),Z2230,Z2230⟩,⟨(R Z3097 u44 44),(R (R Z6791 u68 68) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4028,(R Z7700 u44 44),(R u79 Z557 79)⟩,⟨(R u90 Z1432 90),Z5144,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2509 49),Z6160,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),(R (R Z6922 u70 70) u98 98),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4295 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),(R (R Z5394 u22 22) u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u84 Z2680 84),(R Z6412 u98 98),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3397,(R Z7108 u98 98),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7282 u82 82),(R u65 Z130 65)⟩,⟨(R Z1048 u22 22),Z4733,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5764,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2961,(R Z6686 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),Z3830,(R Z7600 u44 44),(R u1 Z424 1)⟩,⟨(R u90 Z1337 90),Z4987,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2289 u106 106),(R (R Z6035 u70 70) u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3123,(R (R Z6829 u68 68) u98 98),Z3123,Z3123⟩⟩,⟨⟨Z604,Z4104,(R (R Z7745 u98 98) u101 101),Z604⟩,⟨Z1467,(R (R Z5319 u22 22) u86 86),Z1467,Z1467⟩,⟨(R u113 Z2534 113),(R Z6200 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),(R (R Z6972 u70 70) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4312 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1726,(R (R Z5413 u22 22) u86 86),Z1726,Z1726⟩,⟨(R u49 Z2706 49),(R Z6488 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3454,(R Z7134 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3684,(R (R Z7357 u44 44) u98 98),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R (R Z4788 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2102,Z5863,Z2102,Z2102⟩,⟨(R u90 Z3006 90),(R (R Z6725 u68 68) u70 70),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z470,Z3874,(R Z7638 u44 44),Z470⟩,⟨Z1364,Z5030,Z1364,Z1364⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z6068 u70 70),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3162 127),(R (R Z6851 u44 44) u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4176,(R Z7788 u44 44),(R u79 Z645 79)⟩,⟨Z1497,(R (R Z5350 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2551 49),(R Z6230 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3295 127),(R (R Z7004 u44 44) u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4440,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1797,Z5471,Z1797,Z1797⟩,⟨(R u63 Z2808 63),(R Z6548 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3500,(R Z7172 u118 118),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37477 ok37477)
