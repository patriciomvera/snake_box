import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227955) (lf 990893079265738764) (lf 57349)) (node (lf 2214797329) (lf 819734300642705424) (lf 8560280149878373056580) (lf 2214797329)) (node (lf 99740291233316286277107722) (lf 1008901980485435432) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722712141) (lf 9298239989218691383372) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 110510650499205) (lf 3424599) (lf 81369766526996) (lf 110510650499205)) (node (lf 1974417) (lf 8265006115321614434320) (lf 1974417) (lf 1974417)) (node (lf 133605361377491) (lf 7084360467899201519662) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007283) (lf 1004410480183771174) (lf 2007283) (lf 2007283))) (node (node (lf 5570453523) (lf 3539327) (lf 14764703786) (lf 5570453523)) (node (lf 1515577) (lf 837769590141796376) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 7527136372163099492404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 945866985240674378) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644179) (lf 131948911853603) (lf 120958627840056) (lf 3959644179)) (node (lf 680003) (lf 7600842270470639566876) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 9298059835337991585850) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 828737104132898824) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3391803) (lf 1044942872669356044) (lf 1597575)) (node (lf 1482885) (lf 7379400270195359711248) (lf 120959835799626) (lf 1482885)) (node (lf 1679437) (lf 900819985864507432) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 1004400582565707784) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559947) (lf 3375457) (lf 127553281785876) (lf 15944059559947)) (node (lf 133603213615283) (lf 85764591550488) (lf 133603213615283) (lf 133603213615283)) (node (lf 1098999269451923604) (lf 7379535394676855488558) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798647) (lf 105015306321970) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 1008913528579162128) (lf 828760195219259442) (lf 29139004497941)) (node (lf 12953526453) (lf 927847081589604376) (lf 12953526453) (lf 12953526453)) (node (lf 15101305051) (lf 8265060178308352278580) (lf 15101305051) (lf 15101305051)) (node (lf 1007735) (lf 1564780) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 963877534855512118) (lf 990899676335603772) (lf 18143888187405)) (node (lf 1630279) (lf 9297969746852769595420) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 7896125303430559924288) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 108860778528776) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 15570108428) (lf 13221666949)) (node (lf 126456052375686) (lf 6641611572038928285712) (lf 15570108504) (lf 126456052375686)) (node (lf 120960038027460) (lf 981890277923356712) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194345) (lf 105015708942348) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301723147) (lf 3342697) (lf 990883183661121574) (lf 5301723147)) (node (lf 64325255864341) (lf 100059182333976) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211661586583) (lf 7896125293534955274286) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248886969) (lf 105015709204536) (lf 17248886969) (lf 17248886969))) (node (node (lf 1237015) (lf 117660831105048) (lf 909824987169898546) (lf 1237015)) (node (lf 35738222026781) (lf 1008918473160097816) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 9298239976024551850036) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 74770817318920) (lf 2023615) (lf 2023615))) (node (node (lf 120956816408724) (lf 1008911876090257472) (lf 14764703804) (lf 120956816408724)) (node (lf 7896134315035445444742) (lf 8265006121918684200988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 9298140903429819285568) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 1098953083654438920) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 9932455956) (lf 7305658333200028598407)) (node (lf 1433647) (lf 7896017190651223769104) (lf 1433647) (lf 1433647)) (node (lf 1071978770998018190) (lf 963883575726948392) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 1004400583371014164) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 3228021) (lf 101159096746026) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 918829986595848216) (lf 65424767508519) (lf 65424767508519)) (node (lf 104575551798932480008470554) (lf 6863008549512073887796) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599019) (lf 13154902084) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759301641) (lf 98959536488483) (lf 909828284765143096) (lf 31337759301641)) (node (lf 1564855) (lf 819740897712603164) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537184) (lf 8265060179407863906358) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105569) (lf 91268592222216) (lf 2105569) (lf 2105569))) (node (node (lf 1826977) (lf 963882483530252364) (lf 891820485607211076) (lf 1826977)) (node (lf 12101532535098123534344) (lf 8043744272225569259548) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13282160193960214593576) (lf 8855419050058031251528) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3424553) (lf 4026875916) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548869) (lf 3424565) (lf 491532) (lf 548869)) (node (lf 6509830161) (lf 918813493921251344) (lf 7748542346939895201862) (lf 6509830161)) (node (lf 129207314784459) (lf 837768490630152232) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429734148749317144652) (lf 8855419057754612645974) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 109960357789828) (lf 3293529) (lf 7453367392674450538516) (lf 109960357789828)) (node (lf 63225610018867) (lf 7896107262643771342864) (lf 63225610018867) (lf 63225610018867)) (node (lf 14832787605) (lf 7896017207143898185774) (lf 14832787605) (lf 14832787605)) (node (lf 16980549861) (lf 1004418176765280294) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 107212047581200) (lf 115455969345578) (lf 14161191059)) (node (lf 35737953558569) (lf 1008906378532012056) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555816989) (lf 8265006135112823734324) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 14094426194) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361547) (lf 878307492130979886) (lf 945857082723811384) (lf 10537361547)) (node (lf 1728707) (lf 8855220867485170778140) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 9298122885732774887482) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 945830694041911304) (lf 3211529) (lf 3211529)))) (node (node (node (lf 873778601320824964) (lf 3178813) (lf 13288128524) (lf 873778601320824964)) (node (lf 30239724216359) (lf 783705503087001616) (lf 945866979670638666) (lf 30239724216359)) (node (lf 59929625469003) (lf 1135007169977434152) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943791) (lf 1004410478170505224) (lf 16040943791) (lf 16040943791))) (node (node (lf 42333143965709) (lf 3490145) (lf 1098959680724205588) (lf 42333143965709)) (node (lf 1089971177462849682) (lf 837755296490422296) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254355) (lf 7527136368864564609070) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023639) (lf 12819251250) (lf 2023639) (lf 2023639))) (node (node (lf 10182836931263069331474) (lf 13086556184) (lf 909824986230259762) (lf 10182836931263069331474)) (node (lf 33539064422427) (lf 1080969471201902616) (lf 33539064422427) (lf 33539064422427)) (node (lf 16980353243) (lf 8043708256622689763380) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 16375513183) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569869) (lf 1008913531397734458) (lf 909835981346619452) (lf 51131384569869)) (node (lf 98530627489893313900199942) (lf 8855256896282189807644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908965) (lf 9298077853035035983936) (lf 1908965) (lf 1908965)) (node (lf 3522833) (lf 115457848393736) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 115455969345548) (lf 2617319431)) (node (lf 57728185999369) (lf 7527055287578597376016) (lf 14764834908) (lf 57728185999369)) (node (lf 14765629636) (lf 918844280247222312) (lf 14765629636) (lf 14765629636)) (node (lf 7986913395) (lf 122608834625548) (lf 7986913395) (lf 7986913395))) (node (node (lf 9731956875) (lf 3309933) (lf 108862791794726) (lf 9731956875)) (node (lf 12416622771) (lf 112155286634520) (lf 12416622771) (lf 12416622771)) (node (lf 1108007568553853078) (lf 9298077843139431333934) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135256306679992) (lf 122608700391484) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5838675991) (lf 131948912074776) (lf 11946098738) (lf 5838675991)) (node (lf 68723570860061) (lf 1135020364117164056) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 7527136373262611120182) (lf 794719) (lf 794719)) (node (lf 2105473) (lf 74772696367112) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 1135012667535654947) (lf 115455969345596) (lf 270351)) (node (lf 1646665) (lf 7896107269240841109532) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 7896125307828606435400) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 828743699054886924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271621) (lf 3408207) (lf 7231925398996240449556) (lf 13745036271621)) (node (lf 11142328850567594819598) (lf 9297969740255699828752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757748243) (lf 1135020364117164072) (lf 63227757748243) (lf 63227757748243)) (node (lf 16309182643) (lf 1004410478975811604) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956873) (lf 3252619) (lf 111055640952874) (lf 9731956873)) (node (lf 93696104730989123407855638) (lf 1135002771930857496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 7896026217641687826484) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 122608700555332) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945329673) (lf 105557411561507) (lf 990893079265771576) (lf 48929945329673)) (node (lf 11806208975238779568160) (lf 918820090991149084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 123709958095008) (lf 8855419040162426601526) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162371) (lf 9127149576) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 1080977167783411779) (lf 909834884116725828) (lf 1826971)) (node (lf 128106595147913) (lf 9298140883638609985564) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241481) (lf 9298239987019668127816) (lf 15638241481) (lf 15638241481)) (node (lf 3195179) (lf 7248101388) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 127550328635404) (lf 286739)) (node (lf 15100813469) (lf 1008885487810838544) (lf 120959567364166) (lf 15100813469)) (node (lf 120410416439435) (lf 927840484519739432) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 9298239996915272777818) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 3473755) (lf 108861583835156) (lf 1812045835)) (node (lf 92484965266054652776169490) (lf 9298059812248247402512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 16443482309) (lf 9297969756748374245422) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 105015708942378) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161240211) (lf 810727102260609040) (lf 120953527566378) (lf 14161240211)) (node (lf 35737953542169) (lf 900822184887795736) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725987057741) (lf 7896107282434980642868) (lf 68725987057741) (lf 68725987057741)) (node (lf 140754468946164) (lf 778328) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698111123) (lf 864790088797028387) (lf 1098979471933505592) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 7084360458003596869660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 7527172407557188288576) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 74774038937608) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 945866977925742604) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 864770297587630096) (lf 1044946171472969802) (lf 88859811084653856798556166)) (node (lf 51132458639373) (lf 927843783054671912) (lf 51132458639373) (lf 51132458639373)) (node (lf 8855513644349823500462) (lf 1004418174752014344) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887797112474035109892) (lf 3195235) (lf 801731997163995174) (lf 9887797112474035109892)) (node (lf 33538930286643) (lf 927827290380009496) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426915254295) (lf 8855301942174068244526) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781975) (lf 122607492759602) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 105557613084696) (lf 97863783120946) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 963880277192015896) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 8265105214304626065460) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 122610311200856) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 918839882200670272) (lf 1098987168514752572) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 8264979100320919928860) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 8855365002464456196160) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 9127690248) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 134148203937804) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 8855220860888101011472) (lf 16375513196) (lf 10920940896786378440712)) (node (lf 12322848423038629232654) (lf 1080973869248479272) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986896947) (lf 778252) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706443) (lf 3408241) (lf 120957419880486) (lf 13892706443)) (node (lf 16443154611) (lf 123151745089560) (lf 16443154611) (lf 16443154611)) (node (lf 48934106505241) (lf 8855401021365870575662) (lf 48934106505241) (lf 48934106505241)) (node (lf 8389615731) (lf 122609640030268) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 85766403588124) (lf 134152364916786) (lf 12282159251)) (node (lf 68723570810909) (lf 1008926169741606936) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 8855301946572114755638) (lf 1843423) (lf 1843423)) (node (lf 8657969249) (lf 1098953083653816328) (lf 8657969249) (lf 8657969249))) (node (node (lf 188431) (lf 927851487487967304) (lf 1044956066809086012) (lf 188431)) (node (lf 57730333745223) (lf 9298059818845317169180) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 8265069196502723313736) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 81371108376588) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666230281) (lf 3539279) (lf 801722103438393364) (lf 22541666230281)) (node (lf 1071961176664227982) (lf 7527109330774125920272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512451469747699730) (lf 1008926169741606952) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727329300533) (lf 14966489108) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1543675923) (lf 3375485) (lf 107759387836458) (lf 1543675923)) (node (lf 135802102669491) (lf 900818886352863256) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 9297978767246163886132) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 13288333382) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054144109948558278664) (lf 109955995164712) (lf 107764488110136) (lf 84628054144109948558278664)) (node (lf 11806492703664705568800) (lf 1008892084880736284) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 843877) (lf 7527136375461634375738) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 801715504489578504) (lf 3227907) (lf 3227907))) (node (node (lf 1564815) (lf 1135024766928781398) (lf 120959433146436) (lf 1564815)) (node (lf 1044945627757707400) (lf 810743593928343592) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742795) (lf 8265105227498765598796) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 891810587452260364) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 13153894412) (lf 1204357)) (node (lf 1008911880453062800) (lf 6420169578360718196752) (lf 1044943972181147718) (lf 1008911880453062800)) (node (lf 8043708269824413548682) (lf 1080962874132037672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 14965997631) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3244381) (lf 909808495837659156) (lf 5033517067)) (node (lf 102816619602099) (lf 8855355968876922372112) (lf 102816619602099) (lf 102816619602099)) (node (lf 134155184259268) (lf 7896026214343152943150) (lf 134155184259268) (lf 134155184259268)) (node (lf 2023543) (lf 1564714) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496403) (lf 900799095143424016) (lf 7231952437086679138354) (lf 15944596496403)) (node (lf 11511056563710483300376) (lf 1080966172666970136) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12839492374438441861196) (lf 9298059832039456702516) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 140754468896988) (lf 14967079004) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 8043618171440365453450) (lf 918833285130903604) (lf 891820483057057852) (lf 8043618171440365453450)) (node (lf 15369576645) (lf 7896017197248293535772) (lf 15369576645) (lf 15369576645)) (node (lf 7315726437) (lf 8265042170506912530496) (lf 7315726437) (lf 7315726437)) (node (lf 3260685) (lf 107761266884616) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 1098989367538040844) (lf 10000343173)) (node (lf 127005875298439) (lf 981863889644093456) (lf 127557442535506) (lf 127005875298439)) (node (lf 12249124504285601153036) (lf 900825483422728232) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171752) (lf 122605478772748) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 3342691) (lf 828753596807315494) (lf 1140973575)) (node (lf 64325524299827) (lf 1080949679992307736) (lf 64325524299827) (lf 64325524299827)) (node (lf 103366625961301253300994070) (lf 8265042160611307880494) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577896633) (lf 1004411580903374904) (lf 16577896633) (lf 16577896633))) (node (node (lf 10537312389) (lf 112155286593560) (lf 108863597101106) (lf 10537312389)) (node (lf 137451705688242) (lf 1135017065582231576) (lf 137451705688242) (lf 137451705688242)) (node (lf 123709890863261) (lf 8855419039062914973748) (lf 123709890863261) (lf 123709890863261)) (node (lf 2056415) (lf 1099000919389798492) (lf 2056415) (lf 2056415))) (node (node (lf 87971467575444) (lf 963875879145439267) (lf 990902974870536252) (lf 87971467575444)) (node (lf 127007083520135) (lf 7527136358968959959068) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 8855401031261475225664) (lf 7449927751) (lf 7449927751)) (node (lf 3424537) (lf 9002956938666584981512) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 1099005860212703244) (lf 13355835527)) (node (lf 10994736881380318601250) (lf 7084360451406527102992) (lf 134148204101720) (lf 10994736881380318601250)) (node (lf 131405532684431) (lf 981896874993221672) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 14966161420) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3506545) (lf 1044926379995103270) (lf 1187857)) (node (lf 1098979476296319124) (lf 819750793317302296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549291054346862616) (lf 9298140893534214635566) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 8255332411) (lf 14966161468) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429905047) (lf 900805692213452828) (lf 990889781804892210) (lf 14429905047)) (node (lf 516151) (lf 1135030259721961496) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 8265042165009354391606) (lf 1843297) (lf 1843297)) (node (lf 17249050865) (lf 8559955857719852957704) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 1080973869248479267) (lf 134148204101692) (lf 1319067)) (node (lf 48933166948361) (lf 8265060165114212745244) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 8265105225299742343240) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227943) (lf 990883183660941324) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760533807327459983364) (lf 3277139) (lf 9002839851673342902292) (lf 79791760533807327459983364)) (node (lf 12953444497) (lf 7527136352371890192400) (lf 12953444497) (lf 12953444497)) (node (lf 14430134419) (lf 1135030259721961512) (lf 14430134419) (lf 14430134419)) (node (lf 1675403390463279156) (lf 1099000914557960212) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 3422740499) (lf 3539325) (lf 1098987168514752554) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 981883680853491736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 8264979113515059462196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019261) (lf 1099000917913403462) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1269787) (lf 117660831105064) (lf 111063023042616) (lf 1269787)) (node (lf 1597507) (lf 6715398554930970476572) (lf 1597507) (lf 1597507)) (node (lf 876647) (lf 7527172404258653405242) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 801715507710803976) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 702640708586242064) (lf 945863681135755332) (lf 2214830105)) (node (lf 1663051) (lf 900815587817930792) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 8855419052257054507084) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 1098976173398310924) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 107756703416332) (lf 90117)) (node (lf 4362346521) (lf 837748699420622864) (lf 990899677409542212) (lf 4362346521)) (node (lf 120410416455883) (lf 1080959575597105192) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930661) (lf 8265105228598277226574) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 79174032212100) (lf 3178841) (lf 990873288056471572) (lf 79174032212100)) (node (lf 131954281660560) (lf 8855301925681393827856) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 7379508373079091216430) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662517) (lf 1004411579695415334) (lf 16443662517) (lf 16443662517))) (node (node (lf 10134659219) (lf 109964249595939) (lf 15570108458) (lf 10134659219)) (node (lf 35737953558581) (lf 864791188308672536) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 7600923348458071916596) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 111063493083210) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644171) (lf 131948912074792) (lf 127555697705016) (lf 3959644171)) (node (lf 1614019) (lf 7895990175650529263644) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 8265060181606887161914) (lf 1892581) (lf 1892581)) (node (lf 3482023) (lf 882780298319200264) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3440955) (lf 107759387836428) (lf 1204363)) (node (lf 1876149) (lf 7526974222785304559632) (lf 127556905664586) (lf 1876149)) (node (lf 51132458688581) (lf 918834384642424872) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 1004403881100640264) (lf 16175194319) (lf 16175194319))) (node (node (lf 42332338626571) (lf 3408225) (lf 9932996628) (lf 42332338626571)) (node (lf 133602810945683) (lf 783712100156669976) (lf 133602810945683) (lf 133602810945683)) (node (lf 134155184144532) (lf 7896044228741662457902) (lf 134155184144532) (lf 134155184144532)) (node (lf 7986667575) (lf 122607492366386) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029701) (lf 107212852920344) (lf 9002839868166017318962) (lf 29138736029701)) (node (lf 105565532897460) (lf 963875879145439256) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709890977997) (lf 8855355988668131672116) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 884831) (lf 1007727) (lf 1007727))) (node (node (lf 33537050976269) (lf 1008913531129298998) (lf 1044942872669356092) (lf 33537050976269)) (node (lf 47834058006599) (lf 7084369465202851627036) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 8043699256020504772672) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 891787498916200456) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1613957) (lf 3260741) (lf 884748) (lf 1613957)) (node (lf 31338833174537) (lf 6715398548333900709904) (lf 884824) (lf 31338833174537)) (node (lf 13758972100) (lf 1008911876090232872) (lf 13758972100) (lf 13758972100)) (node (lf 17248952553) (lf 12818284556) (lf 17248952553) (lf 17248952553))) (node (node (lf 3154239495) (lf 3178861) (lf 91266713354278) (lf 3154239495)) (node (lf 64325524299797) (lf 102258474024984) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108007568553951430) (lf 8043699246124900122670) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134952) (lf 122607895248952) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1677910035) (lf 119859854393368) (lf 909824988512075826) (lf 1677910035)) (node (lf 68723839311931) (lf 1080976068271767576) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053652125) (lf 7084387493895012302902) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 882780298318807048) (lf 1958111) (lf 1958111))) (node (node (lf 120957017759892) (lf 1008913531800387648) (lf 15570108476) (lf 120957017759892)) (node (lf 8486430125394151096454) (lf 8855301932278463594524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 8855446067257749012544) (lf 15638257863) (lf 15638257863)) (node (lf 3473693) (lf 990866692060708872) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1122313) (lf 3391821) (lf 945837291111530516) (lf 1122313)) (node (lf 11142112669538808283150) (lf 8043591143241168617488) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8781650092016033906830) (lf 981897974504865832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1004403881905946644) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 3277173) (lf 12348489770) (lf 1224996691971784716)) (node (lf 65424767508503) (lf 927837185984806936) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608357357961242) (lf 7084369478396991160372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 13154115652) (lf 16980599003) (lf 16980599003))) (node (node (lf 48929945346057) (lf 98960543219752) (lf 12348522552) (lf 48929945346057)) (node (lf 1564847) (lf 837755296490520604) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450695200) (lf 8855355989767643299894) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105537) (lf 747672310840082440) (lf 2105537) (lf 2105537))) (node (node (lf 1269911) (lf 1008918479804039244) (lf 111063828348996) (lf 1269911)) (node (lf 12101532535098123517960) (lf 8265105201110486532124) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16175145191) (lf 9298140907827865796680) (lf 16175145191) (lf 16175145191)) (node (lf 3457321) (lf 107756703268876) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 115454224334860) (lf 90119)) (node (lf 6510092321) (lf 927820693310210064) (lf 909835983628353606) (lf 6510092321)) (node (lf 120410282221707) (lf 864790088797028392) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408012) (lf 9298167937122211463254) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 109960827576454) (lf 3359067) (lf 107762072190996) (lf 109960827576454)) (node (lf 32439150206995) (lf 8043681215233716191248) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443400389) (lf 8043591159733843034158) (lf 16443400389) (lf 16443400389)) (node (lf 2072821) (lf 122606687289382) (lf 2072821) (lf 2072821))) (node (node (lf 12013723795) (lf 79167521841168) (lf 127550328864810) (lf 12013723795)) (node (lf 35737953558553) (lf 1080963973643681816) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 8855301945472603127860) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245789) (lf 14093639762) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 900827139535339566) (lf 990893079266000952) (lf 12550643867)) (node (lf 1613893) (lf 9297942725255005323292) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 9298140900131284402234) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 74772696760328) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3277117) (lf 108858899480588) (lf 1089541)) (node (lf 56628003282983) (lf 810727101253877776) (lf 1044946171204403274) (lf 56628003282983)) (node (lf 51132458688525) (lf 864793387331960872) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911055) (lf 1004411577682149384) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887580933094851559428) (lf 3514795) (lf 990873289130475540) (lf 9887580933094851559428)) (node (lf 1089973376486105234) (lf 864776894657298456) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 48934106587159) (lf 7896071250339426730030) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023607) (lf 14966734898) (lf 2023607) (lf 2023607))) (node (node (lf 10182836929063844724740) (lf 107214061027352) (lf 11945869362) (lf 10182836929063844724740)) (node (lf 67624059232299) (lf 1135012667535654936) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853149) (lf 8855364995867386429492) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 16376389748) (lf 2105595) (lf 2105595))) (node (node (lf 85835946946058649289785356) (lf 900825483422728227) (lf 13288128572) (lf 85835946946058649289785356)) (node (lf 98531217785703672605851654) (lf 7084387479601361141788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 7896134310629814681664) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 9127526408) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 120952453791756) (lf 4764803079)) (node (lf 1333096278779019272) (lf 7895990169053459496976) (lf 134155183489116) (lf 1333096278779019272)) (node (lf 1695823) (lf 963880277192015912) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 111063492804620) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 3342701) (lf 909818390100131878) (lf 9731956871)) (node (lf 101716973740181) (lf 113254932480024) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 8855364992568851546158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999036600) (lf 122608834625596) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 3691175955) (lf 131954482479128) (lf 120958225186866) (lf 3691175955)) (node (lf 35738221977629) (lf 981902372551442456) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 7896071254737473241142) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 990866690986311688) (lf 8658067569) (lf 8658067569))) (node (node (lf 516129) (lf 1135012667535679552) (lf 127550328864828) (lf 516129)) (node (lf 48933166964805) (lf 8043681221830785957916) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 8265060189303468556360) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 882786895388639244) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541129293829) (lf 3440975) (lf 7305712375291212873748) (lf 22541129293829)) (node (lf 11745419407) (lf 8855256889685120040976) (lf 11745419407) (lf 11745419407)) (node (lf 63228026183699) (lf 1008923970718318632) (lf 63228026183699) (lf 63228026183699)) (node (lf 9224480056519836713138) (lf 1004411578487455764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 3449251) (lf 491562) (lf 10805715081)) (node (lf 93696104730989123407757334) (lf 819754091852234776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 8043600170231632674868) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 122608700719172) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846101) (lf 105557613084712) (lf 1044936275599523896) (lf 48932092846101)) (node (lf 11806492703664705601592) (lf 927827290380107804) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564941984) (lf 9298167919530025418806) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 1044909887320309768) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 981902379597906006) (lf 9002920942854914785348) (lf 1237135)) (node (lf 128106595131529) (lf 8855446047466539712540) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 8265069198701746569292) (lf 16175145161) (lf 16175145161)) (node (lf 3244331) (lf 134148203560972) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 7248248844) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1080943082922508304) (lf 127556637229126) (lf 12953329809)) (node (lf 129206509461643) (lf 963869282075574312) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211051) (lf 9298240000213807661152) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885787659) (lf 3490139) (lf 111060607123476) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 7600977371862391160848) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14832672917) (lf 6863008546213539004462) (lf 14832672917) (lf 14832672917)) (node (lf 2007221) (lf 12818284586) (lf 2007221) (lf 2007221))) (node (node (lf 14161436819) (lf 864770297587589136) (lf 127550597431338) (lf 14161436819)) (node (lf 31339638497305) (lf 918836583665713176) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555702301) (lf 8043681235024925491252) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975708) (lf 1826904) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627467) (lf 864790088998453300) (lf 990893080339775544) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 7379508363183486566428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 7600959383852160712768) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 1098953083654209544) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 111056580591628) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 900799095143464976) (lf 1098989367538319434) (lf 88859811120682653817520134)) (node (lf 59928551661581) (lf 1008908577555300392) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 122604674023432) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474236461060) (lf 3228003) (lf 97867675353126) (lf 9887797112474236461060)) (node (lf 31339638579221) (lf 963856087935844376) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 9298023799943902789678) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 1099000916571226162) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312403) (lf 107215269134360) (lf 1098976173398392882) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 981894675969933336) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305037) (lf 8855401024664405458996) (lf 15101305037) (lf 15101305037)) (node (lf 2105535) (lf 14966161496) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 918841539252813888) (lf 13556596796) (lf 85837127663781805736230924)) (node (lf 113812943986823) (lf 8855274910680699322396) (lf 113812943986823) (lf 113812943986823)) (node (lf 7986815079) (lf 9298086860234290741312) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 134149546344456) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 1044956066809085964) (lf 11208302727)) (node (lf 1333122668064743432) (lf 9297942718657935556624) (lf 115455969394770) (lf 1333122668064743432)) (node (lf 12322920488879339945998) (lf 1135017065582231592) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332435) (lf 1826828) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745222791) (lf 3441009) (lf 127554489745446) (lf 11745222791)) (node (lf 12416622741) (lf 131948911853592) (lf 12416622741) (lf 12416622741)) (node (lf 53332287234073) (lf 9298122879135705120814) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389615707) (lf 14965997628) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 783712101566103580) (lf 945853785531105330) (lf 14429642899)) (node (lf 11658900734477227950108) (lf 1080983764853276696) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827035) (lf 9298023804341949300790) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 666607515668217864) (lf 8657969217) (lf 8657969217))) (node (node (lf 516119) (lf 963880284506996808) (lf 120953527566396) (lf 516119)) (node (lf 48933166964745) (lf 7600977378459460927516) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454243881) (lf 8855365006862502707272) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522847) (lf 91263491948556) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3162451) (lf 828743699323617300) (lf 40133852274697)) (node (lf 1581231) (lf 8855274904083629555728) (lf 1581231) (lf 1581231)) (node (lf 12470512453668770955282) (lf 1080983764853276712) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1675407238955417700) (lf 1004418175557320724) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1812111379) (lf 3391869) (lf 13288128554) (lf 1812111379)) (node (lf 135802102669479) (lf 918833285130780696) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 7084387492795500675124) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 14966898758) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 109964249595944) (lf 882806687940509752) (lf 84628054252200188107210772)) (node (lf 12953526433) (lf 1080949679992406044) (lf 12953526433) (lf 12953526433)) (node (lf 876645) (lf 8265006138411358617658) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 97865662087176) (lf 3252619) (lf 3252619))) (node (node (lf 1826959) (lf 1008926176385433690) (lf 127556503011396) (lf 1826959)) (node (lf 1044945627757707400) (lf 819750793317302312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742763) (lf 8855401037858544992332) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 909824986230177804) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 945863679390810124) (lf 1597573)) (node (lf 319523) (lf 6641530507245635469328) (lf 108858899628102) (lf 319523)) (node (lf 8634004080183119200394) (lf 1135006070465789992) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927727) (lf 122604673400840) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 3277149) (lf 115458653700116) (lf 13624270987)) (node (lf 100617462112403) (lf 8855401004873196158992) (lf 100617462112403) (lf 100617462112403)) (node (lf 120960373522580) (lf 8264961095818015064110) (lf 120960373522580) (lf 120960373522580)) (node (lf 7986896983) (lf 1826858) (lf 7986896983) (lf 7986896983))) (node (node (lf 29138736029715) (lf 900799095143686160) (lf 101167015591986) (lf 29138736029715)) (node (lf 106115288719541) (lf 1135009369000722456) (lf 106115288719541) (lf 106115288719541)) (node (lf 12839366271999406604316) (lf 7600977391653600460852) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056891) (lf 15570108511) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 963877534721294388) (lf 909834881834975292) (lf 1286173)) (node (lf 13490495621) (lf 8043591149838238384156) (lf 13490495621) (lf 13490495621)) (node (lf 7852597349) (lf 8855337980866691924032) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 882780299661443080) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122437) (lf 3547567) (lf 14093533196) (lf 1122437)) (node (lf 100067236438150) (lf 1008885487810969616) (lf 14093746258) (lf 100067236438150)) (node (lf 12249124504285601103884) (lf 918839882200645672) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723052) (lf 122606686879756) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 3178857) (lf 882796790993616934) (lf 3154255887)) (node (lf 64324987412501) (lf 1134992876326060056) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215151126) (lf 8855337970971087274030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577798329) (lf 12819300408) (lf 16577798329) (lf 16577798329))) (node (node (lf 12147990677) (lf 112155286855704) (lf 891810590002561074) (lf 12147990677)) (node (lf 1126004372998078618) (lf 927853678659469336) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218653) (lf 9298140896832749518900) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056383) (lf 134155384815724) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489084564) (lf 963877535526600768) (lf 111057922768956) (lf 990879889489084564)) (node (lf 127008023109831) (lf 7600923335263932383260) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798631) (lf 9298122889031309770816) (lf 7986798631) (lf 7986798631)) (node (lf 3473689) (lf 990866690986934280) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 134148204101644) (lf 11208417415)) (node (lf 10994736874783047434250) (lf 7379508356586416799760) (lf 1044956067077619804) (lf 10994736874783047434250)) (node (lf 1071978770998051014) (lf 1008918473160097832) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 134155384815628) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 3539313) (lf 91266713583654) (lf 9346855575561)) (node (lf 1499191) (lf 837765192095219736) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8855446057362144362542) (lf 1794139) (lf 1794139)) (node (lf 8255266907) (lf 134153237332028) (lf 8255266907) (lf 8255266907))) (node (node (lf 963870385950048390) (lf 900827138327379996) (lf 1044932977333436466) (lf 963870385950048390)) (node (lf 516143) (lf 1135039055815114776) (lf 516143) (lf 516143)) (node (lf 53332555800609) (lf 8855337975369133785142) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249050849) (lf 666607518889443336) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319063) (lf 1080973869248479299) (lf 7453376426261984362564) (lf 1319063)) (node (lf 57729259970569) (lf 8855355975473992138780) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 8855401035659521736776) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309863) (lf 1098969576328445964) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760605864921497911300) (lf 3293523) (lf 882786895388966932) (lf 79791760605864921497911300)) (node (lf 16174817455) (lf 7600923328666862616592) (lf 16174817455) (lf 16174817455)) (node (lf 16309248211) (lf 1135039055815114792) (lf 16309248211) (lf 16309248211)) (node (lf 13724936101522781798452) (lf 1004400584578973734) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570224147) (lf 3359103) (lf 945866977925742634) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 1008905279020367896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 8855274923874838855732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366109) (lf 13557555274) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378259) (lf 123151745089571) (lf 909828285704781880) (lf 1946378259)) (node (lf 565315) (lf 7084333436405832597532) (lf 565315) (lf 565315)) (node (lf 942183) (lf 8043681238323460374586) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 9002812823478508863496) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 79167521751056) (lf 990899676335767620) (lf 2214830097)) (node (lf 50033081294923) (lf 918829986595848232) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 9298140910026889052236) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 101159096745996) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 108856349261836) (lf 155653)) (node (lf 6509830169) (lf 864770297587499024) (lf 1044942872938086468) (lf 6509830169)) (node (lf 129206509478091) (lf 1135002771930857512) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 9298239990318203011150) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900799099506311300) (lf 3211609) (lf 81371108704276) (lf 900799099506311300)) (node (lf 1466419) (lf 9298023783451228373008) (lf 1466419) (lf 1466419)) (node (lf 14832787653) (lf 7527082325669036064814) (lf 14832787653) (lf 14832787653)) (node (lf 139104664576181) (lf 12819152934) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 79167186206736) (lf 884778) (lf 10403094675)) (node (lf 31339772813353) (lf 900819985864507416) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555817037) (lf 7896071253637961613364) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658419772) (lf 1098989372571549770) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107389979) (lf 138546786926627) (lf 12348915768) (lf 6107389979)) (node (lf 1630403) (lf 8043564128240474112028) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 8855355991966666555450) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 891787497708158984) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1098986069003108364) (lf 1597579)) (node (lf 15302295684) (lf 8855139796094808195088) (lf 13556875338) (lf 15302295684)) (node (lf 59928551710789) (lf 1008906378532012072) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194287) (lf 105012487749640) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559941) (lf 3440993) (lf 134150351650836) (lf 15944059559941)) (node (lf 837769598330101906) (lf 810733698323546136) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1761367) (lf 8264979110216524578862) (lf 1761367) (lf 1761367)) (node (lf 2023667) (lf 1004410480989077554) (lf 2023667) (lf 2023667))) (node (node (lf 83417800140907063963435012) (lf 2684641304) (lf 882803388063383602) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 981890277923356696) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 9298077846437966217268) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 1826924) (lf 974959) (lf 974959))) (node (node (lf 51129237020685) (lf 878307492936286266) (lf 107759387836476) (lf 51129237020685)) (node (lf 47834057990151) (lf 7527091322972686172188) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 8265060184905422045248) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 891787500258377736) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3293509) (lf 16375513100) (lf 1105927)) (node (lf 57728185999399) (lf 7084333429808762830864) (lf 16375513176) (lf 57728185999399)) (node (lf 14765629642) (lf 1080969471201902632) (lf 14765629642) (lf 14765629642)) (node (lf 140753663541480) (lf 14965768204) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723143) (lf 3244397) (lf 107763280150566) (lf 5301723143)) (node (lf 11363716799950966136882) (lf 105557411561496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 999917328870719638) (lf 8265060175009817395246) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153056760913526968) (lf 122607895412792) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1677910023) (lf 123158389325848) (lf 9002920932959310135346) (lf 1677910023)) (node (lf 33539064504349) (lf 1135019264605519896) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 7527109351664846848054) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1958079) (lf 909801896485683208) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 1080969471201902627) (lf 884796) (lf 270363)) (node (lf 8486466154191170060422) (lf 9298023790048298139676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 9298167925027583557696) (lf 15638257831) (lf 15638257831)) (node (lf 3490077) (lf 1044909887589253128) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271623) (lf 3457357) (lf 6789203541226405904404) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 8264952072126085890064) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 1008919572671741992) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 105013293056020) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 3309941) (lf 101160975794218) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 1008901980485435416) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 7379517383576880857140) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 14966882372) (lf 16980598971) (lf 16980598971))) (node (node (lf 18143619751945) (lf 100059182333987) (lf 945857082320977976) (lf 18143619751945)) (node (lf 1581121) (lf 864776894657396764) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450662432) (lf 9298077847537477845046) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 17248952545) (lf 74770817564680) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269903) (lf 963883583041880142) (lf 7748542345840383574084) (lf 1269903)) (node (lf 128106595147973) (lf 8855401011470265925660) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 8855446071655795523656) (lf 15638257865) (lf 15638257865)) (node (lf 3506473) (lf 344076) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 155655) (lf 3408183) (lf 5906071564) (lf 155655)) (node (lf 10805813393) (lf 963849490866044944) (lf 9002920943954426413126) (lf 10805813393)) (node (lf 129206375243915) (lf 900818886352863272) (lf 129206375243915) (lf 129206375243915)) (node (lf 13429788191944845590604) (lf 9298239994716249522262) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 109960827576452) (lf 3391835) (lf 882786898073387028) (lf 109960827576452)) (node (lf 63225878454323) (lf 8265042144118633463824) (lf 63225878454323) (lf 63225878454323)) (node (lf 14161584277) (lf 8264952088618760306734) (lf 14161584277) (lf 14161584277)) (node (lf 16980549813) (lf 1099000915765919782) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 79169333821456) (lf 7248478250) (lf 14161207443)) (node (lf 31339772715033) (lf 1135007169977434136) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398229021) (lf 9298023803242437673012) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 14966997074) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 1044936275599753272) (lf 14698127515)) (node (lf 11953940561512800755778) (lf 6715425576528734748700) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990887) (lf 9298167921729048674362) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 990866690986704904) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1098987168514752524) (lf 872488965)) (node (lf 56628540203047) (lf 819734300642836496) (lf 1098989367538155594) (lf 56628540203047)) (node (lf 59928551710733) (lf 900822184887795752) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911023) (lf 9127583752) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797105876965343236) (lf 3539297) (lf 1044916484659019796) (lf 9887797105876965343236)) (node (lf 1089973376620322962) (lf 900805692213133336) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 65426915254343) (lf 8043645202929371578414) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880279) (lf 1004418177570586674) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931262867980292) (lf 107214463729688) (lf 97862440943666) (lf 10182836931262867980292)) (node (lf 32439015923739) (lf 918844280247222296) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766861) (lf 9298086853637220974644) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105591) (lf 122609640079442) (lf 2105591) (lf 2105591))) (node (node (lf 85837127537679366701088780) (lf 900827140743299136) (lf 990900775847247932) (lf 85837127537679366701088780)) (node (lf 98531217821732469624815622) (lf 7379535384781250838556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007269) (lf 8043708263219759530048) (lf 2007269) (lf 2007269)) (node (lf 3195157) (lf 120955406614536) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 127550328864780) (lf 4765048839)) (node (lf 1333122668064743462) (lf 8043564121643404345360) (lf 15570141288) (lf 1333122668064743462)) (node (lf 43435743043599) (lf 981894675969933352) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679219) (lf 122609103093772) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 3285391) (lf 115459861659686) (lf 13892722831)) (node (lf 134702591025331) (lf 117653515862040) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348809) (lf 9298086850338686091310) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753864818872) (lf 1564732) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 5838659591) (lf 138551552344088) (lf 127555295051826) (lf 5838659591)) (node (lf 68723839311925) (lf 1080981565829988376) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 8043645207327418089526) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 1044909887320064008) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 1135014321366990912) (lf 7248478268) (lf 221207)) (node (lf 57729259987013) (lf 8265042150715703230492) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8855355999663247949896) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 909808493555515404) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133315338245) (lf 3457359) (lf 7453286327881157722132) (lf 40133315338245)) (node (lf 16040452263) (lf 7084387473004291375120) (lf 16040452263) (lf 16040452263)) (node (lf 12470512453668972421186) (lf 1080981565829988392) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007157) (lf 909832138022010900) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 3187075) (lf 120952453562410) (lf 87970662170760)) (node (lf 101717107957927) (lf 837768490630152216) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 8264961099116549947444) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 1099000917779185732) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846089) (lf 107215269134376) (lf 101162318004280) (lf 48932092846089)) (node (lf 96718788228421268288241696) (lf 963856087935942684) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1153045214564941984) (lf 9298239977124063477814) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 74774038790152) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 1008923977362178134) (lf 115461874925636) (lf 1564823)) (node (lf 127556839325892) (lf 9298167905236374257692) (lf 127556839325892) (lf 127556839325892)) (node (lf 1080992019110461640) (lf 8855365009061525962828) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260715) (lf 828760191729549324) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 891820483057057804) (lf 1106053)) (node (lf 15100813457) (lf 1134986279256260624) (lf 13288439878) (lf 15100813457)) (node (lf 129207314768011) (lf 981883680853491752) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211047) (lf 122604673818632) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033271307) (lf 3539291) (lf 7748542319452104507412) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 7896125277042280857616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482261) (lf 7527091332868290822190) (lf 16443482261) (lf 16443482261)) (node (lf 139104664461493) (lf 14965768234) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 864770297789153296) (lf 134148204101674) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 981886979388424216) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057693) (lf 8265042163909842763828) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754468946140) (lf 14765514844) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111115) (lf 878307492533633076) (lf 9003002001051137835064) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 7527082315773431414812) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990851) (lf 7896107289032050409536) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 7305793433487435923464) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 990902974870536204) (lf 4630618117)) (node (lf 100617059360903) (lf 918813493921382416) (lf 14093582418) (lf 100617059360903)) (node (lf 59929625468941) (lf 1080966172666970152) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129856946281) (lf 1004423672310235144) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3260771) (lf 828753594928267302) (lf 1171471)) (node (lf 64325255864371) (lf 981870486713761816) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003799) (lf 7527172397661583638574) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577650871) (lf 122607895019576) (lf 16577650871) (lf 16577650871))) (node (node (lf 12147925139) (lf 109955994902552) (lf 107764085456946) (lf 12147925139)) (node (lf 138001260109979) (lf 1008916274136809496) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980386013) (lf 9298122882434240004148) (lf 16980386013) (lf 16980386013)) (node (lf 2056439) (lf 134155384815704) (lf 2056439) (lf 2056439))) (node (node (lf 121506572230805) (lf 927847081589604387) (lf 945866977925742652) (lf 121506572230805)) (node (lf 127008023060679) (lf 9297996768450533867548) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 8043744292016778559552) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 945830694444744712) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 120953527566348) (lf 13355786375)) (node (lf 58827831894059) (lf 6715425569931664982032) (lf 120953527566424) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 927853678659469352) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8255332403) (lf 122609640030220) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706439) (lf 3457393) (lf 11140956198) (lf 13892706439)) (node (lf 16443187381) (lf 138546786926616) (lf 16443187381) (lf 16443187381)) (node (lf 1549291054346977352) (lf 8265123225404600696878) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8389615675) (lf 120959097602108) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 878307490923020316) (lf 97863783350322) (lf 12282159239)) (node (lf 532543) (lf 1135026961187029016) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 7527172402059630149686) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 81372987424776) (lf 8657838145) (lf 8657838145))) (node (node (lf 516111) (lf 981894683016511560) (lf 1098999263142838332) (lf 516111)) (node (lf 57729259986953) (lf 7896125283639350624284) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227497) (lf 9298086864632337252424) (lf 62129454227497) (lf 62129454227497)) (node (lf 3162407) (lf 11140382732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40134926016521) (lf 3195219) (lf 101165002326036) (lf 40134926016521)) (node (lf 1433745) (lf 9297996761853464100880) (lf 1433745) (lf 1433745)) (node (lf 14698602707) (lf 1135026961187029032) (lf 14698602707) (lf 14698602707)) (node (lf 13724936101522781798452) (lf 122605479329812) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 3416479) (lf 945864778902454314) (lf 3422724115)) (node (lf 135801968418983) (lf 927840484519739416) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 7379535397975390371892) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084845) (lf 1004418178912763974) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252200188107210760) (lf 112155286634531) (lf 108863999754296) (lf 84628054252200188107210760)) (node (lf 17248559289) (lf 1134992876326158364) (lf 17248559289) (lf 17248559289)) (node (lf 942181) (lf 8855301948771138011194) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 7748434226463977652232) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627507527822) (lf 1080987068958376032) (lf 13154222148) (lf 8191210140627507527822)) (node (lf 127556839325832) (lf 837765192095219752) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960491) (lf 9298122895628379537484) (lf 7449960491) (lf 7449960491)) (node (lf 3440943) (lf 11945787404) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138823) (lf 3326265) (lf 107758045659148) (lf 1138823)) (node (lf 352291) (lf 6862891436130552741904) (lf 1098987168515063878) (lf 352291)) (node (lf 8634058123378647646346) (lf 837769590141796392) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449731119) (lf 1004384089891045384) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 3293533) (lf 9932832788) (lf 13624369291)) (node (lf 133602945179827) (lf 8855419019271705673744) (lf 133602945179827) (lf 133602945179827)) (node (lf 134155184259220) (lf 8855256906177794457646) (lf 134155184259220) (lf 134155184259220)) (node (lf 7986896951) (lf 14966161450) (lf 7986896951) (lf 7986896951))) (node (node (lf 29139004465171) (lf 900827137522073616) (lf 828760193877082162) (lf 29139004465171)) (node (lf 12416639157) (lf 900825483422728216) (lf 12416639157) (lf 12416639157)) (node (lf 105181121531399715726917660) (lf 7896125296833490157620) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1056887) (lf 15571083368) (lf 1056887) (lf 1056887))) (node (node (lf 15944730714125) (lf 1008913530995081268) (lf 13153894460) (lf 15944730714125)) (node (lf 13758931077) (lf 8264952078723155656732) (lf 13758931077) (lf 13758931077)) (node (lf 7047258181) (lf 9298059838636526469184) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 8117450172732132589576) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 720908) (lf 13221568645)) (node (lf 126456052433063) (lf 1080943082922639376) (lf 134154512400466) (lf 126456052433063)) (node (lf 121509793849541) (lf 927847081589604392) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200723048) (lf 14965620748) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 3211625) (lf 11140562982) (lf 5301739535)) (node (lf 33538930286613) (lf 95660598951960) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 9298059828740921819182) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 17248985321) (lf 14966784056) (lf 17248985321) (lf 17248985321))) (node (node (lf 12147925125) (lf 112163272884248) (lf 9002902918560800620594) (lf 12147925125)) (node (lf 137451705688218) (lf 963882476215304216) (lf 137451705688218) (lf 137451705688218)) (node (lf 16980353229) (lf 8855446060660679245876) (lf 16980353229) (lf 16980353229)) (node (lf 2023663) (lf 666607512983797768) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084564) (lf 981891934036115520) (lf 14093533244) (lf 990879889489084564)) (node (lf 118211393151111) (lf 7896071240443822080028) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 8265123235300205346880) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 1044909887320686600) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 91269397528596) (lf 13355901063)) (node (lf 10994736881380117200906) (lf 7527082309176361648144) (lf 1098999263142969436) (lf 10994736881380117200906)) (node (lf 999912930287337614) (lf 1080976068271767592) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 1004393986301149204) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143082815497) (lf 3178869) (lf 828760191729549354) (lf 18143082815497)) (node (lf 31339772796967) (lf 864786790262095896) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 9298167915131978907694) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 134155384815676) (lf 8255135803) (lf 8255135803))) (node (node (lf 13745439023113) (lf 963877533110681628) (lf 882806686598266936) (lf 13745439023113)) (node (lf 1581247) (lf 783712100156768284) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695256) (lf 9298059833138968330294) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050817) (lf 6789149491433807593480) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 1080973874818842696) (lf 108864805060676) (lf 1319055)) (node (lf 57730333745161) (lf 9298077833243826683932) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 9298122893429356281928) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326247) (lf 97859890659340) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760605869319544422404) (lf 3342675) (lf 909808493555843092) (lf 79791760605869319544422404)) (node (lf 1581201) (lf 7896071233846752313360) (lf 1581201) (lf 1581201)) (node (lf 14698569875) (lf 6715425586424339398702) (lf 14698569875) (lf 14698569875)) (node (lf 1675407238955302964) (lf 1004403883113906214) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 3422773267) (lf 3383707) (lf 14093533226) (lf 3422773267)) (node (lf 9076653869361651826838) (lf 1080962874132037656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 9297996781644673400884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366077) (lf 13556768842) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 123151745310760) (lf 115461069619256) (lf 3959660571)) (node (lf 581699) (lf 7379481341585722294300) (lf 581699) (lf 581699)) (node (lf 942187) (lf 8265042167208377647162) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 828737102253850632) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 783705503086870544) (lf 1044942872669519940) (lf 4362346525)) (node (lf 50033081278475) (lf 927837185984806952) (lf 50033081278475) (lf 50033081278475)) (node (lf 137454927306954) (lf 8855446073854818779212) (lf 137454927306954) (lf 137454927306954)) (node (lf 3162419) (lf 12348489740) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 111055640952844) (lf 286725)) (node (lf 4362346513) (lf 900799095143333904) (lf 1098986069003436100) (lf 4362346513)) (node (lf 113813212455051) (lf 819754091852234792) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314408036) (lf 8265123247394833252438) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 900799099506311300) (lf 3277145) (lf 1098959680723976212) (lf 900799099506311300)) (node (lf 32439284441139) (lf 7527172381168909221904) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 7600869301964008489006) (lf 16443482323) (lf 16443482323)) (node (lf 16443662517) (lf 14966636582) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 79169333690384) (lf 16375513130) (lf 12013707411)) (node (lf 31339772813337) (lf 918834384642424856) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 8043645206227906461748) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 1099000918181838922) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361555) (lf 138546787147816) (lf 134152767569976) (lf 10537361555)) (node (lf 1663171) (lf 8264925057125391384604) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 9298077849736501100602) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 9127297032) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3522875) (lf 909835981346619404) (lf 1597587)) (node (lf 1368103) (lf 9297861653864642740240) (lf 945866978328461386) (lf 1368103)) (node (lf 42336231399437) (lf 1080963973643681832) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943823) (lf 122604673794056) (lf 16040943823) (lf 16040943823))) (node (node (lf 42332338626565) (lf 3473761) (lf 81371108933652) (lf 42332338626565)) (node (lf 1089973376620331187) (lf 819740897712504856) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 48934106587207) (lf 7379562416274619760686) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023655) (lf 1004411580500721714) (lf 2023655) (lf 2023655))) (node (node (lf 10182728842672787832836) (lf 4496621592) (lf 891810587452342322) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 1008911876090232856) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853197) (lf 7896134304032744914996) (lf 14832853197) (lf 14832853197)) (node (lf 909375) (lf 16376127604) (lf 909375) (lf 909375))) (node (node (lf 51131384569877) (lf 963877535123947578) (lf 1098986069003108412) (lf 51131384569877)) (node (lf 98531217821735768226848834) (lf 8264961085922410414108) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 8855355995265201438784) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 909801898767892488) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1044950569250865164) (lf 1543577607)) (node (lf 57727112241161) (lf 7379481334988652527632) (lf 127558113624156) (lf 57727112241161)) (node (lf 120960038027460) (lf 1135012667535654952) (lf 120960038027460) (lf 120960038027460)) (node (lf 1990771) (lf 122608700391436) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 3260781) (lf 882796792335859750) (lf 5301985295)) (node (lf 11363716799950966136852) (lf 109955994943512) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1108007568553951382) (lf 8855355985369596788782) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999134904) (lf 1099000916973879352) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 3691192343) (lf 131948911812632) (lf 115460666966066) (lf 3691192343)) (node (lf 68723570860085) (lf 1080977167783411736) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 7379562420672666271798) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 9126903816) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 1080971125838446656) (lf 16375513148) (lf 270359)) (node (lf 8486466157489704943750) (lf 7527172387765978988572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 9298239982621621616704) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1098953083654602760) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541129293831) (lf 3359055) (lf 801722101559345172) (lf 22541129293831)) (node (lf 11142328850567594852366) (lf 8855247882485865283600) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 1080977167783411752) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 122605479100436) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 3342709) (lf 990893079265738794) (lf 1224996691971768328)) (node (lf 93694038668630720082395158) (lf 1080959575597105176) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 7527091336166825705524) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 1004418178778546244) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 100060054863912) (lf 101160975827000) (lf 31337759285257)) (node (lf 70922862567481) (lf 900805692213231644) (lf 70922862567481) (lf 70922862567481)) (node (lf 140752589668572) (lf 8265123229802647207990) (lf 140752589668572) (lf 140752589668572)) (node (lf 17248821441) (lf 882780298319052808) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564827) (lf 1080977167783411747) (lf 8117477227315245695044) (lf 1564827)) (node (lf 110514274869385) (lf 8265123215508996046876) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145189) (lf 9298167929425630068808) (lf 16175145189) (lf 16175145189)) (node (lf 3162411) (lf 5905924108) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 120952453562380) (lf 155659)) (node (lf 12953329821) (lf 981863889643962384) (lf 13288276038) (lf 12953329821)) (node (lf 129207314800843) (lf 918833285130780712) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358860) (lf 9298167939321234718810) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1138699) (lf 3440987) (lf 7453376399873705295892) (lf 1138699)) (node (lf 63225878437907) (lf 8855337954478412857360) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443400341) (lf 8855247898978539700270) (lf 16443400341) (lf 16443400341)) (node (lf 2007269) (lf 122607492284458) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 810727101253836816) (lf 134148203937834) (lf 12013756563)) (node (lf 35737953542185) (lf 864793387331960856) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605853) (lf 7527172400960118521908) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975708) (lf 1564760) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 1008913530592428078) (lf 101162318233656) (lf 12550627475)) (node (lf 11953832472922519257092) (lf 6862999529118679597084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892547) (lf 9298239979323086733370) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 1044909887320457224) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 13556596748) (lf 1409359877)) (node (lf 56628540137479) (lf 837748699420753936) (lf 990902975944425546) (lf 56628540137479)) (node (lf 59929625468997) (lf 918836583665713192) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040714415) (lf 14966390792) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887797112474236461066) (lf 3162467) (lf 11140415526) (lf 9887797112474236461066)) (node (lf 1482805) (lf 918820090991050776) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 8265006131814288850990) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880247) (lf 122607492595762) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182836931263069331460) (lf 105557411520536) (lf 990889780730888242) (lf 10182836931263069331460)) (node (lf 94905178124558541550665770) (lf 927851479636181016) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733389981) (lf 8043744285419708792884) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105583) (lf 1099000918718709842) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 918839882200645667) (lf 108858899480636) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 7527109337371195686940) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876165) (lf 8265069192104676802624) (lf 1876165) (lf 1876165)) (node (lf 3277077) (lf 127552476479496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 7248478220) (lf 9597689991)) (node (lf 1333122667058085896) (lf 8264925050528321617936) (lf 134155988795496) (lf 1333122667058085896)) (node (lf 12322920488879339946054) (lf 1008916274136809512) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986896979) (lf 1564684) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222795) (lf 3375473) (lf 11140792358) (lf 11745222795)) (node (lf 12148170901) (lf 119852807553048) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348761) (lf 8265105211006091182126) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056315) (lf 778300) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 85764591607836) (lf 11946262578) (lf 5838921751)) (node (lf 68723839311901) (lf 1135024762163740696) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 8265006136212335362102) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 74774038544392) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 918844288233209928) (lf 134148203937852) (lf 221199)) (node (lf 40136939708425) (lf 8855337961075482624028) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9298077857433082495048) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 9932275724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 22541666164741) (lf 3490127) (lf 97866467393556) (lf 22541666164741)) (node (lf 16040452239) (lf 7379535378184181071888) (lf 16040452239) (lf 16040452239)) (node (lf 12470404365078690807826) (lf 1135024762163740712) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329415221) (lf 9932890132) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1204243) (lf 3219847) (lf 13153894442) (lf 1204243)) (node (lf 101717107957911) (lf 864790088797028376) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 8855256909476329340980) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 13289119814) (lf 16846119099) (lf 16846119099))) (node (node (lf 84626873552489231146975240) (lf 109955994943523) (lf 1098979471933276216) (lf 84626873552489231146975240)) (node (lf 11806492703664705601568) (lf 981870486713860124) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 140752589668512) (lf 7379562422871689527354) (lf 140752589668512) (lf 140752589668512)) (node (lf 3219847) (lf 1098953083654062088) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 1080981571400237142) (lf 13154058308) (lf 1826967)) (node (lf 110514207752328) (lf 9298239962830412316700) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 8043744298613848326220) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 882803388063301644) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 909834881834975244) (lf 1138821)) (node (lf 15101075617) (lf 702640709391581200) (lf 134153707094086) (lf 15101075617)) (node (lf 8634058124478226456770) (lf 1008905279020367912) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 122609640030271) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885902347) (lf 3178845) (lf 909808494495481876) (lf 2885902347)) (node (lf 92487031319405306755432466) (lf 8265060158517142978576) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443285653) (lf 7600878309163263246382) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 122608700391466) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 878307490117713936) (lf 828760191998033970) (lf 1220629)) (node (lf 11511025036863824265240) (lf 1008908577555300376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 68725718491165) (lf 8855337974269622157364) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105000128732) (lf 14764728412) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14698373275) (lf 918833285130780707) (lf 1044936275868319800) (lf 14698373275)) (node (lf 13758963909) (lf 7600869292068403839004) (lf 13758963909) (lf 13758963909)) (node (lf 1089999768121016514) (lf 8043681241621995257920) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244301) (lf 7453367386077380771848) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 111057922768908) (lf 4630683653)) (node (lf 127005875364007) (lf 963849490866176016) (lf 120960372670546) (lf 127005875364007)) (node (lf 12249124504285601153092) (lf 1135009369000722472) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577380161132323242088) (lf 1099000913752653832) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 3309923) (lf 101166210285606) (lf 1140973579)) (node (lf 33538661834773) (lf 1008892084880637976) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215151174) (lf 7896107279136445759534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896681) (lf 1004410481391730744) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626117) (lf 109964249595928) (lf 882803390747803698) (lf 99516339626117)) (node (lf 104466155454618) (lf 1080973869248479256) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101304989) (lf 8265123228703135580212) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 120953527566399) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 927848738507571264) (lf 111056580591676) (lf 121506840682645)) (node (lf 118210990497927) (lf 7379562406379015110684) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 8265105220901695832128) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 945830695786921992) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 127550597431308) (lf 11208351879)) (node (lf 10994520702000933650442) (lf 6862999522521609830416) (lf 127550597431384) (lf 10994520702000933650442)) (node (lf 131405532717255) (lf 963882476215304232) (lf 131405532717255) (lf 131405532717255)) (node (lf 7718199347) (lf 14965997580) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892968591) (lf 3482023) (lf 134151559610406) (lf 13892968591)) (node (lf 16443154581) (lf 810743593928343576) (lf 16443154581) (lf 16443154581)) (node (lf 1549287205854838808) (lf 8855419035764380090414) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8255332443) (lf 12818677820) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642887) (lf 900805692213190684) (lf 1098976173398622258) (lf 14429642887)) (node (lf 516155) (lf 1080987063388209176) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 7896107283534492270646) (lf 1827023) (lf 1827023)) (node (lf 2105597) (lf 8117233999950018412552) (lf 2105597) (lf 2105597))) (node (node (lf 86441664369572614215221262) (lf 1008916280780783688) (lf 127550597431356) (lf 86441664369572614215221262)) (node (lf 57730333745221) (lf 8043699236229295472668) (lf 57730333745221) (lf 57730333745221)) (node (lf 57731139051561) (lf 8043744296414825070664) (lf 57731139051561) (lf 57731139051561)) (node (lf 3211559) (lf 91265370996748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40134926082057) (lf 3227987) (lf 8117396136133673811988) (lf 40134926082057)) (node (lf 1974447) (lf 7379562399781945344016) (lf 1974447) (lf 1974447)) (node (lf 16309215443) (lf 1080987063388209192) (lf 16309215443) (lf 16309215443)) (node (lf 1675407238955417652) (lf 122605479493652) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 5570207763) (lf 3506557) (lf 108858899480618) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 963869282075574296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 7527109350565335220276) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019293) (lf 122608834773062) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 84628054252200188107194376) (lf 112155286855720) (lf 891813887195267128) (lf 84628054252200188107194376)) (node (lf 1153027620231119008) (lf 6641611578635998052380) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 827427) (lf 9298023806540972556346) (lf 827427) (lf 827427)) (node (lf 3285391) (lf 8560090965708674318344) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 1135030264486920288) (lf 134153572876356) (lf 1318945)) (node (lf 127556839309448) (lf 864786790262095912) (lf 127556839309448) (lf 127556839309448)) (node (lf 7181262891) (lf 8265123241897275113548) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 97863783038988) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 990899676335603724) (lf 1204359)) (node (lf 417827) (lf 7084252365015470014480) (lf 13556711498) (lf 417827)) (node (lf 8634058124478159274122) (lf 864791188308672552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1004393985495842824) (lf 16175194347) (lf 16175194347))) (node (node (lf 111061010333835) (lf 3318163) (lf 120956211920916) (lf 111061010333835)) (node (lf 102816485367955) (lf 9298239956233342550032) (lf 102816485367955) (lf 102816485367955)) (node (lf 134154513055892) (lf 9297978763947629002798) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986798679) (lf 134155384815658) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944596496389) (lf 963877532305375248) (lf 8117396152626348228658) (lf 15944596496389)) (node (lf 12953526455) (lf 918839882200645656) (lf 12953526455) (lf 12953526455)) (node (lf 12839492374438441746460) (lf 8043699249423435006004) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1056879) (lf 884799) (lf 1056879) (lf 1056879))) (node (node (lf 33537051025421) (lf 900827140072210486) (lf 945863679390810172) (lf 33537051025421)) (node (lf 8412634141899923931268) (lf 8855247889082935050268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 7600977398250670227520) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 882780301003620360) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1220741) (lf 3195205) (lf 14764703756) (lf 1220741)) (node (lf 126455515504774) (lf 1134986279256391696) (lf 14764703832) (lf 126455515504774)) (node (lf 120960038027460) (lf 963875879145439272) (lf 120960038027460) (lf 120960038027460)) (node (lf 1657395039200706664) (lf 122607492284428) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154239499) (lf 3309929) (lf 91265371176998) (lf 3154239499)) (node (lf 64325524332597) (lf 98959536488472) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804116164807) (lf 7600977388355065577518) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443580601) (lf 1004418177973239864) (lf 16443580601) (lf 16443580601))) (node (node (lf 810733704834072708) (lf 113262784528408) (lf 111062620389426) (lf 810733704834072708)) (node (lf 35738222026805) (lf 981896874993221656) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832738461) (lf 9298167918430513791028) (lf 14832738461) (lf 14832738461)) (node (lf 2023647) (lf 74769609359368) (lf 2023647) (lf 2023647))) (node (node (lf 120957017759898) (lf 1008911876090232867) (lf 720956) (lf 120957017759898)) (node (lf 8486466157489772093634) (lf 8043645193033766928412) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 8855419045659984740416) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 74774039166984) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3293515) (lf 747678907909849108) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 7600869285471334072336) (lf 1099005860212736104) (lf 90068884532267569981440010)) (node (lf 1071978770998050958) (lf 1135019264605519912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 122605478952980) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 3195253) (lf 11945787434) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 900815587817930776) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357961290) (lf 9298239972726016966702) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599027) (lf 1004411581708681284) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945346069) (lf 1008913529384468508) (lf 891813885987225656) (lf 48929945346069)) (node (lf 1564859) (lf 810733698323644444) (lf 1564859) (lf 1564859)) (node (lf 12986944728738600517664) (lf 7600977392753112088630) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105585) (lf 747672308961034248) (lf 2105585) (lf 2105585))) (node (node (lf 1564833) (lf 1135017070347386952) (lf 891820484265033796) (lf 1564833)) (node (lf 12101460469257547055112) (lf 9298086840443081441308) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13282128667113555558440) (lf 8265123239698251857992) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375401) (lf 101158828195852) (lf 3375401) (lf 3375401)))) (node (node (node (lf 110510650499207) (lf 3359063) (lf 9932603412) (lf 110510650499207)) (node (lf 1974465) (lf 8043645186436697161744) (lf 1974465) (lf 1974465)) (node (lf 16309182611) (lf 6862999539014284247086) (lf 16309182611) (lf 16309182611)) (node (lf 16980549875) (lf 122606687060006) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 3506559) (lf 720938) (lf 5570256915)) (node (lf 9076653868811560468630) (lf 1135006070465789976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 7379562419573154644020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329235005) (lf 14966931530) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 123158389325864) (lf 12348751928) (lf 6107144219)) (node (lf 614467) (lf 7527055294175667142684) (lf 614467) (lf 614467)) (node (lf 942115) (lf 8855337977568157040698) (lf 942115) (lf 942115)) (node (lf 3350935) (lf 101164197019656) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 810727101253746704) (lf 107759388000324) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 981880382318559272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930667) (lf 9298167931624653324364) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195187) (lf 101160975794188) (lf 3195187) (lf 3195187)))))))
set_option maxRecDepth 524288 in
private def p37487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5496352f980620e4297bc38500b2035c1e352f5843a087c86f52f3a3de10cc81e52c986aa1d4496492d5105e4bc647e87f283e3077c0f880eca5df15242b181ad25db228c975c8f50f814ba63a885490c2e1154973c63d103a219a972c6e10dbe165a971c5f90c614b6697191f525b2478a971d2e3084e109482152e3a44a10cc81752e18bf6105c3738596a5bf0d741bb52dd839e038a96dc17f09c94b66216842520314b5e30c863ca5ab1864114826888bf155c06b845ea5a71b9c23d84fca5a33e647d884331e8d4b3e96791f50862410a967c42f086a40628f8d03f249210cc8f852cd8a92082c9638563259720dc454c8ab11514b261ac8309258f082c1b852c58dba061419852c38aa214dc2b552c18aa60d7c3778746a57f179436152bd8d161c4a0e1c66902260aa20e0c1c103b2070a955c5812556183295dc2bb01ea04b295cc315061a352295bc5bd009a0eb23c4c8ef0f111b3641e83928d931b3439686c8a56b21fc47e87b4a5671bec21a860ca5631dac41e438d86f60e32957c6fd0c194ab62c092ab918623b445752a78df619ea952c37b07294a4e2f98608a5171bf4305502d872218347fcc841118b23a44624fe18dfa19ea3f3cfe10fcd3fbe46186088eef1ddc471867a9fd71ad40ac82fa9fc323b441e4fdf8b4600dc1ca4fdd81ee04b27edc6b502b2131a43cc1ff03ae15843e488fd11411ebe46687ae8f97075c44688f50f95216642c88ed0f25023635b86bd0e8d022e0468015011521962a8856e8c1f016c120460b8c1e15cc305484b80da04fa1b7c6ed067104160038005109501b6082810303e90026035806d017600241b7484f8ffa23b446e436f909e4a2c016802f1fa2404c24b905b06de3fa2427c031005a408a22fc62f08bd1c662ab862f08c51c5e38b872b0e31212e32682948fbb155c22f477f8efe1f722bcc89f109d002605d80090af117d62fa87e690931ca431e88fb103b23f4467481991da21622bcc02d005e15e440c9045092e3f3a40cc031005a00bc0158fcb204a0b5c3c0c5ad044915e60358069005615e42d7878115421ffe09d82248f0300b40178fce8ed71dac42445798b3e00c40168fe3200615e437e87e70ed6237445d92ab25151dce003800505724a923b7c8d710c9178647687e68af3001c00185f304b50c663bf881c85231ddc43c4009805a00bc0048fce84af16d41d54009a54e02ec7f785af00d601a4016802b00123fa47f08599044a0abc16b82d3059e3fac7ef8fdd0dfa193440c8674801315e495380bb1fde16bc036806b017a00b40158009000e0014001800106320dbc2f08225055e0b5c1678ff9064e4a4c3ff82570ede1fac425877307562004816829100be173c16d82408bc3125c7ed436f8b5e00ac2cd8225055e0b3c1b792ad1fed0dbe2cd8007000617cc37e825b0fce1dac45d88dd25510c6695380bb1fde16bc036806b00d207540e781c9005a00bc0158007000606ac80987c10b3217cc3c0825b044a20c43f382af05a61dac7fd881711760c642f0875306dd2066003800510314ab619392930ffe4a8e2ef88bd8ede22f27f7c031005a00bc0158007000a000c7e58fe32006408c2f9825b0fce1fac3b587731176237440092ad044a0abc7f782d7064e4a8c81252ad8b3200b401885ad204a1bf4955c06d00d64aa62ef857b0ce5206646e88df0ed61dbc3fe8819052e0d0418c52a781764a2a952c3272547193414b528b805a3f94015802d00624a2c11282af005e001c00280031f9e410c80482d7059e17cc8228ff504b6193419387ed052e200e3bb88028faf00b401890188fab1dbc42545798af200b47f24579817601b40358007000600042bc85b704621f543eb876b0ede22ec3f4825b0ae6177a950c3ff2537217c3f7477b8c1a21642fac8ed118515e605e806b017617d40368031005a00bc0158009000e000c000928b2546096c2bc85f304621f6c3bd884f07564a8494d85c320554a8e0168031251600bc015800700021fa43b787d7046216c42de92a12537089494d8fef9f960b3c7f752a1805a410294fc74b0c794a7647787d68beb02ec036806b017a073c0e4802d005e0024003800300024a7411887d70fb61dbc3bd87e9109e096c12b83ab0be617d419381ab0f821e044688639064e00c405d806d00d600b4801901125322fe413b8c50a53b001c00185790af616c42de825b0fd61dcc4008031005a00ac0038005253a0c9c14b82af2516089294ed28b2022400c94dd2990bda09dc5fc529987ca40a242fc77b10bd4a5e3eb88ef0fd11ffe3ff87e9000e001400182970afa097a94ac7d511da205a949c57b0af2001c0028003052e097c948c801251f23a43f5528d8b6e177a945c5a90b5e4082944c2050a9201c42b1928781ce4a16453928391ae1e92940c15302ae00a293fc15502a200a293ec6e3031a13f293dc0bb01c949e602f8240a4ef207c47e88f08f0b0d541b747838c321d442a580bb0412158c45088a70f0a1e0c44587a511aa1394071842d0c7549d61659273820e0aa2938c65f055149be0ed81e3037d49b60c4818d083949ae219919aa4d306d40db81f4a4cf07740f281bea4cb4994809843123a54996219842f201d3e8e1e683db07ae3e8a931c7330e560cf21c7c37b071d412e825904f08624952825c433085e412a930c20b06d9) (ReplayFast.packedGroup 6 0x20e2413c83b104d205641d88148ff720ec3fd47a990761ea20ebc8ab03ad1f1645587c490df22ac437482d9156224a3d3c8ab0f4d1ef645587bc802720b4009479d905a1e723c8c82d0f21201e41688068ef3227c3bc489d913e2272444c89f11111e6e44f879a90f7227c43d48d591ae2352436c8d710d9215e46b88568fef235c3fb47e391ae1f8a404c8eb10112206475888090ab23ac42a48cd91ea23ca446c8f51119218e47a8862904323d441048b591fa22d23bec8fd0ef9222e47e888a90ff23f443f486791fa219a40fc8fd103d202e47e880a91732334471489b919a226a443c8cd110d20ae466882a913323a444c485b91d2216a3cbc8e90f2d22164778884915f23b4457476991da1da2439c8ed10e51ca64808728916f23fc39448b591f61ca22c0c8b50b0122ce4598580916322c42c048af915e16023e9c8b90b011f4645b858083af1f440eb47cf8f9e075a3e6c7d303ad1f263e681d68efb1f240eb40138efa004a3bcc77900251dd63ba80128ee31dc4009476d8eda004a3b4c76900251f060ff85490ac6228c47a87c102fa06bc47986d50e0e228447e881f05760cc29c8c44908390cc61ab833086670d5c19944e38a96138a25bc54d096d12ee2a684ba8973153425c44bd8a9a12f2228c54f08a1113e2a7844e88ab153c22a440186fe1002239c38108e515862a485608abb15242ae455f8a92157a9b2c20b26c915be2a8856e86ef0d741bb534786be4d1a9c7c209262d4b1e3aa92c6a64f17dc99352fd8cd24bf27efc37b1fbd4b0e10892c2a58b0d5c96252b786fa4ada969c55325a50dbe1af836ea4fb14c493e427186c609c2231c55708c50e7e1c1839e89f3154c27c441f870e107a20cc3870831105e1c3841688bb155c22e445b8aae116a230c55708c10be61b082f885fb0d8417e42ff86c20bfa19cc35f06710cde1af833689070e2424143c5870a0f12265c555099513262aa84c8898f155426342f786c20bda17dc36105f50f1e1c283c687870e141e143bf870a0efa1e0c3850781106e1c3841a883b0e1c20e44c38aaa130a262c555098914062a9850089fb154c27e44fb8aa613ea27fc55309fd49b61c3926c8ad315442b445678aa2159a2b6c5510ad94da61c29368a62b16b498a4fdb8aaa3f6a7f5c3611fd54e3601c934f027d4e2e0b99389914a1ee647587b8a70f04b49c2d32107254e0e07b935ca703237433c47e191d61f82407c8eb101d4dfe4278294a6fb062c0dc537b847608f400a858304494de633c937787264dd642288e4a6e703d49ae5371a5e21f7a9b7c7b111c94db62e685c50d894dae029805f07e54da602f85cf078d034e06980cf00510e4e1bd8392a6cf163c010823ea6cb15243aa85608ad714d42b552638326498a9b1cf570c894d0e9b19343158e0c2c6105343862a4d0a9b1cb1d1a8e0c3461c536183fa0d0482fc17d035d3f5e0ff88ad035e1f1e41d87c68acb15242b24f59a0be42fc0d18fd69eaf188430f85969e9b3e3c7a681a31eb13cf69b08f57034e06a479e4f579eae068c7a553619ea63d040d28f8ca6bf00e40415039884a10cc81c535d86f600dc095932107254d6e1c48383093d4d663ac8710a6af155435883b509914d562c7802104810cee1af833aa6a700ec02980828fe320b43f8535180360084041534f803e020a9a6c19306794d2e0298240a69317342e48746852b087c14a53478dca0cea9a2c5f3043a4aaa1bbc75d06ed4d0e582830916391e3e44f878ea4d31d0439f9268a6830bf40aa8088a67f171411e481d81760d6430c875125aa18f43f9c81d0fe516ee05d826885cb16ec32882e50b0208cc3bf88b8867b0d7c19e533d86be1b9419e533b831606fa90cd339203d477e2ce85de8f4b1e9456850558c5a18a42cb5035894e135a80fc21d012609722b7c7650add405e80b91fd07aa477a80bc3db079e4862211d0170846407c21290548847405c81a842320454a861ed859d072540de049842d254140d62149017a06e40d42179016a67317843c95337807e04fa99ac73526671cac36553319bf238042838dfca65f1d2c38352a186fe17dc9509326a65b10ac2139202a65700d41ca532986be196c32f8338a64f087404c825c872b16841ca4845913e2112992c5af2647010c11247b1913e1ec2990c8470f6720b43d9531f885e10c47a7531d8b16163437852798b9e49e23f5c35d0ece085c1bb47a584e62af413e89fb04fe2b4c1ae8927124a15243a882090296158c3d2818b032e2a842848ace8f4b152413e89fb041209fc5698751124a249c1ae8273157a052c2b187a506791f663ae87148f4b1b943778ad50a0e2b3a0a5c2090ea2152430c835b01760c9445088a711fa235c3e487f311f61e9446a931b04d2038c072863b0c7a16dc0248093005a17cc2cc825d0fde1fac44f88e90ef222cc3ec80130b0208cc0a5869d03ae1ca40bc86cf06794c6e30c835b0176099a98cc74f06d94c5e2a487510ac54c5616b930484b30874326832705264a4412c52af8b3e4aba989c7fd0f554c4697287570e8d4c3e1c285570aaa0f1a981c76726054c3635d86c10e8d4c2e0b4812aa613026412d47fd91da1ff2983c2d3260b00fc11253038aa2085c2b75301819a03b297fd2ff23ea168c92852ff8b3e16848fb52fd8226120a174c35905d14bee3c4883ea58f)) (q (ReplayFast.packedGroup 6 0x89c12755058d460ba2a81c47509f6131c2059280810b0214a80c01f027d5186a30886aa9ff1f3443854fd829e1a8c98554fb80c60392a7cd3bb01c91f0e07287c3035d50bea1781b0a9ef149c9fa54f58f8a2092a18c17d0daa50c40d852bd914e1c8c95e54f3809216dc98c47c18a2a1f02a78c357103e1df41988141050a0beaa77c8bd1161521e22a84530b6a521c20054ed8f621fbaa75c4751fb553a60c08330a9cf00d41c894e5815a538e3ce8846a9c30974024943f8ef21fba08ec11d287d537e1839458a9bb22f441f54db8382499c0df80ed007201fca56548f86be523aa6cc039265600a2a6bc03929ab4cac04154d3842a15baa68c7650acd533e20185690ace076439584fea99b20b40bf86d303ae12ac27153f7842e1d9c9fb54cb8a6e4cea9e3c75b278d532644088a4a98f14f43ec54c5911a228aa61d3e5258d52563a89494a9830804a5fc07101c952f63c294bb836252e63e28836a96f02f407154b58a7a1122a59c60528fd14ee3ad853aa9630fe422f4775828a050c14a88030ee951be0be946ea95f186496a87f30c7552b60c38189005151be1a4946ea95706340df54a9a5061f3aa53c88d10d15296467863aa9471d9c2b654a18bb201d49d8549f83164cf2a4ec187026606f20bbc565271205da3c1c1850dba1e0aa4dc72d0e6a1c52a4cc60d11971e74465549783824c5438b5495a8e24e3aa49c3fb29231874229548f8dd20cec331c6630e8d523630e8266a917083c99d5489906e22a42b2548790be1f42a42c0350161520e376833ca90311d427e8735098d15ae3ad856aa8ff02ec30c9308a8330d3ca0c547d83f651d4350c3490d4151ee05d80e2a8f30a1417454778e7a09c2a3ac51528e71d342b15471914e235494188a125e202ec30c92d70b76091c0725429869e50a2a37c6d5066551b63a79468a8d70e5c21f54698f0a519e3849465919a20c2a31c39707ed518644084bca8bf01cc07247958162177c45e8794a8bb082c9cd545ba78a18eaa2cc20900e6134ca2bc565271205d2a2ac1390375514e3a893a5271d51461fc8452a89f073ca1a544d80e6134c073944ba50a1592a24d2f10f3d511e36e83fb09c9511693f82fca887031c22a542983fa50a2a20c6ef0a0150fe0bd81aea87b1a8ca1dc14f09791a8636a817d06ae14543a681ff0a922284451881f25d623341998331035e06c438487072566024c2f9864d01ea02a430488c30bc21ff4457825b052a1a8430d88b4a8730fe49edc61727b550de05e845507aa18f2a1ac78527ca038aa19c61927e24f4431d54318e1250be3e388f8a85b061436e8332a85706c43e180e2a85314549cd5427872e1262a12c18509c9508e1cb8442a843014c11f541fa74a158a96ed2dd036150762e2823ea83705240ba54198e9e1e1229dc2110a7615b2a0bc7650e3d50560c684fea827185c229541180ea0392a07c5cf0789503629c940b842215a2a04c1e501d9501e2999405842a15a2a01c17f0a1e500636984e4a7ff140c2b453fd842214dc2b453fb880e027a9fcc40308bd4fde299856ca7eb100c9f9c1970dde13fa38fc5330acd18fe39e84c88c7318fc38f8638a7e307f49f7c7530f094fb638487230c754fae10a8864a7d30e5c22453e781ca4f963d38836a4fb155423a927ca7c71d543c253e1807608929efc3f90742113a9eec8a90ff14e6e3aa939aa7b702f422953d9a50603929ebc8d50c794f560d892ed0ac54f4e30b83a308a94f4641c88daa79f1da441e53cd8a06159a9e5c03b26814f2697587b6a78f08542b553c5a77a15923dec7bd106d4f0e1d183e0a783185c31e53bf8ac64ef645488d8a777219c3cf53b984fa022a9dbc5d925ad4ed630e8268a76717149a553b181ca4be431e53af8362039c3e1d2830f854eb61488842a7571b4c27153a9825a4e9e00780b0a74b1c249d1c8cd11454e869c7939fa50a03929ced39906d94e6e3c29399906e4e5e4548562a72b21143e853938fe21f4a9bcc03f268316a4112532d8efa2282995c04f00a207d298cc7790fa14a1e943938ea617075c45b530981c618ec97cc7a911b54bbe00e8082a5c3168c9bc52db91721602967c6230c894b361d784c8a57f02f407252bd91aa18ea413c82711594aee089866905554ace383859f0e11052e1af814a8d9b168c36648798a9221e2816c37b20594aa62cd92a88f0714143c152a786c24d02172c21b05c94a860ff92ee84b30ae412c527b805e4c2a930c59f254d47c62cf92b292030d5496648ffa59e47c22b5c5510ad523f6216932c91f710cc99548f580624a822ddc35b0b7523ce1aa9318872b0dec1ca48ef86f64be2476c5f7261123ae2a592da84af0df412b48e9870e4b82471c0372575235e35392be91571d5c95e437186aa0dc2133c35b04cd097610e825c84bf087412f425b843a096a44fc20724f5158e2a48562874f0df41d343ad86fa0eb2175c35905d508ce10d82328463086c118426986b609a2131c35b04c50ffe1bf83fe85cf0d64173432f86ae0cba132c35b04c90a5e10f82968527087c149489386aa49821b6c35506d90dae1aa836a86d30d541b4439186f60e4241dc037071d11c61c0847087530df41d443ab86fa0eaa236c38108d911be1c0846e89c3152c27044e58a961392229c54f08a5137e2a584de8f9b20ec3e648399076) (q (ReplayFast.packedGroup 6 0x52410284cf0e9a4e2c2b0567d80aa4c3ab3cc5550aae59e23bbc777108559ee6908b950a12347ab3cc05507ce0f02b3bc59109051e663cc87af024d5856b0a8846818b197c15540c1818203143b456758a0e2c92b39c5550aa65912b38c5ad260d59be21892a4acdb1a5c389566b825659a69b7867a956b2ad4b348b510a2a2d52b34c5090a1e2d62b33c13b03795236063948caccb15542a98def0a0e37d2b31c1ff2cc3594c2b1565fa642049ab2ec885107d596e07b864b263159663a98617040e595e9eb8370acab1d449c79653a77a18f2b28c7970ee1593e3a9836aa7af4f5c41a564d84161d543698507069a55dca32d4650e0d592e1f68088ac931cc439f86c2ac8f041c99b56098c9a03d41c9883d108e210c3fe87b32c1159161c492fcac870b6c14a4e3b9c924da471d54bd80aa0f02a27c517015207ec3a5834f289e52f2b20c6ef032e0cf2b1fc34f06922c3aaf8c5a311ba23943fe8845020a0e4aa34c74f0da651a2aa1c5a12be1503e02f940e956b2ad4aa18ab6ac7b1d7c365563b81ea193415d812b26274c4c14b45dda9ba1772b1cc3d70b3a09142ef540983b25022b1bc59b0cf158d62f68623261958ce2e2961cac63170c1e1562f825a1ebc3cc562d90f62012b15c75f0d8658a639e86449fbb0b0c0d18fdcac4f1b8c27c56258ce618142ed5623812a10b405640ff870203fc048876887ff02542f883feac4316d41ea804b0755587e1618fe1034623943d88fdcac3b0bb4120561b8b6e08cab0cd29d0ed90ffe21683feac2f0bb415456158f6604aab09c3cb2c2310cc1c846958d2a1c42b07c09d067958361df83c700aa0fda3bdc0950be210b43bd83feac17064c19b56099172581e14b88e3069219eab02c69319d9580ea0c877d105d58060fe94bcabff040432b8472abfb05a403e55fb801e0a5a6c5cd8b1b1a14245da55f99172231aafbc297100e1f4a414c7fd105135165d28d4906823512afac0f5006e04ac98982948eff1dfc42355f38ed21eaaaf8d2a51ff21822af7c5f30c1a0d249934fe18c963f82af6c4bd07421182af5c2810bd94c263029308abd3192c33c55e78be647c2af2c36306ba0a0aaf1c09507fd578619395a8ab9b5674abec7ef0f36567a742d5cd0e8a1ccc3228e852afa577e1b1835d03e20a0a964c0c72591577697d8392abb700c41c992fb00f515e62bc87d0abb319b416c53938bee4e4c99355d78492575641f88bd23bd56363f38390ab0b210c326958c980f561460355d3809601f2ae8c093015953bea7785deab9f17cc45755cdab7a3a12ae5c5f707fd57261578322ab8f570cae2d36f24f5570e2cd82bb2b0d5706148884cab7f153c06381d6ab7b0d841b1933eab7717ac36155b9a97206baadbc16d00f956d602a83c4ab6702642fb8400ab63025405855af822619a415655ad87d656ae01e839eab53000c002825d25220a5aad3c7fb0e515696095936f0cf1568e1938bb4ab43197c1534cfd868233f2acfc09301615676193959b8be6407aaccc3d907252e3e5c88b8f06862e82acbc3d50b6a012c1d655958e661d0436555938cae0404238559182d604aaac7cafb15f32be42838afeab1b22e433c558b86be0d8415382a50b0e562600c8224ab0f193433c5585ab0a0c241868aeeab0b2afc1858c0aab070d841ae8322ab031ccc3a086c2aaff00ec3c0557d86c20d8cabdc053047555e630c863aaaef0d34479557586ae1b5445a5573aae633fc1a18cf4aae70d1c1a68d6eaae3202c4175435840e50d2ab7cb931a320d2467a46638cce198aab6c6d50e1155ae05481fb036155a643281dd0fb9559e2e894fba9f60fcaab2d397116d524606394908b030a442c054758bd60fda9d1c5070da61d340ff947506a24e8aa8fc209017a547c2b25563874255862e883f0aabf065c37784fcaabb1d5c34586c6aa231d34a88555b8ec21b1a0bbc20500e605daaacc0c9019600a2aabd3e506e155560be95538daa0cc2a51c217294555463a685070ac50ee61dc85e507d9488628283fb2441553e3b08864aa9b1d54aa4554b841252daaa4c2090ac9551e351814f05d555164078822a863145c1a49430853749fc014829b05f5515e1029456aa87141c55d522f8da6507a8f3c20502e9044621188fd23ce10cc917410d822204340fa55418bb20f825f4c5110a2614145f4553f88ea130aa9ed53d0a221454557553d968a144c55d51fba71205ba825d04b23f554ee101834d0e9e0c441b6553986be062c0fa553783160cf2a9ac18d081213faa99c53f28aa527401455318c5e035c23053fb831203449fd5505829e5412a97c3331043208441853e384164f8aa12c6dd28494af628b86050e9607fca3a92bd283d52ce0fd874b015252caa52c8b529494b760fd87a70f8a4b72a96c0a903f651d4a95d28501c51dbe3b78890a95352a4071415f84121524072879f25061df4453815f0ac954a623a84c6a65b15242678149265a1592119c0490465549e0398174aa4b04840fc81aeaa4707fca3a55218da61c22a7ad4f5035d547e229951d90da229aa8dc227050a0bfaa8cc1cf0661545e14392c4aa1f053ca87551591b218eaa89c159099154462b093a3a7461c1aa87c54d06ae1a8c143881585d22054394541f8e9a507aa86c2a52a170a1c8975503aa0611d439a84fcaa130e241c384faaa0f) (ReplayFast.packedGroup 6 0x586e123961aaaab0d24aaa55358a5e54d2a0cc1fd283123ee1bd88fa91eb0dec47a48ed843a23b2449c75511255a562ce9694ad83024c2f9825aab33168cacc56bf89ce1072a6dc20d29b5544e35a9512ad7b16fc2e08746ab5b169cad656ab8a565aaab5dc5632a3a1152b55c4752d155a3e212838cad17063427e564b8e7a1cdc3358f56ac8701741e0559183c6076c0dd55658bf2107a228c0bd08a1533e10680cb03e93e567ca94cf2aca0f548f954cfa99e3e627cad591299e3e52ac8d1dd2acb0f6c1e79212a99f3ebc1e68fa0a86f4c5498385a92b014dfe33182aa928325042cb51b983fa081c10189f890ef226443b519ba33610bc21291b8a3374684214919aa697185c05e8837106a1e9c43788d5286e0392991c6270b2d4c3e29194cea60302eca95938e92031d5448052fd817a185c22a4f31813a13bc20e4f2d8e5e1cdc3874ef58eae1b0a756c505271d3a2610693009c6b083c96f4e198d261b2270bc6172ca938560ff81ae9bdf0824aa84be183fe06c249ac64d0529030678980c1126a2cbe2488f18926b39ec1e880c10aa215540f081e90aa6140c49a84a7165e125c0dd8be11bde37c42868e069bdf15542a985130a1237ba5f0c5510aaa154c5ea8be10a0a2f8a597c4a70a0615540f081e91c2a2cbc24b81ba9c2b129c2a885550aa60e5c6eb85091bb12cbe1cb8bc8926b03042458f0c8bb7141c5a240c18ba20304b5744af894e564a1d2c73f1de903067728e7b2d4a0e942ed84af01810b3616682a8895f59cc2ce80370726210c4438e7b206a3c32060ce7b074a030477296a50b3a24d407784af0965176e1d280c11dca167473d96a50bb63abc07a8935a6ba0abcabf45dbad6e0302259c0f701ea3ab2257c5550aa60ff632e8482874b3a1c0608e7b074215542a985d1074a1974241801900a6592a1d2cf131cf60e942538f0c874b39ec08b96a5093615542e88e890d260e94688853f02422f221d2c55103c207a42a9868b03721512060c11701820e94281849b0aaa154c32e848300320ff471981671d163b0a1fec5530cba1554241801902d605a47458e22874b03041d284871e6205a471a43a5818239ec1d085d107e63b94b52859d006e0e4c41f88bd107a21cc3b585510aaa3c4c0b48e31094e03dc6ec82050ae2151c0b484cf0bb638c470a83a708e2185c3a8864f0ca65592060ce7b074217441f98ee52d4a167401b8393108e1e443d9883d1d0e1cc42a885550e7e154c2ab8b3116662cbc59a893525fa4c3c06080ef01ee03d4756865f0d961a4cb0b40c1874a0df42a3812701821da40ff817f07fa12bc70c8e331e5a01e425980a1295112be2a384af094e385c3e584e0a61f154459a85531666155401b8393108e1ecc336865d090603bc9ae81270d164e8c59c52fd822e15542a985030a12126c093865d01de120a746c65f067a0aaa745c5ad05aa0892744c3a107d916062c084709d0703d4326937f2b853a062aa85571d0139ee73d8ef29cfb14fc0dd4e7b8aaa155c9b48e869c7703dcac84e1f85aa55fa2b8c5d10b6216dc2da8e3b1c3e59f4b5785b70b6a38ec70f8571055e16c49f0957f0b0e3a3416082bb1cfa4bf473d4e3b8ae20abc2da85b70b62174403196ab07ba38ec2e996af264a05a4744930f1d060fcc11f8277166d3a26b578117264a15542a98015003e08942c385ad1cff120c24f4e3b8ae216d42db8e3b1cf63a2c74482b71cfd3a2eb5583dd0ae20abc2e885570aaa4da403196af02d24c941f98ac69c771cc439f85d10d961cc439f85d10d865aac74485b70b6a05a432f8e8b022e07840f48e3b0372068c5504e8b8b6e16d42b882af0b6215542ab8e8b25fb3a0c753c2ed0552007cb0e4e8ba6d239fa744c5d12d5d39ee2aa85571cf515c62da85b70ae23a2a2d5c2d5264915c639f85d10e621b0c2da85b70ae215ec2d885550aa616ac744838925fa123c245865d2d1e5a2c241803707ae03bc00f839326ba4c3c41e81691d0638ac75387fd269516aeb2196bb0b564c8ab5cc7890f59590e16a96b8a697590c9a556bbad7215c42bd968b07ae5aec24a968f01ee00dc9ae8393107a21cc23884cf05aa1d0c39885510ba25af42e986451a795af62a88c16ad7711942e896a709355ae639f85d11deb1cc43654e7b9d4e4da473d4e898aaa155c74493691de95ade2d682d127c1387e2aa85571c564da470f4e7d8aaa155c75c93691cf938ee2aa85571c755a961e883cd1dd14a1e1049286ab9f08742cc95ce9e733cecb528f38ad6b041c16782ab0b0e0892b59c31102e61ef41b656b18202195cafb56afad4e39c2b56c5ff0bb55aae2db85b51d155aa637d8672ad4f1cc439f93150d855a963808edcad4716bc9834d8b864e362ab50c3270dfe362ab4fc2af04495a76011813ead37211c3ce95d0ad075a0c9525685ad0a20fa3e1c1fb0f855a6640c83fead2f1254738569587b623bab49c5b70092091c11855d787b6575ab48c20b0eaa0dc49659364a9c7538c1c8568f8aaa155c2db85b51cba4da473554ffa9fe114ab46c0bd0412512c072568b8aaa155c2db85b51d033a049b48ede9d1715542ab8e8b26d23bdab44c0392d0f014c0444e8d8aaa155c74693691df15a1645e85daad07211c3ce80b0ad03567ca71839490b71dac439847108de15ec1fd83a68ee31dc442d83feacff)))) (q (q (ReplayFast.packedGroup 6 0x5fae7c391c307b64672971c5990b4247f222bc45725c55fa601b92e0afa3192c33a54998be6024ca4c80acaed35f44bb457e78ea2594a9ebc75327ae4fc2bf2d51d29215de60be96009af705fc0be8d7aaed35de4bb44e1582fe142470a57e38ea60dc2bf0c7530c755bf6b7e93bda77a18e2a44d489258d516e3a8945aafbf082c3aa856525964f8abeec16920e55f6e34686c4afb31a3436357d7a7a24fbabeac1db03d603b2be9c38507060fbabe8d779040607f455b57cfaf9e0d0c1a78bb0af9f36341a08becaf9b044c24f57cb8da605fc28784e2af93161c15557c790c6228a413d523104e51babc0d5290a895b0e0c89780a7ab0cf4b618338a3d314442b148fdaf762a12387c5290e1d108e10493d48223108c08888fd086a10c48f457c5868e35c29eac0a90a264f52be1c3fb205d5f06542835114b15efe09d81c0af7b04ecb9b57bb943a287c1a48a6caf731484a5157b78a6a1c4abdac345068e2f12bd9d15d22da10948b048c18f662302bd8c3511b195d4eba98da8943b0d0c1a78a1caf5f080c0fc8a1ea9eb07e409094f4af5b141c5df57ab8416159234ac8cd0e05037e06f85628d0b1cdc34286951ead5d7e14c975f06755bc6b788864962b1b4c36a8b14af531d34b5d57a7af4e0d341a78a1aaf4f289c1a58a68af4b07642b657a38e6e1cbc38857a1a5763f6a73fc5271cfd5b3639e96cd264504260848498af3f0d1c5d657739f565dcc8bf579d853a19aabcdc48d0cd55e6609881b8af2f461c83a82c322c553d614394f4af2b0d146b757938532582abc8c75306d95e3e06292bb093d5e361438d60af172f046b983491b895e262848da29127224c5ee978786862eba449c8930682361a173c14705cd5e161a18bacaf07109c846578188fa1402bbfc605283d5df6066845caef711e42635779841607fc1028aaa9a27346468a85071a255ddeb22849ca41f3eac8f783cf241d5dd67d591ef07b64902bb9c16721395dc62e383bea2470adc891576f9b8e2f0c1a48d74aedb45bc83982bb222d5dae5e285091b81355e0a481471aad1a163429358ae475cbcb914bb5867e0d2c1a68bb4aed32c9c0fc8bc0aeb7197cbad57678a2e143c6fb576586960d345f757638bf2106abb0d3bd2df95d7e0f182faaebb0e241c18498aeb75cb424f57598a4e13e2baac1972ea95d5e28885071a3d21e6284817f10f15d5629392d2aea7143c6d156d185425b42b9ac52b2e695d4634b8710ac1b58341f655478452551aba7c72f0e7a56eaba6c86f106d5d2e2df85ecae9316342c88630ae8f076c263482990520d4aba2c2fb05f2055411f54dd8e9a048428a94dcae87100c971574188ee131ab9fc6932ab55ac610f96b0ae7b0e5c251573b875e130ab9cc18b05320ceab9bc53f038153760fc8561114a228c3dc92eb29ba05caa7ad555069205f4a7a56cd875e5c82991c62b26454e269c48170a37746ecb6691a4ae6b11ecb455733a31e45cc2198ffeae631cdc39e84770d0e19aa1e1c4c70986055c1e1572f87120e14261572d871219a42cb572b8716110ab94c29d05f55c9e36e818509c55c96334849eae474a04264572188ee130aabbc4771fb54e6610587550a224e641879576ae3f1d34288855ca03b10d480e43cda48247bc1e6920ea88f511ca539492a8c3031c0a79460ae3b0fe4a48432f8daa0cbab8dc53f089151861d186a328c15c663a69456ae2f1d541018511273254ea298c53128295946b2880b0a7934f240b741b3824206cab8ac2991fd55c4e88183db21dd5c460ac82fe83670d440d9570f8e5e1cf43614fd79fae158ab86c31f0d895c2e102820114755c267a3904107b64062b83c05508b95c160ec84fca8c3518422a52b5a56a05d2449c515069e224ab81c14728ad5c063c4876ca73b1d549ce56ff8ea21592b7ec7510ab95bee29284fea02f203c1754fa3a02e3e8ab7cc10f03e95b6e3a896daadef1bd445a56f582b20bf2b79c4d32a91037e94280deade3076c26456efa2e23dfc1e79174a46348c482b842724095bb60fe834f11e55bae4468830a85f05fca1795209f4b5bac7df8fa507963e7ab75d6eb23c20f4c8ff56eb879e0f6490d56e9824205ba34ac7370e5e1a52a6ec1cd035d06ce28a952325da06ca3e0c74d0f81477e8ef94dd071957d632695f4adcf2b4c622830b184d5b9695d82feadc7017c11f4fa39f7a3e8c7cd54df828e537ab70c52708ea1262b6fc017003a0222b6ec42511dd5b6e2699456adb3122426156d7885a114ab69c20b2da54e2e9c58564adab0e8c25e53658bc223b2449d3652596224ab69c7552912224a059c10d090502be0598003015d01ee018807aa5f70fa402a963080f701ec97d88eeada3062c19d56cf914e235431b5007a00e109480156cd884e404a919d5f30259481e9039233084e416ab65c20d03715b2601b96c78c9a4b82b62c64d01ea0a5ab61c10f055117762ee83908d9b0dec36656b187025ac29c9c37f27254cb6102932ca89b0804a26502d8b4240b2b54c59f2d51584e01a96129fc30b0c7f0561f8b3e587a917c507245d05de2698176a8671d4ca1947c1868e1f02b47c5a12d1d4c0610493009d070aec74156398b6e58e27eec0331fb959be01a966eab7f0d6cadf5493818e524aa23c185288d515629f9454a8f7081ca3d539b84124e6a96ac35b25a9) (q (ReplayFast.packedGroup 6 0x4ef69de938eb1a31d8cc685449845202ec30c85bb28920392149c64d064e0a4ac88c31f321f1aac365590d89a61592c85c6192ca71d44b299548b213162c2c882ab2e896416c829044b20f26cc014493d927a00a214ac101052964168fb843324a1640e8f98433249964062d0859d0b46497ac7fd243243e10b481e58fd9fb649e2c7dd5130b9e58d2b7cc36102a25be4c7cc6ab05f563dea5681b8ac33010c2d7839e8463586411858f58066068c05858f3869235c2c78c203040e2842a30c61d28c163be2f9860cb1db08740498768b1d704acb5cd6b900f963a609598e7855e4c92c72d4e511dd638e2539596b1c3192c23958df95a62dcc0908c18aa2314540ff9510b1bb552496597e2a95302eca5458db8d52130ac6cc68f0d02165ac6bc20d037d63562e183be832306540c858d391f21c1244cc8990a35634618f8e348ddf100c21f4197832e1bbc19d48f991f220e43c255b58b8656d2966c6a92599621e397872d310d633e29085668323064401458cd88ea5c84a9f84c50e6a1ac40f192810b2e1054280575988125d62ba3c6232e95519eaa786a92e8d0db6a33836cb11b1d6cc4658cb876218ac23057a583ca1402a20c19728815bee3ad85252f4a5bea373c6e70dd6165ac64c6230fb9631e2d1966eb18b033423058c380aa21dac60c5c10d5a165ac5fc29108d962f600780aab1771d7c32258b98ebe622ac5bc761311562d602a83e701114eb61c9965d09a93fbe02a83ec90ef00ec04445198be23fba236c64b0a961534236446f8a961534325846f10ee11b2237c54b0a9214621cac54b0a9a192c23783948a331bec28c446fa75a11b20c0c54b0a9a03dc23740978bc2025c12e81810ed10a5632b8294880317c420055d78b6e575aa64d6ff299212f2303c6fd0b3e181ac24c0c7309162ce9f0858328414e76105939cb1630d843558746b15f1d4cc3858ad8bce178c2cb58ab945601cc55f4a5b95e201c452d58a980ee01d44ff58a78d621322c52c663054d628e5b380711559198633286610e8d628635687470cca132ac4fc5c5048162760fc81fb1411196e5968a8700e2312232cc65b0cb21d1ac4dc5eb0c8950461039410b13304cc09c80d2a76b04c409b80d29d87031c9da4ec19d863b040fa58978c3a08a42dd58958eaa082ca4446a78d4e1a942cb5893874254c2c48c763064238d2c47c6170c75555e1039556a763081c05e87530c2e4ec2c46c5350acd622e35486c2b1131aa4c43c3af259a07ac23058858bd658f2c41c20700e2555eaab80e4a78b4f1496b55278402549a38ec71d06e162062f29880adb701dcb6d55498ea25522c40c5e925c961fe1d79530b0fb185c05e93b0b0f719fc77a5879898201741e258778d521322c3ac3032a1d5a062199680b0e71d842b358718c3202eca50586f877e5dc4c36c5cb0e8d618eab99862b0d7081cbfe5869a8ee0bfa1fec4a307fa126ac33c059078161961038784b0c7367419f8d80b0c3081c3a9934b0f09612630e9491309209a2ad3c54f06b61874ad38268b0bf185cbfe4087810e013c02a8460b0bb0f1402c87dcb0b70154043585983ba0794b659799026e5562c2bc34d0e9e5194a9d58558bf6105ac29c72b0e6a1b1ac28c68b0a821c5abd0d7a11fd55b960ac95131fb6173cb72584f8d1a1c5ac26c68b1de9612e2f385e325c9612643787f8825f030478e4129825e001409458478b860fa42f656638ea2598a31bc3fb0c2e1d2c302850b0da618dc46c882d10de1394229c1cf08a561161a18b62b08730b45b383411871610618a830916115f3e5b28c47069230aa5f7c34317dd5e2ebe7978ab07f1d443a68dc6b07b2f04c1dcdc50a1e36f2c1ccc790a1e2dc2c1bcde71b320d3c5e657af8bb218e2b09c5a12c253f862cf8fe0ac3f00ccb0f574184025ebab9ac6ad2e81591e1679646adf71b8cb7d57298d5e5ca2b90c6ad2e41510e30e9442ab3300c4acc56f58ec24faab71c6e72e695b4637496d08a631b8c29856358d6a5bd22e7c5cf2dc554d63759534a99b152ca6654ff8a9e53faafbc21f2bed540e2ab9634a95f5424a81549786b652ba3bac1470ee9150e2a19496afcf5f9cb7f58359bca37842848bceb06746147fe843322e160c67fc838cad375a6c1c85389840a4e22c17c4311ff960b600c801f011160ae12887e1106560a6c148b689b0b369c6c2834117b560a6617834118756096c1291dd07a247cac13c3272c7560961e583d72425608e81e921f084e47bac10c5bf0c611eee3f187bab03f0ebca8947bd8f7a0da2c0ec1e309f9606e28c889991322102c0cc09d09e606629bbc5a3006e4ddc33e58178682360aba8c7370e5e5d422e4c5c9047960560a48d4ab027133c6dc5811963e133c6d04d4f9a9e0c34593580f9aa20c3459453bf8ea24efc31d580d834657329e8d3d12fc5602e611830b15915b3e3a896cf0ac5602601a92e0b00f16fcc02c5a90bd9600e61c8901189d60065648c3b0616308abffcc3b1202316a8b5d0b5048e45aabfed3d127dd5fee03b8174a7a34f44bf055cb8132572abfcc21306ed315e62b84cf15915fde2e4823eafeb1724136823e9eeb192c3268f74afe700349ae57f191725f42bbcc3412ef159863a89660a1a75fc4124824321a55fc68c18247216d5fbe6c8831516595fb68c190b7048e3dfab89d7131ed1) (ReplayFast.packedGroup 6 0x14941418111139a008400d8027004a116cc838383070e245e29e843e88b7116c48b8503022227343ac8525131225b44de9447134a1b94345871092db0444ab04917884204444e69627137a658448b89b712da270a4cac0bb12670824071445bb2c226da088c45b12aa0e0c1c381110a7e4b644d94917870e658491089b68f970824258d52b0ac5116e48b852513120d6ccb289c30a921d340ff85150a6226ec4ca89bd02fe1b4c4998def299a26b446c845b136e187445b84a909621f2c271445b87060e141c383ed08b617442f586110c7a271a499c531137614944c4835b10f2052449949178a4a26241c283870176031ccaf8916932b65944e1996307060e1c1c494410a4e26543498498932b26943e08994b2cb658c0cd85332f85658e4d98383070e4b62cb0c385070e653acafd77d136d149613a852482230e0c1c38447022226cacaed283114e158acadc209277d65660a49957899e515aca8c1d925bd0dde10783768a4b09cc29257c3804e0e0c00d838909361264349813eaebb0c843f5572f899e248ab13c3870712589ab7dc61728b555b6a9187c10d41529ea0994a711d5558629489cc8a4b09dc2924def89a624ca4b6c9b3122e0e1c29d96fb12aa26f405497c28a4b14944b645318d525cba292d953136e271c30b8917017a0e0c1c293510a4a27343a585311bde270cab6975d01ca52843d389ad11b2558431e575d83f650344aa556d938e27343a58383070e26cc3028f9f1f4e623c21388d90f4e0382298d3510a62245a296c3492ad914969a889c7122e14b44de85250a6301d4be989ac8a5b245cca889c732a626dc05e852d13861d6c298941310e21ea407281fb25862552298c75b004e0084012801b07f61c7cc83452d8412039494188a7271e140c345975c8a4b0e1c1c485310dc6255427c85030a5a14944d989c332ab02a494359538c5e654a6f7c0bd0412039494188a7271e37bca918503137a54244aa5953870a0e1c06b8462b2a3245c499807112d9653e311845aaa130634a8458b98686517238cc0d70e315fd614c98f882ab0c7c355836105f60be40f781552fea1d1a9b6c6ab05f24db4ba2525d8bd662e2855d0ab22b20aec92e594d8c0a4efa67ec34f12692ed649a8bb519f95c5618e9714b297064c04f594983fe14247eb5947868655b2bb7c09d083d128627884a0a95f0c441838c1e9b1f149ca574bef8d5655725d9d76f17de2ecc1a78d8e97df0d045f758139652604c6e1543b88324b6295ac6a302924ad4a1d5945aba6044c7ed593b884a45e2c9ad93532760c2c1838d0ab287054cc74577b8d525deaca0c73d0e5e1b2a209c0d1082564fe33f86890b2d64463b19910b27b2cac1a38b0eb2772bf41818b28b2730d446bb593782a6131ac9accef16160c446a85903b2064102a72c8fb006a5392c99c3c70b16107ac98c1a3015d64be2a284e7093d5b0eb618544b25b00dc1c8592b8076020ac94c0cd0192106a2eec59d0b6e1772c93c5a10719487e90f8427207957ee19395fb04b9104e20987dcb24b572c94d88ecb1fb5bd404158e98d52131a5c7c17f171d5c4605e84cd27a65474aa456ad83fe14242b156259116073c2715541adfe229442a9540abab6364c4553c58bb21d4426993c4a70b4e1409455d38d6a5c42adbc3db2baa5a52abed57d2b3556ae1d798c4aa8b0d1c14395172a8a5412a62c16d2ba521460248850a8ff012c1c0876b0ed211a4acb513fb1fa4da2458c5a9260d214612195b6874f10cc1d39134909b17ec276841c8b0313b4c2a4011894e16d41be864b2b56004400683ad109a1dac3ea88b9117622c4b568672874f10d41d3914b092641ba1d3c421074e005c89f858110a20e7c2d3914c90a345341f291388b03648c2cc8435227e2144019914b227212441f39151229216047b9485190a2451a89fc421227e1214a3f9619298a451c1e480f7229256ae32585b50b3e129c238887510e622f446e9624a98b10848a391490afe4534ad68f72a8ff44fc2489150a27f10d48a543a7886a0e9c428c485229515fe0b480f7070200cc02583d3094e44fc2bf857b075a21443d987910026049c0508078a27f05a407b80330096129c23894c510f90e9e1d38033086a452c8a3849122a245242cf858182d264921d3c3a70b0a17bc21a8421229612442428f732292451c8a895ad2b560f9c1c080f70b3e192c8a6913925ea129c2da8580874f10b421a842128fe10d48a580f7085a1084248992331d20f247b9913f22924544ad683e7083a106c8a6913909b6112c2da84a7074e6382c74c49101ee00cc2168421227e45248a8841d02d2136cc70887d0f6663a2c92d8e72b49648e2109618874f0e9c43a54c58f661e4409380a900f151fe8a5913f2d7e451a1d3c7d5074d4f969f280e0a85f07ec054947e8beb18342fa9326836305f41a481b09757143ca174b8f83fe142498b94c509c524d65c78bb52f6a2eaa117c7fd0436193407a88af0ed208bc49a569f8b525a7aa28c83710de185c05e9451088964861439116b23f198c15653098e964c22c8ec4ad089d569632580f72b49039e135823e81c303840e480e6b2370d640a387ccb233078c19d59178e9e05fc2879600b22b14141fd952ea9f302f4a7c92fcaa5f158ca6284e4a7e30d049f8817d2a5d644e37287d8abb701242ce83db2bb5))) (q (ReplayFast.packedGroup 6 0x8249cf438790de20b41fd845328010e161a4905e87070cdc19c81d90e564b7a1bcc1792a5d044634a88a280370de4298801a804f0c14aa3401b8036009c08889ed2816006cbe1411180365f0c00d83830712502c4a28499070e1344088838513ad0e1e00d950907060e1c1c4849927fa476c336868b128a27cc4ce89f70da6615c4db843f13c5009e00d83830712156424c866d0a4a009c2c484cf2f861a2c3499509129a24b467e83850222593418789288b131494013801b07120e0c24c866d2f861a2c349950913e2266c4f58507176a04441c2c20f0ec60e0c1c2897e8a4b16542c485930b1e13342698940804f274c2678936804b0d3cc8b401b935a14c400d85590a060e0c1c491db0d26127c16986c90ba2009401384cf099a24dc2f5894b10d22534292891d869e5172292c525125625b430e966290d3614c255c7570e21009e00d85590a6226b48ed80250d260e241c1849f05a61b2408b85030b2a16242c9858f1282134c4e985eb12f227bc01384ab13e1009e0ff8027062a0d3c4c79790804f1d440ff85250222263413e891f28e2548a012d10b12b9008626c965d071d006e00d802113c60e0c1c384428043008400d853113da21a4012892112bd009600d853113da1084010819b1352136c2a24021803614c44f6853d004a278a00dc0210a4214cc29a85370b2a009c2c485930b1e006c1c3891d027e14c43b0894112ba27c44f089eb133646d48cf812113ca0fec83e491d8042148429985350a6e16542c485930706163c1c383890d26127c16987eb0222247429887610d8e25044ae89e113d646d4355834f13ca26841fd830b22c1247629889f092131d4c31e402587060e141c48025121224742168923203500961c28389004a40142139049094e40aa491c4a7202924761c18385070e0e248c44909886610944fa402587060e141c491f9094e4782010c385070e0094cb094d3134e14dc2998521004224742688923128624fc48483a307f602a4813491d804a269c29980210a42534ccb089d512b6274448e83fb015227d2012c761201614dc29a85330a42008401284d113aa277c4ee895b0c0a40141fd89d132a64fac4c594b3123900964a58923129a250c302900507f624fcca993eb125652cc4844021804e0084012801b139e134449e49f5870a0e1c1c49027094e40c24d3c383070a534c86c49a38c2e5b3a4adc53712b5263ea5c89a68957140c29a85290a7a27b44f584ab22ed25fe96f86bf07d924864fb91db133a0d342928111131e634413e827f13462514490897f13ea479610080712891476e09d869326b5442eb97895ea00b0e141c383892009402eb7a910aa00b48a4253920a90d321a48028427201546d6ca993eb32c2263448f94b313dd467e1a8834f13365d74088518daae20ba28c4d1e5094e476a805c383070a0e2480549a987060e141c3838913e6510429385291352278c4fb834910d24014213900ba33e129c8cc5005870a0e2480284a7201545eeadc986492db24fc4b68936a2ef16542c485930b1e27944a084d313a625b64b6910aa28302a4980510b87060e1486cd35107dd21a61c28387071246a425391b4895705fc0ff90d90b2a009c0108589004a164c2c7801b128224f41fd84ab125614943aa85632a5e228439188671116113c25384e089570fec1ad94930c3a031c43494ff111a12ac27050d983fe05fc2a5819b004e0e0c00d8389099e2784345849f022e04fc86c8525022226341909493018e2fbc438991b134143661fd81ff02fe1d542b192a1114202a4433891f292209d44c650cb8d561b1a4d3c38707124d8486389a7288227aa863c1fd02fe06ba6f7c6d30e9e1c1a67ec943099e27ca5dac5950b12164c2c7894113d627c43699856939b1aacaad4821904255524e1c1e90e8d25ce35582f886f325cc1c389c3236e0e1c4e18379139a48b470f917b0712489c81e8035004216242c7801b044a4c5415782d1212e450407b81a3025a1eac3fe829505b60b7412090ca939b0e1c81e80350b46273490f92a4939b168c4e18389070e489c325903d0b12211c42187b311723f7484b930722f60afc33c49c782020c9c14b9291264d270e4e185a12485270e81e83790042270c1e488769387109c04a80350722211c3ce80ad01b24d424ded7f1118d26ee0c58336936f27dc28589f2936733f45da48798e9a21e24cfd471029525ce1c191ee86f30e0c1c2920f06f1240e14c82f905ee1cd4c8c43799f565f4c4cf89ad006225cc481837907060e141c489b3136e26ec4de918922ee3ffcb99918f21ca16d40499695107a51fcae749bd8b124c1c16a935a937716241c18389231a4c1c16a849e936f0e0c1c382490486442c915925721b24b8cb6e9367107a09849b2499f935a5f4c1c18f9b12e6267c8b98249136d267e4b9893700e2247418e89730706267c9aa90c7045209d44c549b7a3fa26ce2c4858f2bd624740388936935b162400d8224934b16843048ff911dd25563ab97d8922f080c18a97e288b71cd4388411188b604444e68027004200941c1801b070e25b44aa8917320d2626281844892db0e141c3977c92ab04444e68955137a14a4b13495592da26dc4e18111139a14944c4850507f6524ca23886910ce269444688a1135a527c4aa49ad91d61c6cb56496d88b604449e389cc88b7) (q (ReplayFast.packedGroup 6 0x13740aa8a9689bb15442a98df70dba155c6f585551be207bc39f828104ea09f46fe8cc51b4a316c30b80c7067e1d4c18798752c9e358441792f1103e09a4a8d92c482ab1544bda85571bd602f40aa8cc504e609dc62d8da51bfa1d4c4fa8b4082ab0c940aa85512f6a599c69085531bee155c6f581ef0e7e3c3426e8eff3092105c20c82270b22008c155978d1d5505562a897b52cce348439c967330b2360cadf8da51d560a1c0aa8d60ab7f59ccbda855130b2360cb338d210a061ce4adf88ab1bfd56fe1aa85510aa637dc0c285571bd615546f8854716820524101953b106e075cadf80bd198a09d454b58598e7207a419d56678a0607840f4966d2cce5fd2b36c7390e6259b2bc6c2ff2f195e26bc48bb8b0af368c2838da8b097317c2838c58b07f052422945db8bb62cfabfad7b50aa2154cbf097f19bfe37dc2878bd8afc337ec5ee850717ad37ee28485151bf55f6ebda85510aa65f66bab8d24afa701240258e7aaf875d6c69f57b59e4a10d472957ab8a222402250c4ed09415e6639e872f0c56189c34886c6af0b1d34a2c563faf0a2eda554d63f15520d0c55549d78636275cbaf82fb0e5627aabc8c76313d663e2977c01725dd1a4634886830b2d5cd61f297352ee15df6326859f0dfa17ccbbcc67b11ba17843fe95faaebb0b040b395a48d5b1ab40a984c4aeaf5d5c690850b1a6d5d6e5ce850f1a6d1e5641a88d50e961864a1495790f2a18f2b99c74f2ef15cbe30c9546ae031444a2e56dd8f26567ab6ac6a90d8d5ace0a496b2ad9f1b4c287895ea1b305fc86c56cdb1161cacb55565f8ea218f2b2bc0bb2741593630293d0ab77143cadd55698ec255a2b25c1dd10c9450628991408f2b180c30c82092a8e02ec41b882f11521e9c978954901ca038c98d8269005a0f7412380930b6e1e52b1ec5e90bca165ab13c0a925b9580e2889316a95b52b40dd55fd8e561cdc4c58644abf308340dd48239046203c17340d581aa00a2af8c9cf1155579e0e88174abab141c6264f2d9e5a5572addc17f27565bacb764f2db09a1a2c796930cab7305fc0ff952ea74308249d046ad8986544c35682a88af315e41d5447381ee11caacbc5c50b86018401455718bce262c3738198870f142c30b8386aac31d2c3029520aab31cf439786c4aa9b14842b681db2a51551e288994caa6700bcafe552b8b8e61b223fc47f0cbe045200dc01b327d542600d95d4a9bb006cc6c46e780361b9aa6dc01b3199536600d98c08323006c0c854d3803663daa66c01b313152b600d94aca973006cc2c54a780366202a3fc01b30951a9e00d86a6a76b006c9da544580365112a33c01b31591a1600d8684a8cb006cb66532380364c8aa24c01b2c95511e00d94daa887006caac429b80360a6aa20c01b2a65415600d9054a823006ca6c4f5780363d5a988c01b26214b9600d92e4a4ff006c93f528180364a02014c01b0051165e00d8596a817142c30b86050e961b4c1c388f70e054ffe29f933aa7d70d1ca8b53c982921d54cab53c58cca13a4241460b8df6182a9c9c57d23e14e2e3259371abce57e4b5453678e9e0c54aab53658c463ee29b1c5152ca94d8607a864d2bed4d6e29f93e8a33f467c2215355806a0e3a9a8c5eb0d5258f24e1c1e7138547862c391e0a6971d3cca349098c3224224d9c365136505563b18154a5c70814c86429385720a4a948c20527891c3e371870ea457082cc6e5229840e62ba913c0bd282148862669460a43f1d8438f520f863a5fd2903c7552f5547f610598f0a3f31a94c3d51eb8eaa60fa209c6270825034e00d80d29cff39fc2514fd783fe3f5a06fc20901bd47862c6975a8eeb087c3ba51dd86a253720d9c1f90365476e10e9392a36b0cfcbda4187830e5e628cfc4490a5e107a8c4c0cd0fb945de29e949aa21702ec99650d98a1e549212ac33104aa0cca83ec18d0a5e635a82fc46528cd412623a98e8a073109c01a959ea0630fe43ee5027841e52aa172c86f2885095612a82e4a03708a496a937104a1405629e984ea0171a2c364500580c60e842e8839707e53ee63af989a9f4302f4aab4f75872e0fb270ac203062a24fa49ec2070ea624f267ec2072fc52ed60f5827093ef081cc2f49f5862a620a4f9c3fb294d27c630b97e093df14fc09d973c93db1b8c45549eb83b64b7a4f2c20100e205ba4f1c1f927920e124f0c5330939277e10a93fe93bb18a413849d78e6a1cb4ca8833a93ab0e8c433887f08aa1c94b6a4921924255324e9c62f2ec5274632695f10cf1273e00d868b0e6a620477a49b7841626b630b893e9353006c3af85eb26c5269e6f38bcd0a1e377a4cec0371339268601b80f7133b597c1c9495f8e9e51941b5495da41e257c4ae83cb1f41266e1a68bdc931f15141fe498d8a2a24024c5c01b0dd21bb4c56497f8a7a1c5a4bccf751ef6195c7dc496da47a195c8a8495f9f3225761e983d923b9256e37e85f3129b00c4816494b869234324a2d0092382069483f494383fe07f40fd8a808e1314543844941a3720da249fc7532cad24f69a597e2926f168c1c9492d8ea2114a495c75f2b7524a63ab97da92471d8c71a4921a50a227a48fc35502fe580a34ac6ab05f916563a685608b27481c81c91eb085a40922c7d70100f9162610197e289971cf426545318d36565a292c1211c29114e102938a8713) (ReplayFast.packedGroup 6 0x4540de85d101825abcb5383c109220ac475b985f1c523b9c0b58e391c760914be996b8878303040aa8f19090e07cc0f781e103d20f04be983db11ea091c42395d70f2254cc76043c1806e06f47118e311c6658e44608e3a825f192cae74115acda16acc2f81152d5e3c740aa8f190e621cfc36182d5090e04bc7458015002e00641e08739096638fc2b88ab1037a15542a98557071e56dc6fb883d034664cc3b58e1b1c92395cc718e549bef06f42ce838f2b6e20f442081a30bc2231472c8e3d2bde39322b8c5711c4e37dc76447398e7207a474643c19e3a15542ab83c91c720f047d145ab822a1cc439f85ab0d852ac67528e471dd6603474b4a1d94ee287454841159cce0b2416a85a92cda055478c87430e7207cc0f787310aa207840f4873f0aa606e455880430e221514242843d0cd6045404f85fd2b2e165a558ce6703c259b40f481b906421ce4164833b05aa1744180985f1c562ac47518edd0c9a397a558d85f037a2ac42ba8e450726210c45c8e211d663ad471b8f3501ea05a49ae4e218aea06f4326867d1cc23884757816915513916776864d1d492ac6c2f85510e7e155c7228e5b1dd239a4723816903462ab45558ab7156224ac4db8ab89cb706f40aa855125c23ad472d8f35034605a45558901156d38ae1e496491c55399e2d4966d037a055478c87390e6215442aa81e103d2154c992822530be005400c97b503721afc3888e2b0a8a127c2108e7f2ce6191c72f8e671cf24b847344e67837a399cbf4951a9ccf3acc79d8e5b301a3a7a72fc1bd1d924b8476e4e2fac8a127a715ce2f1c563bda722c1bd1c524b8471b4e3f8aa6155c210943a9c570f2471c8f1d2c9238ac1ec8ede9c730f241eb94bc965f055459742b182aa3c642488ee8837b06f40aa8f191c720ac424396731d650ac671c82b1037a39147598ea31c3e3884158966d037a398401782af264a3a9471f81a31d1e5a047584e459c720ac4b3682af0e7207a42a985571c8a0cf472f93cb0b524c94112985f002a005c00c97b50556031477c85911cf23cbc72d8e9f1c6e3bb41be804b083e03dc0d198ed1e0e1e4c81c4e5f8e7207a419e8e451c720abc73393252d5e00cc0d18e771e3a397c7978e9f1c6e3bb41c080f7043a024cbe993cf11e939de15882af1c3e4c9474f8eed2d023cea733c73903d20cf471c8e5b1cbf0abc2d683a49c8b38e476e85ad055e1ce40f4833d074938e6158966d0aaa154c72f96451c725abc1618e450aa61554158966d1cbe591471c96af05863b4432583811e3a166c2b882af1d2a087473388af107a4c9476488fb1db1399e2f98ed89cbf06f475182c31cc138e615785a90562089400a97b5279659b4992985f1c720b0c7688e271d923914765963f070203dc2d1804b072620f4c768e949c730abc2d482b1044a0054bda93cb2cda4c94c2f8e671c3a39a471c8e6b0b460f3c1c98841118a39dc2d186fd086663bc72f4ec78fce0e4a158c2b11d790e96ac480c4837b0ac40de82b9056e0e9475ace791d8e5a9a1d2c1552d2e3c620dec2b102aa3c641d282bb1d6a3b7470f8e27005e1afc78e812f048e012476981bd07ba01f43c8884711ea1244764587b87a64cc2c3ac3d12661540600a95009d8f22c476343a585623ad473388b12d5d0ac6c3a9315074a0acc1588e66874b0abc1d285a9044a0064c3a873903d20cf406293151d460af47305875855e0e94c3a82c1057e4de47335875874a0abc9bc8e79057a3b721d2c301074961b66838d090a0e3432bc6c69304494dce15d937282ab5e340aa83a4aeb75d6c28a85071735617ec2f803700623872c2fce69005e38a2c2cc2dd05295fd62d182dd13a15ed62aa85572b2558560b595c1806e585441d55938b860f1a998c4a726625704ac9578d82aa3af4bda978cafb72ccc59a850716715e36bc697db02d639c2bedc73f02aa15440f0955d0a0607a42a981bb15695e36bda97db02aa0784281855103d2154c0dd8ab52f1a22aabedc1550e7e5572bdac1550e7e1cc498a86c6af1b0554398873f27965ace34986c6ad4b5a94189830f16395a965638311187122ae0f981ef03c207a4455413f807204fab50c5c50bd959de6f38d8b167159b645896a6accf15f48165665acee107ab24c5550aae6352b1fce27079e3b2a717cee5079e38baa5ed6a50aaa155c7748edf07ba52f471455bf8a0e2dba9c2c037270956de01b812d26420e3a998c4a7256d3ce67058d8b169d3bfe33d857d255d06f671381691da5055628185550aa60554b5381bd0b5a0b542d58efe9d3b58fc5e841bdac92055628188b126620abc16a82c92cda140c0f481e1037a05526c5c4cf09a637720aac1550842362c74e859f0df619f447088c531de3a6a74ec73903d20cec2a885531db23ac4b508e9c9b171ce40f4833b0a0615442a98eb31dba3ce46c58e9eaa373a94775977d1d2d4cc645885a90a0615542a993251dff089400c83fc9bef091cadb48ab9d8238cc0b38e7489bb05a40b58e2282e7080cb5941558a06055439c88aa82ab0554bda85030aa207840f485532fc259940de81170bb6133c102814909ba05cc3dc88a52dfe4cc413f920730ad13762a997b502aa5f842ed96672fb61cc418083111c6a615a0aad7b50a0615440f081e902aa360c26e81bf2fe913760f4933c82ab1544bda96671a42))))) (q (q (q (ReplayFast.packedGroup 6 0xd7427b87330e820c8c36340b3816613de34993ca82ab007c00e85e32ae102ce2d383eb1cb617b42e085b10b1a162c27a80b325f6391c24681e71cb2014c00f801d2b5a108401e8445083e136caaf818d09ee540439884dd11820abc3b192a7055a05548d59217242a43ccbbe913882ab50141be8e5f2f164bd44b68e4502aa438c87f9101268606a43808e6189a62aea4b6d23b24a2461486a914f1c060404b1698e082ab17cc0aa924b22a225b40d495e12b990556bbe859f0dfa05548a34e5fa38a46f480491c723824e2c8754e45a07e40ec8228fe50be6391272ec64d26e1396e14084f49c17134470540b38b4e0fac72c8e4700a2007c97d95ad016661dc35286a7088a127420484829cb31904ba540b39c8e014400f92fb07d656b42d380b30c8617b4c3b858d093a120c2798444816713d407580b29caf17ec20f40b383ce391c028804f25f661dc059849c89eb0fac04540b3816613d44e145f58be617d272ad0d5217a1c048684e53a302458c38091849c9b45dc2594e4984521d3c184982b06e126f637384fe8c17167c37d89bd0c1514662f8837f0b3e192c28c467986be262c15840078be20dfc2cf867911ba239447088af0f362314003821b255e588c7e94e47807a0fac0444e458c96167c45788dd2d5138fea218029090638f60c8840b013d38ee20584fa979714542838bca9c73064c71bc18f005138ce2d383eb2e8e00f40434e31a2e205ac84543cdb04a0f32715d7e52a4538a626998949c4f081403b95409c470c1cc904087b18a021a710d4d92e45387620786eb2f4a118a4ebc29913ad386e23a97589c1311d4293955e9c0f034c1384e03856a616202dc05b00ae07d26fbc59b2519375e4719321126d365601c844c9a631b943894d278d565c32674c6d506925442631c1fd06225ba25f4c0bd0c2e52825ccc20f26f92d2e35486ca965f1ad40ac96e5328a00a4a21819303e92bd605e820925062354ab3965e9563318c2838c6881830304a6a49a3818254aa460c0c11e5922ae06098a490970304c8f47e781825be23d6c0c131411e26060937e8cc303043304659818219623a3c0c130dd1d0e06098b08e7f0304a67473181825af2331c0c10cc515c60609538821b03040864557818250422aac0c129ad154e060948e8aa30304995454781824d2226ec0c1261912ce0609310811b0304046444d8182212a036c0c100d90ac6060874683eb03040fa40b38182198405941ef8d4e1b1a0f0cbe92fc106f6079819d02590556325934481833c4c06081ef094e3c3406081e1079606f40aa8f19090e1224b398f2b1d565b2473840c19ca60ac478e8e7b03c216741eb80c1006a5abc1c98843107e22e445e9639089a59f42c18ebd27c2387c1648f2b2b863aaa226cf1d1cf607841eb859d006a0e4c41f88bd2c723ae406087310e7e387c36142b18182155c97d8ef283df078406081ef089a0ac40f98e9b1e4a394c13096c10fce584a226c55103c20f2c2aa8dd9074209e61c583ec83df0304398873f04f21b1c36581ef03e60ac60f083cb1d0e4adc7928e530ed620f4b0941f380a650720f7c0c103de1cfc0f993b32d6e0bea0f9c74303e609c213cc4b3089a06f42aa82b109ba341418f8c1319d2151c644827b04f234cc2b88a608a8f08a4c2444dd86021372158c321060207841e584b302aa1cc42aa873f0aa61a4c36185d109ba0ac4591892b040a36e44d184331ca513760aa8900896706f40aa87310aa2155439f85571a4e380c34986c706020c844808daa889b07841e5844d09ba12cc0f083cb018206f40aa8f190e6215442aa85470e7e154c68e8d3115ee14fc29e8205173234d40bf9523115a20e4c8d8ce90f124f2c3654789837a1554180831f2dda34122a9c0c10e621cfc34986c70d860c749d981e11e563a1c2d192b725620e32259c1e1079603040de87310aaa1cfc2a98dd71a5e2d2c259968f107a1a4c3b586c70d864adc18e93b31d0d13760f085550aa610941fd8dd7169612ce2aa85530aa2381c0de8d2f02aa1cc439f82050d261b0c49585d1134638220f0cee509ba3cac7928f130b3e12cc0f08f0c896713747728f2b0c96055478c80c12cf23bcc25384931ce203dc25984708a3322bc28c47398b1a161c2f6463792020ac22d5caf5099e349a2b8c0c100c6055405e93a089bb2cbc77244b38c9606f4439938088e705fcca443c182d25692158c32103d336542678b1c83c305542428f18822b168c9b940c18e7e045439886c701823c740aa8f19090e045424a849130be38ac0f08e231c3a38a47188e3302d60f020f0c0c11e3a055478c84911c5612542438115037a07cc0f781e103d20ac475f8eb71d82398c26e80f726ba168476242b182aa3c6424a81e1090e06f40f482b11ce6059c72a8ed10372068c3498aa48563030478e81551e321244715849530be04540de82b10092090c2398e75115603dcc754473837a21443c687af1c7639c2158c11502aa3c6424a849130be030478e8e2b056211cc0de8e75115603dc9ae85a11e6511ce0aa8f19092a0ac40de85550aae05b41e08e5d26d239ac253869315ed0f060de873f0aae03dc71d935d2c2a1eac2ba887308e61a4c5788af52aba621457f863715f90ac60aa8f19092212540de8e690562059c71d87ad0f12221442890351d0103060aa8f19090e) (ReplayFast.packedGroup 6 0x109c7d348939126443a1fec49b021a0ff277dcefb0945443e6a48ca91b423644a308d9ea1fb2e4c67f834f1a313c661938f18a1f70d0477c50f98a22144c5e24ed58e9a4e94b8f41118e9a04442b14eb98ab23b5475c874d2e325c0cc0a4f159e2a13342698b3c9e2b3c5459650f59f5a059c84f46258c4a1722879c09d0831016e02d823ea1871bf47d950bb83fa0dc285cc2292171429e18a98948e2b1cdc38a5099a38a4024219919c9d931cd47644b2f86c22cba84bcf87237e0f4c8d54ea58c3e188475250958b4260c43044ee99dd25c84014840d0b2d1a4630f86210d2255622a3c227047a3a142a349a9ac561a244d446f1ab2204e483644a18562198425086f0a1270274014508f8e561cdc3224eb38c8a18847594bcba3463e0c12390ba934f269c5e58bd10a12378a842cc53189e14545b345bd83ce16f2836c1e3013e49fa5b7c5050a262dba7adc5111eb541ae19e818f0a320ce2831c36124fe00a40fa810f05fd40e606395a6a06b311c1868d529dab36746d98d531b7648846594eb9963a3ae4593473f841a07c4bea940901da1cfc76a5033a81257e2803cad118860c2c6124ff3b0223692773cee718853fc66378ad5099e31e27e8cad11f9b2b941148b089c8f15447234fcb84523b0a7d1cc710a1a2dc27adc51716e135566248d5519691eb63d698a70b2d3d4e01e98b49dd3054c7744f3bb05e460279cc35f03e93cd67c98f831ea65b247b8401b80361c42799c72d2c513cbe036810d093d3cb62c583c69e570ce40cc4f27883e13bc2244f25805e5d72790ced70b2d3c761db80289e3305a4b1d4d5584523552378c5fb0de13c562678dc89e273484b488d009e1b30e4c4a8c4e9e133c248034c4b989e2b1c2678c4a8d6b1ad40ac82fd0592574a783cf0723b13c26216926a9e0f4694842811522613c168618f91048e475a781d16d1ff610cc8ae4f01908e0e4a77dd3c5093d3be65548aba9def35846f88cc528c237aa779cd91312a372a777c3c303d61f7214bcad1052e2b32776c9bd15693bae2fe85969dd311e42624ee7958a133c61f4ee588f6151276fc6ed0dd258f276ec397093d3b6661986d518f13b5e32c8661093d3b5606494409da71cf439786c69da3170cc534ecb8e8207b42644ec98bfa5362762c13500513b069218fb107b247d275fcf7f07b245c275bc7351d6d3af628a97ac9d732c0c5918add24422c8275bc5fd0d653ad608585189d67187ca6e974e9d6328b418389fa9cf3007473c4eaf880e1f72715ce2b168d349e3b18d269d57016c11d4ea995922da40908c0e9d4b5c3cca0869106453a8eb61802892531aac18e89289d3f27ec1858a2c9d370c2c61442f385e60ac2356c1c30d593a5e74b8dc49d3314545ca4e979656133c6dd4e95840a2812733ce671eb605ac7df4e93af064262747cfcb1fa210947e646b38d661abc2cb4e8d8c5a18a4743d4dd2e1d3a062fd82b09cf74e249714e798046056a0f4c1e91b31398e9728e5a9cbf398c0b68e5e9cef3df48ae83d922cd39d6b34812c9ce74a04b214e71859e5e6a736c6a70d8939ae72d8735125139a61be837f2351399e0b68167214d398e7a9816b1f15397e0b390809cbb3df4bee91669cb71a342554e4f8e6a1cac3624e4b853e00a2723c15b03e939168d58f87079e4672721c0190a312f960838028896f22944508881111612dc25c8721039a138a4e3c04f2e0d230690c95d090fb031415381510d2921ee0c884fc900f5d4425944f98dce13e2400c0330f621e6c9d446578e021bfc92845bd8e7613fa2d8d4dd03dd13d627a84d1099a2adc5ac834f164d13d627a85b1069e3ce22d8cb23187e32ac6dc92911b6d13d65b68ab317c62e0c9488be4852f13342678ac681675744c768792800f391c029801f003a4becad6842107d6169c72c80b30922121424985270a7e10f427a8199064a4c94157829705420cd42fe808b0b2e03642d885bd1002201c32b902f2086001c8224807a146424c00390a48caf03dc0d18656900346cc8e391c5000f192c0034657806658bc05745bda47640ec84d90fd237a00cc0d1957c852f0c9419c836f0dd2165c2d88297247648f48a3859f0c9a16f41be8657212a43ec2f993608caf19342cf85f123b64d8483145bda412476c87a42978b7a2004403865702020a5c3fe88dd10f6423c9068fe1235121ee32b85f12d62167c87c89c72361201e8938ff120d6587c89e4801900e20048a8859f0c96476c86f48018be2195c08096b1052e167c402880110f64a3c2579327221d201e460865702020a5c403887d095e48b481990972c3e46da460d06d228a3fccb0f91288b7b16f4912914f0cae040414b8805100221ec94784af264e44322ded20b243a44ec8d790f70c96271a27ac4f51c8e0fac2a880eb0115146633182a889eb4bec72380b32b5a10f42498485092210841f585a706ba0d8c742821b09ea0a0c3198f271dde3c847848efb0b7a146227ac73306c21d041ae805301b21b1c19182af2bd616c476684f51e123c9c32580071e4113d67828e6d1c963c04b0f8f02816713d414084f71c8e13d407580b30aa20d7c1b085a707d6007c2f6858d055a2304c6b984f1c86393c78a835f03523c9c7548e990dfe568a721ced71d263b6c76a8ea11cba390a4b6c7330e821b1a460c4f501d6391c059855106c2)) (q (ReplayFast.packedGroup 6 0x534caa78ee508863ba46fe4ee58a8a128a6fec4432c86127a6fccedf06712126031978b23d65a44424493fad0a36741a88bb691d3008c01d906d32965852424d45729790ee601d808300aa387c1dc8e332cd258ac14143b98076020c028805530ee013c9a9808b25de387c1808fef07720fb4164831d05a6088c73185d10d821aec2f582832a6209c4308873720aa0ce43358465268a23a496c84a308f637f4aa793fd03ee37e449f8d491b4235c46d483590a9a1a8c36a874b109137f628180631dca066cb588a9518ae094c3f187e1106a234cb5a9813120237f2b5ad65f19fa3692b58d24321fe47bc8f0903ca68b022c1f685eb050654c49a792ef26895abe01995cc9ab30f246ac56a9811624ac1414fb981163ee414156a78d1a546c72d5697ae36365272bc449088613b472b568f9b0e36a41a08bdcad0b0d341a58bd0ad03371c2838dbe9def36746cc85071b2d3ae65e68ddf2b76379a449ceb911fe224a75cc50309de3ae496c8ef6a3470d3c8d1567d9ae60d1c6e25573aae6618c68c5679a3b213aa75cd6911d7159269af96492a0159a69a79668ace7191496797628d0b1a14322566d81a62772b34c03d0106034cb87805304e1592601c81b7036a0302789d7d91e25590e08698191c8d58fe0c890f2ac73181474b562f8d861984b1e499b933634045ca834f1a492a5e36993c4952b282454b84cf15290b2e16591d8a3f708148fd93169337266c6d483511771266e1a5899aac5b2404c084f1395e6347469084cf1e2557fe0fa8f2f093e57fc72356298a6611221d8c3b1080a165aa20c1e3288113ae25184eb093d352e1868d4aac470c8c76950638d56418ab0ac6ab05fe0c74be493e0ac2754dc15649ef8d2627ba75bc73d1d6d4e1e15597490f11476e01b93868217042c8ed55ff89820fb2af7c761321d573e1918761295f1aac3615089a1122b42181cac106062b12844caa1157e2b0c3e08ad49d270c4ca574e8f9d1e3a4c21684332111298653289ff099e2982699cd3d15fa133c6994ef3ab9e3bca79cce81082d3bce57983151a010a9e6e58ef2821f043c0858f39054d13ae2758482abd73a0420e55e1a5f2623aaebc7531f412c0e189830f060a2c0a2fcc5f90bf61372a95c6c91da654aaae9c03b26824f842d686c8ab9f0c4c1878b1eab735d2432c4e818bf23a02315c5f90c563a1a474d76311d123062f988c0a6fb08349be528d9ea638ca90ed21d2d4a4a3467f55b79982133c6625545aa8a32926d5cb21099e36aa6e5cf151b9556d608397cc9fdf022c01d9341264a3fba62bcc5718b51eb63dc89e48c7f18fc3d655b38a6e5efaad3c72328d9427e8e0903f0346427a751c31506122c3227fc19109fe027c75148e991d20ac2ad1d763109a0ac274dce9b206955c6355829aaac330bc61d834318bd55662c585850bd94dce8db980b26e554e6b928e7e9ab33c546ac8b40aa675fbc624552b87d263127f7cfef0105546e39a872b0d8537e66fc8bdaaa23427481e81a3237d20060d18800a9fb0d0c61954f595860d0c56a54d79df61372a6ac34f1add533e34a94c5a36e6002a5ecaa9165552869918460a69f00649a7548f8946127c29084829bf338046d395bb1bf14a6e2ce948e91db23b494d95b2a91f5a141c9544183b606e233cc75f0cf150ee1e994c4a823133cc1f53c58a1256e24d2c2b92ef9247e0fe891e87a310cc4d2401187a2004275ac1ed1d69389e2698e269baf00dc6eb41bd806606f26fdc5131bf54f062859560a6ff1d4c9bf51e1806a5a028ecc59123c138ee01f96b49c371ba48ec46eb8dd6386a70ec6271c3938ce7198006859b197c1664195832a38ea698c75d1a614ea618f9790a74b0fa4ada415382a65dea9c5c5cd05614e262a694fca2f707ec8bd4231843608c29c0c03131c9247e2a5891e934b17cc4d240118b36004204bc21d012d1c263a68708a6ff17649e05373995230ec1148d48a6e34bcc9215361b27646128c8c18f06794256870916d0be6425288ed18f2322459c88e977d21c94d2624f82d92b5e5904b225345a642164473f532bab5e127a793cf2708854c86221841f2573149c22451b7a57246da988c307184548369069219a4320d341a78b9ca61b4a9c5938d090626310a958c30f06262caa953d2a706220c3c56852a795f60c5460b528d862a2bc2935d2492202452cbbe924a852b57fcb168294a45b36a428a8bb8a44b49fc17d4437886e5f1c2b15221882e10642c5801d047d4876b528c0ca43334241a88bc0a41b2fb46e2834b1a7d482e2a284eb093d482633084c6a3b7043c0fa4e259e1e389477050fb862a2aa487d51d985420ce28dbcb1f06122c1a8dad171079645d2721ce43044946ce5b38c53069e30e28d8c75f0d89224e4498ef6a35f46c48d75035a06a2caa87dc31521f62c6a74dce9b15a946c6be7834f068230da8d7cb75308a2d928d4c29f066d468e0fe836c9def3bdc6e54d159a2a2f321b6c74f06d938961ec8e24a28f305c63c835116e1451659384d11b6d2f8e55b84d117c535662688df09a2b379c59a8d591a2a53d46be494b929633ca89ed1b5327144ee94084c6a2733a741a7910f86823602449c8932da6443a894c52b037d3bae7ab8eeaa24f081458f4ed58a223b526a3cc39194e08a46a34fa7a8fe4d627a2cfa71e8a10947a74fa78866) (q (ReplayFast.packedGroup 6 0x63e4aad86790cce0b44155405d80b21d9443281db0d2a09dc2f58281243e1a1cc19805c8ad715ac77a4c079da2165ca6c92088d0f3afc8bf460b82d605b47aa44138d0e0f0e23b849e80bb196c20940598bd60f0cb0c827704fe17ac1e185e30c8601648bf8aa91aaa25741e285cf00ba433c34a937126e5016613b827f0bd60f0c2f385e30c8616c4320860b155225742e78c071aaa63541e2801500ba01649a086950fba1a4c731840f11fe1b1c9a492690a89355635498fb0d8e351e3498302980f0a9cc7d94c495534d0c749921c8c1709dc2f583c30bce178c32185b11d7e182cade933f10921aac6e58e811f01182e75f8277050260cc153865b31f6104e6aa8f5c8787301c2f586410c8609fc2f385e30b620f0c0208497082625b4c2990631c9a1d0c3058297264a0b3c157813b06de44748d790972685182e24684970926108413f82810c664c9416782af02760dbc30593431d36425c55497bb2f1601cc6a3900e8c17182c8c243d197c62f321e1c5e70bc6190c2d88c070bd6190413f82770c660f0c831895d08424c1498a82cf296a04ec9b6836f26860f447dc81e9306e3a7477c834f1b150f0e35486c7092a123c21f84050785301e2f18c070b4e17ac321839d0b62104c99285b10d261b1c77282d9087a1024bbb44138d521b1c24583c3082644ea831c3c531aa016420287dca06b12142224c078c82190c13f85e70bc616c483184430bf61d0c81a830395ee0c0c6035095b0ba6352831c5e70bc6190c2d885eb0c8209fc31984430bf610143a190350b2210849a094b5002a0064b1882a912ba0dbcab98fb8a06b1a4c36386a92691182e8be91870c164602807cfbf1f6a3eec3058fc09fff10d47fe4f81a6c245c21e8d1731f02463c7ff83d121c93be65548ef916560d0458d4fb9a12a457279dc42d22f13cae7bf816920e93bd6290931c9d471244c394e9ba06a3a8c74d4eeba422129c91b4ee58e6a1a947754ee19da61694ba54edb856218c639886309d8b1d0c99f4ea18e62165a742c62f1d093a4e35596b29d0b035c1384e65a906165a25fc49f094612fcbc04c4b8a7e04ec251429798960a5c26984d118d538ce35982f89bfb5d1499f4d4b806201e26a3c4cf062a352a672c59d0b42465a671d5130c1d19f672d873512a919dead7849c8aeb19f42ba8676976704f47624b2f8a0e55449d088a1039e222c9d54b038392551a181ce9306052bde5818af715de0c245754af7862a0c34671498fa64646223a0d41d003e6422307d2790c1e61da39dc73b0e820c141898b0491d33f6c93c84c3098a17343074893899a134c57b4849b1f608ec2e7823d02ae629a403c61928b51d162e185ec8e832b1c1838c208e773394578830d18191cce08582aa8b7b0aa40e1994289ff557c0e1819689eb084c275c76325bd0a9e6ac8dca83db3cec8b8410d9c3e0c0408683630e820d840f381df0e660d7c39d81ed1d0a50dc19181b91cb60abc16482231e1e560443287452d520a04c239877054e3b3427a84ea854f5604ad68ee103be079c0dc83c9054e3b6c73296c91d410a9e1b187412d520a04ac095ad0e66077c43297690ba20d7c03184ff1dca140c15385bc8e8b077c0f381b92ed217441af874506c6018c7dc8281308e38cc22485031d9a13febc591af23d6094c9cb87e489d744e46a343b983465aba153c49f09ce128a086c3b901d60a0470f810d305a21dc02a80510aa261dc15388b11c661ce427542a7821a21dc02a805130ee0ee4075855100765a1cc16954f04ea387c18080632e1e021c1539641031a585419182d32d4e13fcb0c889324160f3447f8dca89ff149c22284f309390a9e01d83b9021a21dc02a8e1f2e1e021ca8d805130ee03ac2a8982d2dbe553c18084ff2c3243cc1e692d9054d13fe70f84ff264a0b24bde8f2a89ff3c9c2c28591260e13aa086c3b901d6553c13a80e90502387c01d830100fe201c1c58f530b5e4c94719930705920c74a8d96a729a60ce4abd88e9032207d40a0810d09fe536c1fc964309fa140c42491c3225646ac85e91bd30ea46fa424d76917665e2c8f588492c5a2404b1c8436821b064471e8029021a13f421e850091d30ee407488071ea6387c7198275264a0c74abd951b00760b2419c80eb00fe16bc98394d32d4e0abcaa78f750a8a12740868029011e263c47481e12fe2471421a900891d34754897864d11d1263e2a2978b03c249aa474d1ad23a6430487691d5225e420c80791d106fa16d4026859f043617cc07a80332631201e1dc807f01d6553c13a80e90502387c01d830100c6201c355831d27c24d04c59858307da1b0c77a8b2f20c60f1c011926311d2101c20896150282263c08b813f0336511c2818dfd1e27467487591c523c240226fecdfd1e264dc4c0993452cfa47ecc9e53459a1247ec5774f139e26424ebe28da89bfb37f49b89093067e0d346c4cb1b1b1a133c6c4509392023fbe67c83431a7d37f67898d87867e0d346c3498fa9a6263a403c3b900fe03ac0748e1f00760c8c16482d3100e0fa4a8d96a7067237f40c895fe9bfb0fa4a69954f1dca110c6fe8153212657fa403c03b077203ac03f832305a6534c11182c92a9e09d407482811c3e0fb436086bb0bca201c6fc8fef03221b9c158934509fe17e4c97963d09fa1204b215345ae86110a7f7c3ed0bca) (ReplayFast.packedGroup 6 0x3d1a99cc74d25114c7e00a801f267134d669a84cf1a7d46e68dc8aaa9eb73d6c98f538ba4e661da5cecab317391a0e341963c847308e414d5145b0ae14146e04f5bafb25d5c2828d3a9c6f451460b4be7ad16342253acf5b2d722dd20f0ca7503c22f645f6850b17cd172619b960b1c6d08f611e85c9263a4e2ab64d0b31ee6091c8a656c386862c5ab5ec5110a2e2e7221bc209086d5ae62898c78ad6b564c1f756b19df201c447e56af80e22beab54c52b2f7d353ec208d4ead3b1a9c36585e50b61026e04d94a09813302460d83431815131693984c4ab1749ccc744dfb9dea1a5253acdfb14e955c618e9570a76f1d449db4a278d62289a23ec52b08f92bd63b08b4a8e43185c57a42558e4209524cfc751133d21f632f887c845f0aec11746f183d61bc2a15c1fb285515e61be85789d931cf47644e43ab16390a73dc4d31cf539c624b8e70a7130d649c449d18b46274200dc7570035532e3098615115d4e5e99c8eae8d670a7435982fd20aa2ed299cc3b32c2949ce0f181eb272d3f2659181a9034e3f2284fc0932b3e4ce412d5073802e5a72099c139026600a24a2c945213d2c8e8399169034a3fea333c10724e6199c15242fb9dea0bea3adc75b2f6d1abe1028b228b1b1634357974484230844a654b558a0a2d52b48cd251a020d0c67b568b84122962b43c3ed07ee01549af5685825259f69b78574acd3144ccaa42b385665db2707c10b054929d6bb38e0e944f0ed426148fd91fa5eec53a8341144d58e697b936904e158c6ba98bb8973758e4b188bc48f5b1d4c1b889f5106607443d64ae38c2e1864571409f8312027a559d67b0a0a144c5cd43d195660f445e484cf1559590e99187dcac73143428b8dc0ac63142c5df4945ab2e2512444c88909b154e6ada9538ac3b0064b0b858d2c3958b60d19040a3bf16748ef562bac821072b0ac0d108c157fe1af82a49d5f00a40688eaeab7f045c22955bd8932042424155aba11642841ed8f549c1f37fc2868e0eab2f069c0d48fce8213042425153b5802a4d028abd3b51d3942a639193bea0e341c48e790a9056e455aac0d0d7249e091c7d954cfa99e41fc8e382bb2255484690883452f6142065ae80a917f541c683882c3057644b2838d07105724202abdc017044955be29984a28a73084429c933aaa870774aa74cf599ea33fc1a08b92a45b43e491654d5867e2d8aa67d10f20de0b0c8a8510f856e0ae4852477f8efe586a081d647266e040c17f4e9d83ca07740dc49c38386127a19ad6412c161072178d77505e20f5c1ee8f9885e347cc1ec8fae85df0bbc1788335138607d26c0d56f1b025e7c5e84d8186a20d146c04be39d3a443c5f194d4a27b0d44a674be3864a0d2474e4b1b9b3637a41a78bce93670e8497e42e585ca23624a5d93d067e0d3458d4935929624d44d9913c95672f8c26984cd156553f64808c0a929726cc4a58934a99f0d1c5b154cd84764cfc9b554bd8776544a732c33703c63992a5ac619116d035656a8acf0a0e2b42068c0d101a952a61908282a86f34045dc83451ae12eb619f8bac9f47493c8fb83db1f652dbe5b78fa2836f186430b8bfc836b06dc0da81f4a73f5f540f89409041a52e40fa5397813e4a02399c0932701199e3339536866b07d419a8732a6e7068c82953719d0a0a0a9b0ce070505443e8878d9c943b3be48d7807700e228727f7d209050536367f7967d069a0cfc6c64aed95da2bfc1a18aee9fdf3fbc684534998f253f46215345ab562f4a98fd7571a7d4c660c684faa6130824a3852f386b652a2972c0a901c149ae30b9308a4d30c7c0865237a7720432908cbed068e2ec26c4c351068a362267ccd3f173a0d2467c410f821e0aa2905d53124f23a1218dc31b0219482674292790e3133ee5cf8d41069233ea8eacda5302e2f627aecf5d0c11474e98f8f9f086a3d0a8d6cc0916be0d04605519786865f7a280c6e70a0144ce5b280a9146143a619b91aea10f2a1428a8a1ea0cf17cc2f890e885670acc16082b520cd0ace84382b322653996b05833703ca565a2a9c5531cc9463e939819697470c345d151798cbe25ca8b9c1db299d0c1e6128c17060e2b428a2cc43069a31e289cc07304124e7c9714d438e9e634a580cb01062a0c346a14b01961e0c24580512f947e28c41a18a2e9d3f3a7c518511d80e62b127cec4331f3941962199064a1fb28c4b698a3aa1db5e9cbe08a1e927f24fc87e50e59462285c1a78a3ea0db14440885065806a550a807c5f32a853ee604d841c9ebb3fe41c846858eb21a1277ac1eb20d93b960ee94cd03753afea9b964130a9398e15c82c320c911f623e968a9c97302c6158347188d35560fd8a10964708240ff89f895531454adf41e983d221968a284d3099a2c8a343d34d1c960ce22b3d34d06720a7c19e802903c6079403044c184ee173a25fc49f098212fa1e2c2ad2b5e64da02cc0590ebe650432241dfa5ca4d6202ed4f51589016634381df00ba17ac02c876504ee09fc2e7895d1551077e02c876510ca076c34a85eb00ba016413f93431d8225743b2886503be07742b3864104ee178c90f988d1aaa531474d83c531aa00743ee92f3109a0234c8286fd1f0e0f648ce405d80ba1a1e34380589c9b487c1cf46878bd6487cb0c405d8bc601643b282770c8221940ed805d047e4cfc00f86ab0e86)))) (q (q (ReplayFast.packedGroup 6 0x155e2ab896c8aab078c10781b903c6083c1ae827d0aa93aee26992069cf3181431c4e7587f64f6a0e9c3f9284505de3a6978503a605da723c8a703a24f62710c64d01ea39d20e9c1d1039a074c0af4dfb8742389a6e5c31506e136560a484d12a4d2f960a484d12ff527563a58605311d25ce18f98fa92db0ebcc43964b08c124b630b964c8c3b02f495f89d50f3d0e1e1c395148b7f4f4441b87a710de5b5c0714557875e1cbc39e96f089035ad41fb441fa0460f647a743fd89a624b2036c06d03e70fa497d93a5077a21da036c0eb083e01b4aa785570902544c93481f3054e45fa0f9c48124d21aaca8985e5279609d40f9974505a20ff2240c06d04fa04348bf827d021a16a401d841f0aae03acaa7806d251a0a048da84812dbe55647108dca890303a420f8557279609f408685810cfa03ac13a803b2a9e01b494685d100fe13dc4b698530d0e16fc2c886a50d8e1d2430e98db2716120420b461da24e018c62b82531e5e1f8c723883502f20dc4c08861c8b7f614c3438ed312da4a34b1e85fd2c7e07d42df8f2f1c8d16fe76998530bfa19f4c6d92812b5e105416c813b091207848ca91688b035e64230455780da4a34b3d983288b71cb422d406d80da107c2c086ab0aad160613a81f30602160420f806d0d8e1d8ca6284f331f60ff6075841f12da03a434a805105f20a7436387572a9e4a3401d8877059e51146fd963d29a61054c9783fc8b03107c036827d0d2613ca2abc27d298901b620f928d01d603a447f92d900da155c2c085bf08c118c617c865f0b2d16fe2d282812e96189c35e83012d39160635e86b7050216042df863106ba351a318ce811db516fe1b087431d0218c22abd2d911fe0c041b19531090e43cca3b81f50b020d8c2d286b70d7a0234ad1826d20aa39e432f82f880db09d494692d911fe0c0420f80eb1da66314879806d251a553c96c88ff0aae06e4c974557860221a2036c41f251a4b6447f83011da66314879896d01d603a403685570eae03a40758301083e4a3496c88ff1da66314879896d00da155c3968551007202242f485e52a9e614c0f9848931b625cc7238be50b7e105429585972f3a36522dfc4170a8a583c2c8813b0555155e769985312da5b543a18e4689e73bcc61d8ac90622303a20fd28d08863b8475d85570b7e107c77485e529b213ca71fd4a7095513ce03f8081251a03ac074849f2a723cbc2798e3f1c8e4ea408682750b195366a6e86b70d7a3a0220fc281083d3ba6c3b8051010217a42f28ee8a09717cc12e4ee18a4e4a34224497392e6412a75dc35d021a53641ae810d06c23aea2abcee10aae0d7408694d98d2625b22abc27d0aad107eb6f9559083d155e075827503e60434074806d1dc200e42df928d0b520b3c22484432a5638cc2ab809d1c8e5364b6c54e3806a538ca4245579e4e155aa3bc8e928ee130aa95c2812ab2103403f80289dc34a3407580e92d2e0d741b095831d770c0c75d45bf81d211842df86271dc259eca6e952aacf709f408651e78626479ab18cc7918662dc4410c82128313b8691b80e908c20a04770548fafae2422893d1271b4a080c5a051278416449a825d8db1c8d407680e904aa78713449e147158e5e1c528ffc5e92a114076a47901d23fd5536aa68b7118f231ac23a9720aa9b553428a850918de11d463a554d96da2dd423a8aa8a91f10c4217904e8adb148423a954d0ada1cd4b82544385765b129a3ced7291d4a5e1dd84c897372e6cb184f4583f602a40d64dffa4f23aac0f198768c3b37ac6ff8df11ac233146c1861d018e1b549c44e9988663f4a09bc1a323c104c610681bf026204dc67a4e8f8b4e0e7a2e3c20d281206e222bc5c708ad355e6cd8bcf1bc200946f44b318346408a582cd571662053c5824233a52e08ca67ad4430369164e2c98f0905863a3a5d6c93f268e33d474c834b17593d0e7a28f42accb025420055dd83224c728cad11f21ce46544d29192a9af017c014525fa30a496e7d8824924990bce13682f29d335e545db4e1b86de386a2fac4250be918362cf860d1ff23f7a69fce992d7a34fa74ccd251d3234826a5cd4b0062577285fc5270816111a6efcd991ba232e45e68ddf217e379a8bbd1772ab943ce27790f2a18347447c68247218148162a295bca403273c2554f2d803a3cb28ddd40f04e23a14bb847338b421cca784cf0923751dde2d18776a15b444c82b90ad24be456c0199826a397472c902843124b5472e21a8433240135ae35f94d689e702742799664974f35ac5d3850f1acd42fe063891e9a7f2e842898d3e973b342c4808d3c95672acc5ce967a9c37386c2cb4d37a3963e2c12390be8a3f069428f4b9d973a143469b46358c6a5bda74ad1fd1d295c1e8fe970704022a02ba1cc7718b6181463c5725946a28f43028a3eae43143c28a8c709aab07e46aa570d9816517460b50938a56070283dd1a7224a0aec83d4d879b0e424a832c5f320c95c1e8fe8e95164d5be63a68564adcb29fc540850715093af675e976a9fa73f4c80856b984fe0434a3a514ba086428c0d191c4a27743c404990229f2f47049259249229626948804f439f3e3e5c2168f4288f3008c23c913a8d5b544c35655ff8b3a0e3228cd5b50a314516c2b851122893a561048e948a3357fc28c568b8a7a128a7e9cf41048e3f4ab05cf870346) (q (ReplayFast.packedGroup 6 0x493c80590a10926491a805d00b206f10d492384852471402eb0f91c290b7216c8059222a04303d4326966aa01710a4216905290b7488c216842510b64082800c2c92575216e9118491090a493c24992392142490442d8faf23863f2607b82c32b8a3f8242dc42109264284242923901ee4904b0c83c90922493c1f39213094e216c46e8fe123853dee1ec816913413a5601894229b97080c6e5447981ae3dea073c01908f1015e02b80e68477014c11d46b18d624a5a0c7c18f23513556b8388b38ab23a523c1c1ff1aa91806036808a89bf3ab445092f12636141498088a711aa1d44abc87832b364a3c30086190c7a16642dd821b0b6e1fa494e80bb2742586c1ad8549115222dc34e8867292640dc44584df070222ca4cfc209133d1d063a0933e9ebb16847ae4f7d8b86418a765c35f20d538f600e8e3c8c7f0d9487d436f9d9618fa19ac36f06693cee2e190949d231b4c28384de9a971684bf98d4a9b0f361cb484e6b8a5e409a720c3f9280538060cb85272c8e420a10ac2150a4215a2211c1cf0845026e20e809b082d37260fc81fb03fa28126c2c82b188e306c1a58b7496473f245919001034641da631c6931a4d1ef6101834b0f7a318a6c1c0e525f2597a6a2c68f0bd21b220dec0f32be606f2672c209289646d25aacb550ea61d3c7004b559b4e1d2c6d44b318df63b82576c0330722211c3d994e3001e049a494c5a92d4101ee1ed859d00f51c566ed8dc90c0a37721ddc3bb31b51b664a58aec8d0b07940ee81ba8ccf503c74298672375198e9b482f88bb7176c2888b548a17230c46485e1108a412c00192a488d3526c38a84b2851f459c88b8f7d216a4594c3d915e821f1b6414794e8821700d4b4140e981d231e42858c5a81d31414c2540b39b9e36441a68d0e811f062c3338336802359ec008407f96624232026c663021d0046342918500fe3d4c026868500da446c7fe801101b24c94157916321c60c9c2f988c1006656a483a864d262a461a008c435230645fc8ba91810922461c008848522f901fe342807f1ff902062f992ad252501fe342806d079260cc06c807f016645c203fc09321c5013634280eb01d201fc040806d01b20f240268f5308d2023c014810b1c82024c7484469b06645c47fe80b399ca539a026c685009a60ccb5b9325059e4614c198ffd175e10d4056c4852301013634283c901b201b44949185216e45d47fe918321c6166410d85b706fa013404985f31a8a02b4460949901661e4c3ce83250ed622bc4238e3b256e11a483a992d22fa394c24291709a8b00d4019917120ea0b3c9924bafa30a3ff48b1918720ea587c8be4b95a30a3cec7fe4a719d7a60f2494c275010201fcc7e868501d601b42e786c920163dd499a83ed092e122c24894ad10f607848c0475b9c32306a342c30100da386418095d28b1b0a742c6423f9c320c0a022c00b008a096c130823e8313083c0c443a38ec60c7c86543418d0a1d6c1a083a28eb72c4c3428b952a2a5a3c34683a306821d6c9008d788eb71d6c5d783a3125247543aa8685068235140a38301236e51646c2828114e12ebe5ca831d0eb71a145ca95152d1e0e8c1a0875b1af226de3468e3f1cd51d6e34283a306825454b478b950d1a26dc6c198530eb526de1d187550d0a07e475d88ad1072372cc1446858d0a288c55789b717aa0524a8a968f278e47545ca868d050236149008bc7236e19f24dbd5152d1e1a1451193c723aa1d5c5ca868d155e0a046c2975117721aa4c4589550ba20c0418e8ba53052051cb6d89b7178e62245e94685972a5454b478baf0d0a3e9e3468fa6975f60a45dc95152d1e2ebc180830917de35125d7cbb91b0a2ebc5ca95152d1e1a34a1b85d924022f1aa1bccfd2cb22f4c3ab868d106a235441b882d12122dfc22f984f0e1e0fe4281942517ad33de03b82030ea61764c158dca972b50dc67b8baf067e2e5267bc341069633da1d1cbb91ae20d1468095152d1e24a48ea83a31cb524a6a8a988d2d1d0e8ea8a968f0dc6368c2a58737177235c40be835703fe5e24a938d912a5636842668b1f0292157c450888b0efa509405a83f912523614c148e2707420e8c2318d9ea36f0c04b6d982892535454b4786e32f12549c6c8952b1b4213345dc81ff1ae20d14680855f114a1ee458f828128fe29e4c148929236e3652a95d5152d1e549c6c887350eae2ee46b883451a021a34c458b1f28fe557426998291b0a0c0418e80770ea25c0c6a25527aa2a273cb475515aa2a5e1c5dc5515869e63ca777c5c3212a3bbc6034eb79dea3adc17e54d9834e04a2a69c5c307ca17b2a3bc06d07d2616aa11c3d910a14f9618e98f8a7bb0e449ec8840a76b4ed4a0e407b80f6002c9c0431b82d20f649c2423b84760c6cc5953d981264a3c3cb88c52b3602c41a498ee905720ac1a8834f181520ae5af834d16c90d4e3f6882b06a5448e24784c6a0f34f9467e4e639cc6448c83c53a5a7ba4c6a9c5c541309d4beea2084c6a4d33d547a38fb32c3e3ec28fec5a129c546d607189332e0d3c76b9184791e3946568fe83709d43529c72d470d8e1a1c2c32c8ea08eb31d64322502380e628d27bdd1bb0e313ba62d396a0831306fc0c481329dc3567c46598ee9db73de47b886fd1ef50bbea33951a821f0bbc0874ea78b0e160c753496d8076616a097c381025d) (ReplayFast.packedGroup 6 0x167c009809d05920abc8e1914d0dfa388208ac2c920de045400984211fbe211c3d988e3055e027416a9901235204a47bc831b22a904a6094906f022a10847ef8841118a210c45c82af1dfd04a68378115002610847ef88470f66238c157809d05aa64048d482c91ee20c6c8964115813a0b54c80906f0716004c8d482c9055e45447d1918280ff0f6c08a4013825201fc15782d5059241bc8d4809d0025045612385dc802710840e3960b006e0decb4a83db108e1e7411590092256471c10f80f5022a004cae890ea8457210c45c88470f6620f43fe81a3208a46dc7fa41c7ac5a470a094c09d235241bc16a82d3038e3d3409484852386068c823905720b23f2482641c785a6071c8a591a920de0b5416982af0b321114242951103ce068c8228f471f9240ea0f3d1bd20123e1c8e380330781071e21e894482ab03d4ae3407f85aa055481282c9226a055480182d300fe05548018421055e395a0aad22320dd004e0508065002504a609481a7034a4042094d37323a102760e381550b5202742e181291f4e0c8414091a905920b540f38c4b282e386c11541e7838e05542d4809d0b8604a47d386bb06420a048d482c905aa0b4c02181e71c9a070424e987904560d7cafe86792a065cd47ab422b9e1e2f8a0f3c0430b5210f424294492b163cea0e3c129038e010c2d4809d0b861aec0aa875f05920b5416981e70b2e3d5c7668f7d1d0249cc81a98e883cf16442e186bb0ebe3b340f3849d0cca11dca8183be83cf10f424294491ddd071ebde809d0b52170c09481551f4e1aec3af8321235241bc16482d505a60c0470d864120a2110c7128e811e4104a60948155813a170c2d491a905aa0b4c2f6815507ca127c1f286c10d76110c0f885f92c5e09d422b4191a48a43fc8a49243134a46fa0aac09d0b52170c18e85ed07ca46a416994a906c6482c22185f90b2e4c8400e8413090104a61cb96b8813b02741cb81910592055404e833703ce09dc13f86331316010c83782d5055e0c044bf97bd282e2f8c8e3822b2382149c21e8485329e39a426281c7025208bc4808bb7135635bca3e8d9c845f379c6cc8d7d1bbe37446ec8cb90e9e3ae436a84b52071071e0e382091bbd08aea0b8503134e1114969840928cd04a6bde8be3282e18cc21082af06024704293843d090a46fc73484c503d208bc09486f5238904a63a7836910622334a3692b320ce182446487b104562f345e484cf025108ae6bd822a845f24046f3422ba3461d3c2cf90672c02182401980a1118608bc89541918592055419b81e704ee09fc14086331316174421082d5060206445378919146629dc48d8a4712fe5ef4a0b8a9117c62884546874f0daa20841b589430a2a257c1b6864d106620bc2cf87e1103e0934a37822b0101079e04e839703cd13be277900c8c4b3e2c7e086fd1f7d079e0aa82d512fe601c2d485ed23520b2416995df09ba0cdc98e8527093a13c42224155813a46a416a8155032225fc7304191872e02720aac1e503c6262c04e804323520b544bf83972f7a0c7435d862504fe079c5f1864109ba05542d480431c9a06444d3831d03c661dc582827f03ca0c0423082771bbe18dc8df498b813a0b544bf97bd131646a41e48e6104fe0a040f281e3008616a418e8e4d0d76425c78786259c7219e431280609e1f0f247f14e6183ce07940f180430b523ba42f6980700c2137471c95dc931702741e4898b1e1e505c7749807260615a4a0381dd252d2fb67308bec9e1f5ef416a897f064246a484b8f0f2f1646bc77c80771f553c3e164833693170f24bde82d512fe16a48d482c90a4e14cc84b898b0bda601c1908337263a5e2c77c84dd09a63c3a4c5d1a9212e0f24164828104fe262c7f1cef9143a5e2c7d5c4d31f55395e85b8fe2813b0b4c16a82c920de46a404e8e5706020c844c5895d1f4e17ac625905197c641448df498b93160cea828c28108420abc2248be320a23cd4793802f21f605a41e08b39163a149cadd8b329caf46a42d492ad1cae4a3cc624e57a55a0b4c8d482d507de577cbea98070e721374c3b8e57004639fa956c321044252a4af2831d23520fbc9059807125213749b080231cad4a5e1388282a39f083c0dc51a7b2162a8a828d1511f26469c8e780f502d25702793c59f0b464692277d0510dfa413a04ec4ef013a110a277c1e50b5246a427785911e4e1184947c3ef2e8d13be2d481e70892110c27781e52942559472b84dca48f043413e808b248301541f65239a032488e0d1919ca42723244728eff8dfa167c77f51db83c23e5a841d0830afa18328eac1a3006603d43268327262604b28ddc0f50066068cace94ed025946de2d180f50c9a581a8dac5a1021546a6190810c80ab00ec02a98c301070044041518381ea476a8b3cf931f06375c7b847778eee24da87dd8a31441432e1e59808a0df41bc16990a2a107167c33d937511f541be83782d505a6429484189a520c141be16982c920dd42de37e859f0be663bc46190958bc21ff432695faa1070b4c83f507780220222835c55110ed418e3459200a0a7173ca0e83f0a02f186464347f5a02e1fd2477c61904d1068618e8694833b024c2d0837b0be606840ce802d205a3d7447793810e9620f406d85e12d82186431e88d903ae03c402398eca017410480584350922491a805d041086a))) (q (ReplayFast.packedGroup 6 0x71e49a828e825b071c0969594845f0dfc04a877083e33724ba091b8825b071c1b1835d025a07c4141422b850207c602c85eb0115071e1b0835d025f004c191412581ea0492096c06d03e104ae2e28dfc824f1d4c85d40f7856a561a062c0532d1200449af409d80264c92024c0131d1600640624045954a2d7c0388a1a8017002c009932523e900361c080f72465002e005801327963ec2005c00b0d7e4942005c12b0b46003400580131162560c1bd809d268200ac00b9325008a436c88691cd0436012404982c3021648cc210901d304603dc2fc96bf24a501162d1866d02d20f6418d8f7b15da0b0c8e484210b2608ac932400d8256027482790130d7e416c2d182c30635002e095809d00264d0400a9325279658cc005904f083e3fdc6eb86bf20b5002e0099341002a50749e59583025602740158017264a16a40e38421008a002c80e9823109a274c26e400b82d20f640938079001600343cc80aa824f1e343c587af0f2e62f4093404580264f2c2d4932526820054015809d0256071c2188427084258cc2e2958306f6005c051812f025a05a4117899d024e15cc2bb85a30f561da42f080450d7e4452117c0f501ee45648a19153045717e4b5f41c7825e04b40b4883b108e1ecc3ce8155a74e049a096d63322aa375c096412f9f4a13041b4412d8d7e4962095c8b1214504a632d807500ee282204ec8b12295004e15782d520de027407a812f038e08bc094801303460d24a2188050f6249ec2774013825608ac8fa836b038e08bc09486ff045605542d4812f20de027400982af00860e7c1f2812d24350dae0e3822f02521bfc115906f025e00bc04e80f5043e0abc1d0837d00960dac0969233209e024c886436b825e012c1be812b045641bc017809d01ea087c157913b246504a6115822f038e41bc097809d055e04a2096c02f01ea05a493d963b0f560c9c43990f7222212bc2429108825300bc09481a31fd23c64827412982520c9c882412b845605542d4822f038e41bc097802f013a46a4157838b0b460dac1b482810256408403980771f4e28fa095d1a902aa16a4115838b055e41bc04e812f005e071c117836b06d20a0407a812d100a1ec4471812b069e01cc03b827f146104b60e3822f055e41bc04e812f005e168c07a9443069204b21b5c5a32c110da61e485ed0b863e92115c2af20de0274115822e859317cc84a82c885a70a045694115885a0452164c8c30c0d0556157906f013a08bc0aa822b8b3e04bc01781c70dfa40840b4822b134a3f9a0aac22f038e41bc097809d055e0b240aa904f23aa4432164c1c7025e41bc16482d505a6495c0b490ac845f08bc83781c7013a0b5415790452376441a117c2d524a1079e0b2815d2615071e16a91c7055e027480481e71e4e08bc0e3919c845f079c097906f05920b5416991cd234a05a41ec8f0683cf41bc097809d055e079c11791d702aa4732117d06f025e027407a82af0b3e46fc117927a83cf004c837812f013a0abc8e291bf0b3e16bc021839f07ca00bc07a816924f640843d586fb10e646ac8e08485095e46f20e3d58511f504be8d48013025e58640e38f8305aa3e4c83782af013a3c9c0f395851fbd079e0f381c72352004c09796191f0610cc7a041c7838e079a1afc5a10be9079e8d48fb0825f46a47d8809d235241bc16a82d3055e071c7c9859f025e3e3437d8f411e7a00cc710412f838e46a40f38f8b090a3e2404e82d51f26193483782af1eca0d7c7c78e832c6e0b6c46e8873025e12bc2db8f8524f23d7a1afc1c72352079c7c584851f120b547c9859f013a0abc1f28f85095e21cc46e958683cf0b548d481c707920b2416982af1e69071e04e906f055e071c0f3859f045602744d291a91e7d08ae01981a31c41079e16a91a920de02741578f5123763dba0e3c6fd23520b547d9409da0de027416482d5055e44ac8a88ff5074e2004909409d8592453a009c013072e0272094c829288504562f88095255e232cc7a409d813a46a41fb8013884246a416a8013022a04a47a882d523523f1c7c9906f0592454401995cd1edd04a683782c905aa04548a88013084200bc8e39251208a57348834115802641bc16482d5055e04a42cd81c7045600bc4bf81150dfa38848a483dd02d22ce208ac2d5022a08ac0e381290b36004c8d4906f05920abc1af86fb238212140f3819086bf00bc2cd8e212255045608a919d20de08ac01781c70252166c08a801305920abc37e8e21226908ae08a91a91f32071c8d4822b06be1bec37e8f8c86bf04a42cd8013235241bc16482af06be3dc471080331e810d7e0e391a905923dcc8d489a51ed108ae16a897f038e04a42cd8013235241bc16482af090a14fc2998979045619ec5e888e517da46fc3d88f491fba3ed2115c6fd1f0d071e09491a920de0b240e3822b06be3de47c886ff1f8612147a78fb72b864dbc7ee435f8252004c83782c9005e0abc8a7859b01ea04b6096822f8f622394ac3422b822a004c8d4906f05920abc8d28f9f226e00bc07a812d0f561ff4a21832721e1071e094859b002646a483782c9055e071c0178e21229d071e7bc8f911eda1934710867b109e1dca094c013013a46a483782c9055e04a48ad91d71f8a03d4017812d0f561ff4a218327222504a604e91a9059204a47bb8f8f134a3daa094d06f005e) (q (ReplayFast.packedGroup 6 0x12f613d8bd3097a4d945e344bd842e134c557427b8502288c05e821717721d545b489f5155d085e5ec8aaf12fe0a045118217178e01cc38e8bdd097a2f4c05e8b6904f64d9c5dc427b897a2f4c1408a23042e2f1c557807304024afc3d188550ade17449e18bd516d21e7c978827b16fe25ccc4b8ba48adf0a045118217178e12f45e98aaf00e6080495f879f25e202f438e8bdd0ade2ee413d991116fe2e94c4b8b688adf2abc3a79557060222da25ec217178e2abc3b0856f0c464c0c0ed81dd1772632423083a1259e179c5b48315097a2f5435487450f111c7629a94d0842f2da42b78217177253442f58aaf0502288c1008761062a4d945e9827716fe1c745ee874f06e220bc9789897174a57bca57810d092251d24bfcbd9155e2f6c9818bb90ea62da418a8dcb106e1e9c41696f5144601c446398730a0614d42908bdd17ae1b4c03889f5113e073c5bf94b109c9231e5118bdb0ea63e845e948b7861657bc5d248b5a3ca2dfa44ec27d1445226e0389702913309cc5bf48978ba20fd2442c0a9155521d610481fb156d1cbe397873d2d652176561830b18391f3ebb0965e8f9b14446384499893217d4ade47c9846a55c23bec5171f751736978881f2a3223ba17ad1ad05ea2d941a28c2a85eb0d2ca6a42418b4a164c2f6401f85ea1734120801f0c151dee9429548851302ec672418183020a2215ac1810569079e0c081e6833b06040ce4635830218d2394c18125e51c860c0930a8d8b0604a5245dd8302646a2b6c1812ae9153e0c094f08a9b06043e4454b83021f3a0ebc18103ad15260c0877c8a3f06043e6451b83021ca226ac181116d12560c088b488df26cc3904431aae626ec49f43958d8a393c3559612871f16942ee8596852315b4396851e83030e540c08e6f092a3c8c26a838b1e2e25fc72888fb1086226c2188ece83030e540c08f0b090e0a4478d8e5109aa00d41c5854b0a9225fc78b81a50a36226c421838f08de3c42148c1811e1613541c58e510a9615242ce829112fe3c5c0d288992cdd0a4624383948303394426a81810522210c47d8f2289ab3b8c728839509220e5424b8e6f1e2e3c8c0d284350a96152428d839509aa225a28fc72b0ae5147642c95b089ab21cc0c0848b1e1511b62cc877a8863152c2a481a90e0214721cace511e523c8c1ca8f0b08da3c5c37d84311dc6262c26a82c31d9d135637d84350a92147c44d88c7113a23949c9926088db3ca47918f110b3e15342a4846d1dc600d421992a5133a210c78d888709aa11be1ec83cb1c5a07cc778446d872a121478543958a9a15241ca8ee30a9e3bf42378f17087a3c442368875110a58641e484d488df10d4237454f8a9e0ffcc5f885c872b00d42198394933b15342a483d709aa5974aff44318a961524c6384313035262e2468e6e8af7168c49b92e1107e15ec951497f9ca23c5c2188ee292bb1d84b6a48e3806a1684b08481584e64dea3fac7f50b750a2614486d1102921de40290c490b70d6c88547e79c324c9202dc27d10b61f9c02d8011060221dc028869490b7016c008805310ed1f9e02d801100da03640cd88e3268617643f38421208261440578e9b23861e4c2f0924d2206567437e914d2d6e493a3f3d4c500b600449a188e30bb201b4c288e9b0c0a493202dc20d00b609f44bf8af680b709f4106895d04ea1f9c9cf93251de64ed442d898b044a160c2c2926d00b5262e01f85c692ff52e407647e7af7a3a244ae93250fce032402b858b233d1f9e355907d1d1209d410683010fce14fc99d98d7088e6424bb74979862659d4958485b9e86092442d495d86025f5434a491b96720c546ce49199df218fc5d148e38502603c140831506122c2a42dc85b2461232e3f58282898301cc10088a5114e1ee4941817503a21302455c66d316d21fe3ab89cf05611c762f591f9135112f6101814917ca13443da87b910fe20cc38e84bc909f16cc175484b8e9650c241dc17d066120a60a48c6a9043048483f48059faa10cc86a480183ca43cc7988591294104b6096906a88d304b4234470d825a1c32098c12d02610136096804c8f6704b46ff47af825a4d1a3d5c12d19e90bce09682f28f3304b47074797825a592202dc12d00b51e360968d6a847b04b411e41b5825a06d23c4c12d180d1dce09695ea8ee304b479745f9825a17e23a3c12d270d1d160968e808e6304b479c46f5825a56e233dc12d2c5d128609684a08ccb04b476b4661825a3aaa060c12d0181196609689a28c6f04b4455444d825a1132305c12d1095182609687888beb04b433045dd825a19622dfc12d0e8d164e09687308aef04b4a814551825a154226ec12d09b912ce09684b2811b04b404642b1825a0ac20fac12d03e904fe09f938d002260b22b9d52908ea6072277c2850cda045c1b144c5a7fe3122261c51503fe548c97681b089830804a2f44b5840e185c05e85bf19f912bea59944f17ed11de30597728473173411c441f9d360d2458091ae88270bc43a2895c88132c7c0388c3a877f05a46a543b1840a07e45ec439f83fa2c7a1c0c3f30992130c242848d2b210dfe1d8964286db34046918d1b2bae29721b5c2c308661bf4841425d886206945764003800609721b4c0131d4e08921b1c01305b10d8600993e086bb169ca69431b95fe0d3c55242d58a1a27ca15ac35b2969) (ReplayFast.packedGroup 6 0x13b45898503284a2cfa128c6fb0bd64ff443d82170bc6179c2e88b1f160e190414081291592282410384b3168a3924a0c825115c121ee14085eb0252022c35586bb298a3dfa37dcb1f1682190437d85eb10f62cb222ec5db08ba54f243dc6a90d561aec6ac94c522fd1bee2f185e70ebe12cc1588679168a1b9c58985db3171094641b87a710661f84564828114122cb4094922704a22cec32cc2271d0916fe596828101163e543af908f0c8a4b3c32c861f2a1216fa2d8c0711f410a86acb8ba4830f58643f393250d26061c1cd8bd3136e17942f583e5054216c424e98db027604d443d917f230246148ba917d0df6461a43dc11731b6614c4db8bd516aa531435582cf042e0be4ba29225046a4d3443d834103c22f1c5804bd58b22614c4db876307464b7c0ec948309fa0ab48ed45b1830e123447c42a1ac321f9c9928693030e614c2d3963d0d4e0a84246866905b10a86738849c830f58643f383e5090a636c2498503264a1a4cc29872f2b5a0e6c5e985eb0b621cb43b181872c7a19ac151829d05425854a628bd50b8e2f5c1a08bd8830f16c43b196190fce0f9424284930a064c9439795ad07362f4c4db85eb030e2f54a0485c729060d045eb8bb928ba2c7a5ecd17f273a3fca5ebcbb9168116c6b0c87e707ca1214c6d84930a064c9434998530e5e0e6c5e989b70bca17ac2d385b10e86061c5ea827d05b2449c5aa94c5050a45fc7f98371106620dc40788a90ac637c4a828d60830f1604b0a8e1d03ba061c2a24bd58926140c2e88bb916862d0459d8e1714112f4eb0c93250fce17942f585a730e65bd43b093032a9e124c0ec81dd09221cbcaad85b129060a0c16c801f04e114062c587450a012f269888c0e8df7129c37d4bc7a47e51747758df0977356b423b4ba58382085a47cc1c111f1212e302884a8297052c9c74ba38bba22b2580cda508e6368a4e6c9cd29892176580885d18552dfe30b974d089d2da66838d0d2f962e42388c711325d11c632584a708e1271e98f808287d7081c1f548f9928a085a095c6ab0532240cbaf827502564cd211fc301047d18ae35594448997105c7968418898303d415b923288c3134c26096f282e713440b9445d8dce5aaa1f5c74f11f237ba198c6d5050e0d1c19840d1a50200a406883bd0996118a1f3ca1500ee2a42043c08701aa01cc62795d518a5021e03880752fb5001e04e8087000e1b2470c957e811305ac8b14087810e0f9c00883eb007a0224060c1dd03ca0302044c45d0c561182043c03d01124a347a9862b010d022601e89c701111e463c8959890a33ffc8c2481ba64a124424b97bf128a2a8240bc3dd1bed0416121816d05ba0c5c40b881b0ffa1e3c08288508f23211c3c88e948eff1dfc47a408381060222582c03b26a6014c83b4477aee611dc7954aed8c724be49724aaf8d2a0c0a511c99f2a91227615f82bd214911fe0f280d308fe227248cc5a127b9107e20f8919235d27ce58f8b452d9e2cfa32dcb1f168a56ec59f42918a420a42094c65b0252408c56449b3a63a164a4d5c303038d26a63ab870e93472d3c2668b58933b62a4c55498b82ce05a48c546ffa9b21bfcb3e47cd9f1a474412491688df71bec6fa40e981d231643e68c748437086ca79497f806600bc7a04921808622d246dcec92e45231e8e288b78df6470245ac013268105563cd87b1034a10d40aa489d85460d8a44cc1e51dc921fe3af8eb28cc32b2c5638abd159a0a5ca308ac0847b19840c6823c8e3b2b5456986051591198e1048d828c3b02ec07293bb2921172e7e7908b0866428a2c4d8331ffa438c8c29171012647f22c1c2290b761c94175438f8d6e1d141c744138b52027420943c79fd60f1c2e58662897f492437e924a897b353c80343b1850217ac045830100b109ee0a4820100e6187210bc21704f62f6c3a88aaf07622da425e88db1072372c38e44bd8b12085c2ac827b097a160c55784cf17aa134c5e383b1002212fc354830117b61d4431e85d1309a2274480871d84fa2ee22c4c3b1042e160c55784d3178e133c5ea827b17b6184430b9344897f054c35485e90d1e0e64c2683f3097e004c99b43b196d2085c13d8bdb1446160c55784cf17aa1aa42698bc70ab20ec425e83010ea201c42c48bd3118e185c95f80bd17721e9c9d0876311b215bc31e889d0ba261322c4caaf00e2085c13d8bdb0b06133c5ea86a909a62f1c2ac83b1303e5cec5d2846508ea47945eb8b7f165e18bc43f8bdc8b0712f41808217113262545dc456f8b0616148ff44bd84f62f6c10b8aaf097a2e942b78bb90616162441b88a9116a552438e8a22916b15bc5dc8aaf04f62f6c10b84bd174a0c2c2c4883711523aec5e3855907621d442678bd50d523514aae8563113b140c0f0857308ea289c373471d8ade2ee410b8aaf097a2e94185827b17b6162441b88a91d762f1c0088b690e3a09d499f90b916fd15be25e8ba5155e09ec5ed827d144609cc45a8b68897b12f42b78899913a2da410b8559155e0ec413d8bdb0ea25524a3888988e3b1f9c1fb456f977212f45578217312a0c545b444bd842e156455783b104f62f6c26784d317aa2f1ca898fdb29d6607c5f783a108ca2f5c5e98bdd03c21b4c30b95512f525894450427b84fe09ec5e384bd17720a04511821704ee2da45bf8075124109ee13d936517a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ef629e95f08f5b16eca70826688471d34211952c8f331aac349831d2ab51d9e4db89288ebb545c93b93c08e5b145cb76834f297510a68e984288e1f231c8e344299e963e747e1440188521002386ce2f06c508c611882ea8e0b15c43cc46fb857242da37bc40708851bc630c96548ddb2d441858d668d231a44c5d468f88ee206a237c31508dd1a2637685fc8cf30d4486c427b89a209ea00fc72d003d196e0098e1880ff00c403f4635862a33da2f1c89d1cc5176e00b8e3c8b2b17ac30045518d1626a21cfc1f9073d12b637a85968103087404041bd812206f21e0c02f078111be10187ac87330824597433f86221ef2199c5a50e1904c609896ca865f3514b4e428b8fba1cdca0a4251ab4e5ff2106c5070b29060e288977e829b1d348f440ed95a628f40398c50819b267452d8c0c81971d34b7940c99152548a004c14d16820cfc004953d0c6a2c7c5a2891d042d01ae0c6850331ad00260a68b41067e0024106806b0a0652ac2ed406b80d600260a68635163e2d0419f8b45141200249cd8901069a2bcc2f194c4801305341288a09001218d458f8b4116860cfc5a2874b0a06176c06493e330d65f7c41888350e46233446a87050c7219b42e886c92d9a043415397bf264a0fda064c33f168a140c31a8b1f069a5efc57940098c6a2c7c1aa814d224e2d041288b43067e2d143a580091676185c0648a09017a032c2ed87010dee4f8cbef8837105e20d43d3886f092a4afc97e84ad167a04a497e83a108de0e6c1cc94da8197053431a9127163e2d041288b43120259849d08249159103260a6833f168a18d458f8b41019a079406480cb29722bcc1a6945d0a0604ccafc40cd841a09440a6800916760cfc5a18635163e2d0413a8ae115924b2402d8b07258e240441b85030bb621bc0c6949103ea0fe43784009867e05345a08009041a03340c185030bb60634afc813901da096e2a8808283070024035c635163e05345a08ac900b62402004c33f168a18d458f814d168200241a683430e022bcc589890103160cdc14c94c4801305341288a09067e2d145a185ff033618d48938b1f16821d2c49c893b27c64e6c4198837105e1e5428185db0dee1f843d3881f15c259047428b13044e2b24bdf8af309e6002412d80e500d6019c84f832f066603f40c1965084b7036c1254009a86a03840e780b9016e0024199955304b60a2ca1f463584fa05345a0833f168a09445a189391276282431a865b04e62b844cf95233122085a32dc635029a09445a08b43067e2d143a58b130daa196c10b953d2a4605f41a488a111463f5c40f88cd022e55549978013050a576232dd8910c6b18d40a68b4114120824128833f168a2d0c49c893b04e62b844cf95232aa24e3c10b8b3f0a06634427f463596262b2419f8b45029a2d0457982510f82085c504820916861d2c1398ae128e255449c78b3f0a06409a0a6d303067e2d149fe8217163e506441888cd069e5bd45048577029a0c041288b430e96273433683eb0e0e2cfc36a9641162515de2819872829b4ff410b833f168a5bd45049303029a0abc3118b3f0a1e15da311c52130e515de19f8b45163e506441888cd106e1f141a7825116861d2c59f865b13e61b4c01290c725660294ad243bb8cda1d2c1dd414d95e618d419f8b4527fa085c9818b1f283220dc41687c5069e15dc59696f5313a282449c844b0aae61cc59e8503023a188c2908b3f004a05fca00814d014a190605c822e829b506441b882d004a05fca00891f014a053411746238a064ff410b833f168a4c0c58f834f2dea6274a3486228c6b0cfc5a293fd042e4c0c58f9419106e21bc3d38577165a5bd4c4e8a0904a22d0c59d80bd2cb24bf41d093252acd188e2908b3e877717441dd86348bcf0c044e645e3867e2d141a1834f1626085c2dfc18b05320cda2bbc5e30b7e15dc3b084f31d2653122f1c5bf2dea15dc58f93fd030e0cfc5a28217069e0f240458e768b7f09445a185bf0bb22b222dfc577163e0c04b7a8a0904a22d0c67e88330fc20f24564812904a515de3b385772586085a2bbd6f5141262741288b43067e2d143a58273159261c457043bb8d321b0a1bbd3fd042d0cfe3458377077613cc5798ac904a22d0c8318b2d0eae2c7c25587172f461c3c3728503167e2c4c19f964f106e20bc41a882d103e2354a12942d26fe0fe404c95cb0bee2cec43087f104b648a48c48a088777418c596875706ee1a3472d984f2f461c3c3728503167e2c4c33e8301063a0eec2a0834087772b2458f82511686593c41b8835105a2354a12937f07f22cec8c48fee86ef2b241288b4306ee17648318b2c86ef0ddc18082511686418c18f827d02522c1c504827315c202ec80d43778d161fac1bb8217168207fc1288b430ea21d74bfc8a0920c65b545968129054e61c45f4954115c2624c59d425184fe15dc12842b18d5249743af89cf23f21a247ab82b084a30a041288129077616fa22ec6ab0d2646c21ddc2811412178c5a08b1f0eaa09440c38301312a24047d08f1516761d7cc4586a90d1e122cc2683bb08b9178e12887650c8a187c3108e868aef21fc128c6fb10f60944180973f09e5094637d85eb27fa21ec10b82810252022c59685e30bce2b2458f8a091efe094418e8af30696250441b87a7105a489c59d86232ad215dc33c987307f2) (ReplayFast.packedGroup 6 0x1b4300804f26064f2c1f482832a620f24ad680630ba2022496c80830182094c3f287e30f4e20d40628d9f14f216241cf92be818b049c0628a98824f049c1bb40c5840e0dc44db8b548183032462a8a35276230ea044c04f260601b414189d32a8609c2041d30322e6553a028c3fb04e1013e03681f3269e01b4045806d2b5a01442d4836130664f2c15792d911fe200401d83c925de2c14c95884d067a21dc027862b0b02106cbb184190b22023426d84e7055a641402997f505ba0a548f640539fea0e9c8a7404d86e60132028c4f70076020c027805100da022c1e48053018a002416993cb055e51dcad680630ba261dc34a85810112315c54a80c1061a45c48ba918722c6461437e8ffd006a599c86540c19ac635840cf8d5e811304ac8f74053a79646a401d806d01120a0c03680c10106014c7698270811318a422593cb055e00ec2d486010c160b641e488f928ee01b4ad6934f25de022487988db2cf1022600492ff239e085ca88914b1c620e3442188411172231477f808920fd18a601d82d30c52180476989c68c530b4c0368ded1bd62a4c31485d104e623e465f85030de118a662a806d152637b403185d111f2140c769938f2742229405a87e12a0e4a5a169d1a9279506e630c80bb0cc5067e05e86170cc504ae8df903d21fe490c01a891881db0e5c37740c98e7e31ec0958c77037218a462280c916e614fc7359891041e522c937926718e63064c688c350e0a141c61383472a1503260dc873f18f604ac63b819b0a2a548c45192eb033e032415787c1186a2b4cc6f85251c0231ca064c73f18f604ac63b9523114e4a0c3148c450ec6032451e82091306260460c86a1064209cc61a92df1806076405d948301ca0cbc076419f8e7e31ec0958c772a46229c9418629188a1d340648a3d06a230645698273113a0b4c6018c6d033e216a314c365037204ac63b873f18f61d340648a3d041218a45b9853f2f7e30641a6862d11e64e74b6988370a0e22a463995352dc62b4cb7984cf18a231b4b1e94eb064621fa316c1b90a7e5efc60c831115a518a639f8c7b025650a463b43fb8c523b4c31694dc83731cfc63d80c9147a04ac63b820918ba053445388ad250620e40dc8b7301520b4ca0c8c4485a7032451e8273132a300a0dcc1b9188a04ac62e873f18f631dc1698c730a565efc569971718310b4e169812b0192314463b83fb15a50b4e26d81b9188a032451e812b18ee082439f8c7b18ba053445688391142219c4aa8c190276510456986a5259a0b4cc3b46a58d26032451e812b18ee082439f8c7b18ba0534452880f18da1c340a486a5177238624aac73f18f654ec56941b9819228f40958c7704121cfc63d8c5d029a228443388ad0e9a1d8cc48820f18322b4cc688e3504e6309c1808c0306b2537c0a380bb0a3e31440bc81bf037214ac08b848918e65044a498c6d10c2319a39fc12b18ee1a2c0648ad3240231441fdc08b01da3eaa169c3a107f6319a095c12b00d6487c62e412b82564ff45b9412ba43e623463d930305a604ac63942d3819228f462e80a9188a009463d412b819231749818c45147a04acb208c34825702a4b9940c98e7e5bd41698c7712aa03248bf84cf18da1aa4aae812a92ab0d94169830106225b9c60c86ab12aa04ae0958c7a8e7f09f4622412b8e7e04ac035851518ba4d6c5b9412b86ca51744808343069a5b9c60c812b18691cfe1b28c5109a645fc18896e7183204ac8cb8c348d4b0c0418e8693184e0d8c351947881931a9418096f518ee4b1c41b8a752dea31dc1b2810d0e7e1ef45b980c918f529d663b8c5d00d62402352d6f518a20b4c63b84d30602625463b466b8d4a19aa00ec015003a08d4a224a5b84e632f2504c6170ea2547a4fbcab7162e0d245ac49f382fa1b5439049ed99e233b45c68ce919c1278602a827d0116182c04e803b116a0fb2305c27d269e022c9288ed30d92614c3b183a3251a4b7cc8281d9067a182c8a891f7208a0f249aa883d0bc2441cace91c693bf397c72e49cd8cda1b224d4c01306d20054b0e493b88ca045c4f049398a2e589a1bfc37f29411146cae92e487f70fec228491d8a4661ca44ec6a90d261d8c19086c690ff1aa499996aa90c31aa4b9d484b86a2108a3adc249048e0baa2f1c0711f610ace2f182b288bb07ec054884a80d72184c28850300d6528c430806b0842140c81380e880d72184210875b01d25aa4035442b828205248248c6a80d71d6c22e85111c6e140c430806b084203a443f8c430e9e28ecc3288370f4e21bc13b8c0128f6227c215949115a231940399365189d21fe621874f1476081c4be897b08425d0c63b97bf182e38dcc3289f72ffa20d463287230c26185430c88d51a86300431c866d0cde19c42e894ef2d9a0f24333953090f75904619475ba7fa218222ec86127fa218421080e90a0601ac8138a3f18f2311c43d8c7b08ba1d6c43f8ad518f23fc426994eb18a60c8c9a8475b98f204ec3ad8ff108ea1a4c24e445d95aa311c18083b106223a6c22e8c1a8eb72b5444e830107620c443ad489d947e21fe1048755291121ee56a8c79188e28fc43d922b06225aa460d487b988e31e47f884d308ea53ac3548c531d365cec25a8c6880d710844ef80e900d62186430857714e92186c46850313da2dba40dd4192dd6500a377c5270ddd)) (q (ReplayFast.packedGroup 6 0xbf4186831313d90bf60db97e6854f0904046805104fa05442e882a705fa0dbc58583050d262bf21b7c5d100a2023413e82a705fa0544120836f14020c1434989fe86df1744028808d04fa0a9c17e8151048206e456c83050d262b5a17ec0c9157a06e44fd42a784821afc028808d124609f40a8933f0ba20a9c17e836f01922af4c8589fa86df090c98a8f5885fb27e48d38ab8854f1afc35e82fd065e01440a8808d0d7e1fac12082a705fa0dbc35e92df03ba16942f687390b8652821b7d33f0d7a169437a84ad2c7a170c33082430d2643241e9873a85fb1af404686bf25be07740ec81f70fd60144491827d0d6e16942e8858b0e8a520c17c955d038e140c77641c7816625240e342f98c4e1f72153c2410d7a023435f92df03b607640fb87eb00a2248c0a8933f0d6e16942e88ed10992131c2f683af0cba58f4a4182a71d4211a428180b301922bf41828b0a854f1a4c824848721122ad412190d084831a4c120428f9fa242f2120c6bf22fe1af404692df03b61fac028892304fa054499f86b70b4a090430085ed1efe170c76880cd07a2557435f917f0b4a396430083fb06a24c547218b23090e0a3a120c6bf04824c5483a42418d7a1adc35f808d0bca0cbc3a2868b25be07643f589230b4a090428189bd28d60782120c05102a24cfc35f808d04fa248c3f586bd25be07642f2868b065e1adc3a294832b420f2412082a705f2447c8c990e7056e0c9c8dd8cfb18fe4c0452b42f980a2054499f86bf011a09f449187eb0d7a4b7c0ec85e50d160cbc35b8745290656841e48241054e1a048bf81dd03b616942e88491090e1404263854506fe0be415b8d892232448486e91e11fd90be66998a612caa385c80b42a78d7e458a120d5a10d7e169412090b5222e0a9c8b489bd174e2ad4be18e2302422ec2153c1170d7e45fc2d28491090e4574bd99165006e008499889df308e457a120d21119f1071e35780b3128e284c55c8b5b2ada2c62059cae32cc1026e0048bc906260c34673408d8b4a01440a882830136023405985ed0b861af4036933f0d7e071c10a89b320fa1a4c245887d1355085635b86bf2ab9071e35e809b011a014414185a5016617b41208443089213b438589b2816701b435e85e5072e110c1f78457071d023604d8051050601b40a8933f0d7e02cc04694a7042a0f943498491091656841819447038d08560288283011a02cc35e85e50e6e0e3ca53809b02a2351c03686bf0d263e04153408d8d6e1afcaae8693264a0144141809b0166085434986bf00da0234153c0091b0e4c544ef408d811a01b435f83ef08ae3e0210ac1511a8d02ce0a88d470d7a09040a880510506026c2d285ed01664cfc349806d0b861afc7bf836f22fe1b8c35b887d2ae60854a9f828f22da0a9c245848709e2466a059c6b70d7a1afcaae89b281370144141806d02a21adc35e86bf0b4a0bf472c85ed0482556439c92c10b861b3c372869306063dfc17c836f074a026c7c080b322c50e9635f85a5030e026c5ca436f8d7e45fc1e9917485f30be499296ee85f35bd48bf836f30ee636c0f181db091e121c73e893f09160be21b7c66d07f607a498a937d134e24fc4af42fd82a23b7c8c883390d2649c20a8c0510d6e1af435f85a506de1794ba2865f2c7a1d1434983a50506263c0a8948303c64ed434a41518e8e1d040a882fc874b1adc35f86bd074a27ac17e43a58d6e1af435f874125be0764a41436f8d6e1afc2d296a105fa076c30086bd00a24b7cbea828285f339144d3921d22d1014635b86bf0b4a01441b782f92d422ed417e436fa0aa09b48bc433381ae1f7217cc0510bca0ccc17c928d0886013a17cc5e506661afc1b798f905f23bd4110932486df169432f963d20aa1a2416883a485f31afc2f283330d6e007417c8feb00ae09b43ee848086671adc35e86bf0b4a0e3c3a2826d0c6109be23b800883cb01acc01405184c21af435f85a5262a09d4139868300a2601cb5085ed0482556494b85c303ca07740f58e9d06de154c19b871b0d7a1afc7bf84b3066609bc27689b28aa70b4472144b3a2fe15a459183d084df26cc50e84db1ff645848b690e1085a23b2028c2750d0609cc98a86b70d7a1afc2d285e509661c3402881e503d63a7413785530e5a41d48bf8f7f02d23be48b1472d8d7e1c6e3498aae8e1b1694c4f80152f19014635f80508d07022c582957f00764d3cb3686828b1341d42c4867f9ffa068c8b144b38cfe41542594709856e46ea382c0bd0de3185c97394128ddf02f467241df8b52171499281df0ecd06ae06d81aa8d4b02ec45487a72a9205b407246a1850e208c9f54663abc24afa322c5130f9518b605d94be8c5708249718e471cf512c63a68511096118a6054872c810314543848707256619bc040454f8a9e20ba305c20509a65f9a27bc71b0e4618f220dc283283a5fdc3ac43fbacee268c6c58e0a87d33d1c0d48fac85bb285c51d8515147d0b4e18087eb12461d8c96f81f705a61d2c16e83530a2a0e7c9c7947104e62b5c1868c7c873f295418689fe86a72bec1868cec85bb2a941868b8c85a72bf41868cee852b0d44410412b8c0a0d4c825412786a6566a062c5990bbd03063b285eb0d22191418e8ea4811350a410b40838ec607ba027c06d25de013c981806d05064f2c01d80830f924eca041c03b116a) (q (ReplayFast.packedGroup 6 0x16e1d880610506016c77c4383ac8a424c0308ef886df471c7c390eb22c641fc804859f12fe3c948de84852382251421a8b3086d3027400d432f8bb23eba17cc007003508ce3af9672824f0d242ba401ba03247d48ce90ef065e422c91c8369226a006c8fb961f0dfa0b0c8f691ef024e0c948008e312d09006e1b4913521de47d480c805105a247ccabf8f9900363a2c4d480490032431419292710b6e091cacd82db0465006e1b4913505a255fc7cc805123e6197c2d6832f211648e480c803321de46748fa801b22e20be412480c902560c94ac482aa8257024c095957c86d30cbc845901921de467438491f4865f47d487785f3233a00fc98a91f725fe1bf41979341055e0b3c1b7432fa62a47dc01f91f521de17cc8ce901923e60cbc8b88013260e161c4d2913506d249d471d90c505b60c94acd87e90bc24a74461961b255e3e6447f967b0f2d0dbe89a864d2ef10cbe98a91f706022732183c093287e5b0200dc63304ee40648fa919d21de17cc049801b22e20be418391f70c0e230c46485e1212a1e6cacd9135064a38ec845961f022a63d48f691e311fe56bc33484e7022663ec241430780360144348957f00b1006e8ce827f00260c1c8fb8e1f0b5a1afcc5d908f05e20fdc310861f1eae006c9949572860f47d487785f3233a4064319860711861784ace959b226a0c9471d90012116587c8f642f9857e0af48fb931521150b4e518911d18710a3e9ed951d271d064638b9619088a0fe400394092faa0274992828f091a0b3c9f2985331d213f40c88f9707a20fec0f48e530a2a206c376428f813a614c04e93250b5e0b6400394092faa0a0419e87e72d421a5433b42539efe45d47fe88512302124c24290750afe45f2115cad5069a2afa0fac51704a107be5e081211a110666b3a8b2a82b710cca724105ab5e650c15240b380a20e8a046c27f016607bc05981050ec6014404683630bd2248c3f5806130a63b4cb6a84a3093e020c2fa85fd0e22562473f410580a204140ad83a32b5d056e028808d00c2127a082c0b30ec64b7c0ec8edf067902ce13e8051020a38fc2f485eb0d760c8418f808d00c21d8c2e8827306c24c0c24f81c31bf206640ad844325b202ca0ccc4a108ae0fba0adc253116a006400b8015020a17a41b0800b011a08ac1b983c9063e014403087631bf241c40fb85a10726127c42188b9051e191c33283c308f6056c16981f50332066cb9b82f9221e454437e867285f341fc784916702d20022169c45907dd0a3e2f4963d26460be43c681eb2599094e45a8019020a0234030831f064209cc02885eb0946140c71f83010ba20a3c15494cf04a507de83d910f03ed094e19782530192304470b9303182d094e12987df0fc24bc4469830705a633c464891e515fd0c1e6478d2b060e3b0a129c24d04a601c4575822915ad0cbe5348a2b14ce29545208a5f05a608a43f98ec2860f323c1148cee85a71d2c94f92d70c2e321a147c5910ec66084332422b805622d2082c321063e02340288061138609f4190831f011a0144030876306e609fc139810483ef45441619068820b533c251849f2ab218042e880cd0b5222d4c0298070032164c3c6878909d2078c19b931d0ad65a2c96880b399ce32146918a5d181e2074690408d916201441698e3f079216a498282af04e6248cb2393a9267e09fc3b192df03ba07dc27a87eb00c21744b6a832f0bde1644c298ed30bfa0fe4046842108920dfc281848907920e0c3f592ff032202cc082822b060e0a3c85e919d2fea44aa183c9e11f650a3e147838d226a47d437d90ee851f210c42088b9118a561c77f914e8457458c7fe9185230e45f48b880350dfa192c3bb410582da458c8c2918722e21bf44a640b3845602cc4fb828e811b0fe42c8804f240a103c0c8808d0a060c1cc19990525a221dc0828052860f002462b8a952b6e01c430e80bb1bd64e846f6408d91fe002410b8c57152a01c404642d3916209fc0f7c5a900a25564041408d87d23e1a030d28d00c2023404e9325008609fc028835d05b209cc1d19853267e159c33b408d813a02320f0d6af182d071e9348fa8811b4c9413f835d04e601443b192df03ba07dc49187eb0a060184946827d0ba2088424283a330a619f42c0933f0ace11dc16981c71fa10186249809d29464a343b185a712464b7c13f81db03ba0144139835d0746614c0f7933f0e2655640308307059e2ecc24683971f2e02340f043078082089217ecbaf05a6090c7d88f871f663d547a3961f1f510b4e85e8fd521aa4174866961f21ad0a9e3028e66848301c4064422b95722d6c5ab8e2b15cd08560eb87f911dd05463028511277902362c5841509f1014602886bf0455014635f85d100a20544046827d0fd6090410a82a715a22c247e68a1116ae2b94182861906a616ec34692f116b2233c3a592d6854f0854120808d0d7e1fac0a882a7061a0c4cb0242a78d7e1fac3498306842b1afc35b955d0ba2169402886bf011a09f43f586bd25be07dc0ee82a7042a1ce42f685c303b63b4417e824102a21a4c16942fd81920a5cbf394a1036d085615382410d7a023435f92df03ba07640fb87eb00a2248c13e81510d6e19b42e882150d260cbc3a2948305f20b4c064836f02da0bf2169c30d06260b4c678436f836e597cb3088d905ba1a940cf8bfc85fb) (ReplayFast.packedGroup 6 0xa04210806b00a611dc550914b136e1c72029c497059e124c7cb403180225f541e4838b01560efc47f909925a2172c0189315320a0f0c02982b92d8d06d601f81b5026264a42c28224878700fcb2381070f550efe0088457079203641f49315077e0f4480490431e8e256c82243bf88ae0f2406c90eb220a3f9488388e3006a1bf44238843205a1e7445c857d015e066cb2390df057219d2055c01108ae09d413e94090792036408b80370b8e02acc968417108e1e7422c841f325a210446288470f3a00dc06c83c32ba217ccc7792af0de620ac82291af05a20cda055c38b00220f2406c909925a211a4055904307e2014482282c3077e40f21f8c01107164b4406c83f12082173c40282472bb502ae01b8457079203640d1809301561e747804469a20a10cc7f2441788ae0f2406c8417325a004c423879d083e004401b8457079264b4423879d08b2210446281170b8e09f406c83c32ba217ccc7792af0de641144cd805128c5116606c90432ba2441222bc38b25fe16842ce80512499105e00683c901b264b4423879d082e107e87599311fc9105e00683c9325a210446288470f3a00dc00880d90786574482181df0be64104957841580a241121f4c011079203648518fcf20c21ccc7aa43d1806a5a6a1e1c037325a211c3ce95d120110ee6049815a87633a645e543a5a15204421c7cb650242302a1c1cc8115ba04845bd41ef83de2c9a1b7c41708321614abd41f5869e07d21b4c52727e50d9e74d834310b90c9e26d9839155214245ba42fd9b5636ba16cc0090242085a16bd5ef0d560144aad42c9850200246248cb51b22373430c8e14853b1814128429380e618aa056c0ad0035040683180071f0e040445891bf22c605b456a4101892e16bc98386c881fb03f400d8101092e094e08a88b7238d040608091c481fb124c00d40f98036003407e849301f2231c24980f90203125c08a40fd892603e424b8115238d03e6249809d092e010438b80f9237e03f436440f9892e0274364849701f2492c04e9187248a1c5c9468fb302da4c9424b813b208a06a455d40f9892e1c5c04e80f90202433c8bf9243057e167c24692352fa223743fe8e0322920b3c60d41018082125c04e871704a603f607e810084a7125c36441158cae12fa080cc7918a6134c56a40fda43e3a3a07cc09d092e1b2476998531dd209dc3af8ec481bb0c8cbea82fe80c334d457f400d801a018400d40ad89261c5a030c09d264a018403cc2d70d9101860309325059e0abc946805100f23ec47b48f871f663dcc2f982c880f304540289325059e0d740568079238a44ac8e391ab0b3e0df402580dd11ca03da06ed009005a43ac0499325059e44ac97a8779020212348de407980a24c94167811506ba4bd403c9107208a485c92891512b3a024c016837d00961fbc3bc8101091a48f203cc051022a4c9415782cf06ba02b4121829d30a6171449485a71c36094c97a85d105b23c7c88290432486453c90a8327012600b40b6837d00960bf484a901f0f0e1fbc3f680790ef2200c06d80dd01f203f414981d70612236431c8d7485b30144c2982cf055e169c16c82c905fb17bc2cb86a71ce10b660298397030d0b262cf86fd0c9a19d446e88e1212a23147f291f10926440214ed0d521ae42bcbbe90b284a70d7499282cf251a169c02083c9212e586477485ed2ab204ec09a91771cca38cc20f4115a64a0b3c157928d00a218cc08a8253230a438c8b191870592446a129c253053a090c7d88f691f660b247b9429da1aa435c85782c92165094e7c38243217904563218277264a0b3c028936d267d02b6946918521c6458c8c3911b22fe094c37d405b9f62430c7c3400d8036016c99285af00860274003800d0762014416c82fd0cd2044c82a8e06801b0274003800d00a20454056925e822b3d54850824920e902b6003809d001a0144092932505a20abc1308477015a077c08a81a3038e19fa0efcffd04923d1a092c29d21c5045601985f32d82427c3f780530f620492056d14d2082440c8e1900b07710036139827504ee001c130838f015a0d74a98800d214a3ecc9229107238e411490b9251005e17cc0d1909f086a15fc1b4400d813a001c4948477079217141ae8ce303be4c9416c82af001a428c83a9091213a41fc37e8b4f1d36129c14c83832135003623b800d22fe490c8df903d0dfa04545958b5b169228541b38704801b11dc006836f0dfa1bfc5ad8575169228544728e17111100367d89105229647148219215005e087437f8093009649240068485247502b61c7809d000e02b4926438f813a001c2e880ad230a09247d84369a47a1214925405b85f2006c1b4805b0d264c9214ed10304923da20e3cf870492470a02dd32505b2071c8e2918521463ec412481670486493486a933f03be0a6402d41c7815a071c99f82fd090a11dc0e08945154e2a8c38b8abb045239520e3c0ad264a0b642d78043053a0e3c1d286b51d6e07ac93f82fd2c8a176c20a963d2c3102b60e383c30b3209248b1907521c6461c5d78ffd0cfe00bc37e8ee110a202b21e1d0a12386440c9279041005e068cb0f859f0dfa40dc77041c79f5e3d547c38f691f66071c7a385990066068c37e8ee1086a12147d643b1a1a65fb47b082451f5d0e9634a838fa64a0b6414c81df10920dbc23b8383175e)))) (q (q (ReplayFast.packedGroup 6 0x40bc07b8335009a26a42c285910bf63f541b093d51e8e0b6c3bf40f780920c9482185f3000a015c820859d084203dc822850b255d03de002838b0892108482180572082167407c8e1f262a3d1cb848fcf129a121c81d938306a22682078d04300ae4104002835f264e1bf43f79045108a387c47a8f46809b59040088013066a26a41b7841d1f723a14931960f259e1cdc02682828093001402b90410b3a03e41c580f1208a387c98a80492e123f3c7fa80f5056e4d72078d0430be60874009800500ae41042ce837b134a3fd44d492bb1c763f5481d8fcf0b6e192c96d8fe080af00141c58057002622c445a86bf00163f3c00b8019208a03c48048fe5134a1bf42f98ff50c1a0aa4152842125b21644b1540f180ae1afc82288b11f9e03c4161900881e30b6c002805711623f3c35f9045116a006400980f92bea3fd407b857d0c8e0aac192800500ae22c47e786bf208a16a41b08f47002222d4015838b25fe004c07c899d13fe24dc9ae9385107a003c07980f103f61784394825f1fc903de00280570d7e41142d483611e8e004445a802b00262674970405782d6171402b81b72841015e7a38051208a06d481d8ffd01ee3f3c16080050b4605ac2e285a901f20e2c02b81b7267e4ed42e7858d2052165ca5083cf0bde410c80493850dfa18344a2842125b2139c91041b79ffa03dc7e78051208a0b040b5800504ee410c80489290dfa0f249bb416b882a00147fe80f71f9e3f5416081b71e8e07cc8149009207a0f2c0b59376836f00147fe8791207906d67fe80f71f9e00142d18f2481ef3ff481e80f7262a411207bc1b51e8e00142d19599108622e49bc80f7059e3fd20dac005262a4f2c0f99045055e0b3c814903d1fea0f2c4e897f505b64ecc7ea40f981f240f20b5c6fd208503e607c904502d63ff470f8f4702d259c47e7416b81f241140b593151f9d03e607c8ffd02da3d1c0b58fcf160a3f547fe800500aa40a480483cb057e5fd47fa82cf26f2273207cc0050cda0e2c82180f9036a3d1c03881691f9e22c41fb80112a3612ac80486fd07cd06d6002838b246e004c9e5924081f300141c5801301f23d1c9e5924681f3410c00281692b320f647e78843107e22c445c88bd208206dc9544005a086406407c9045207a06d47fe80051f9e0b040038f4702d2167c792903b090a40fc37f9008836f1bf480440f9836a001480c8007001a1a3a002d019092e03f480c80f9001a410c804903d208a167c0db8ffd057e001c7a3816d048619d447388df063222f418b82db000a41041fa881724f23f52002d009208a06dc7fe800d057e40f480c80071e8e03f407c90430b3e090c33a88e50f1e237443992992876001423881de8487192c0efc48d207506deb519018836b027480c41a9871600320cac1a90a5e06340da94812d5611d40ed8735032a5154739953e836b4ff495c838b001a0a5a0d4c52f08064c641458441091a1a120c8c18d2092363c0ed945482cb02a4a5b41378176146c39087fb05be16ea098c1fb040e2eda096ca6914ca141c531412586a211ca075c38b01f10376a7e8c1681b3008c00b8e06815b050c0a28778815729dc5198315140d01b60be81d6807b037c0e78be0806300f412d40118502004401880632faa09f413a806d015a036406e8929300a601c34a85c3318a5bd414080c90a06018c02885d12faa03ac00d92ff01560f640db87cf189e30046328c43079e0b9448440eb9dd21a541c580f906ba11dcc3b866081bb00c4031828101b202b4281801100da09f418096f50826600a06cc281002200c4031806d00a209f4006838b12526014c0392ff0b82170c06c8013116a22c406e86ad00321e3206cc00d0716018cbea869501560f3cb778243219102ae1c580d9268660cc05540ad80da1744018827504fa0044056800d071623fc22482c900ee0022056c0110062018c036805104fa02b41c580f9206650140c840ad91fe00c4031806d00a2174413a827d00220a04c0287170892170c1648c5f04a63e92036c06d00f702743f3406d8062036400d845700da01ec84c900907a243aa03dc0d90062018c00d806d04ea09f4a048011050201ec210990311fe4b6407580ad08660494b2385cb22962d9c5be8aad176e2f3c92d861902ca4f42092c337175a5a9c5f140ebafaa50240da85c6815b00c4031827d281200440569843267a46ca056c063048e077c402801313522eb203dc0d900c6006c22b806d0fae5f54a048391108e21043ce88c508b202b403d8fe50be663bc95786f3208a4c542e391b3127e004c0ef407b80c603641e880af00f604940cd81a30352004c830910107862eb2056d04107a2440a036c01b00c60f6cb89970907724932029c1a31f0d00c60368f47002200c407c8f55006609f4029800d00360364b0c93251ed23e1c2e390151f62230419291ae80db00c417c405380620044c91801a806300c4029806d002248dc36440ab9ffa0f4487140538062004491b80eb04fa01b41c5812d160a0154b5b931503c60f3417b93430b1100c60188fb30b460e2c06c8f47006a016c7b48fb125a25262018d3151eaa3d1c7c38f69026e3ec2008c01104fa5f54a04803100360034992813100a64c5405680fd059e43a408040538062006c008809d00a60e5c137405380225f54a04803100364c94098809d001a) (q (ReplayFast.packedGroup 6 0xf2e0088a8a8787004454343bf8022291a1dcc01115190e460088a8886f7004454d436f80222a0a1b5c01114cd0d860088a3a86bf00444fd43458022292a19cc01113f90cd60088a5c864f004450d43258022284218cc01114190be60088a0085ef004451f42e58022287a16fc01114490b4600889f8859f004451042c9802229aa15fc011153d0af60088a50856f004454c42ad80222812155c01114f90aa60088a80854b004453c42a180222a12145c01115390a060088a6284ff004451c427d8022283a13ac01114fd09be04e83f684b70c9c63a8aa918e1094e1d7953e84831b1c11dc0510d95084e550853900b901b61ab806c81f703ec4ae41df859e4de20dac37b272a238a024c38b0091067624b97ea82d702d40e895ec8263082409893fd1b3103ee0288af481c708ec5e780fb1afe038c6f483490369038e1208d1701c6613a07dc2411a2e0674190819d04e632ec1208d1713ae356c07182531bd213ac1ad816b1bc208ec5e7817f03be37940ff819d04262a3c59b80bb028e15243df80fb10f1094e34b8d3084830674120823b179e038cc898de906a206d659b816b03be08ecc1a819d01c606d413e8a8e848306746bf8241050a0a1c9d48d5a848305ac0ef823b179e35fc1a28de11bca4b1441287c50a4a2cda11dc19d01c608eca458d7e8477038c0e0823b0276345c1a398511bd108ee09d8d1702d637840ef8de5047637342828325055e067410780e3293a6344a868d5a8477067410780e303be37940b58de12e6e4cec13e8b37027635fc5478d170a8637a42838347036b4ee41208f8c833b094c6cd81df1bca05ac6f08de90a0e06745e78195047637320cecde9036a077c6f2819d1b365c04003971b1b9906d66cd80e3069a06d20cecd9b01c6077c6f2816b1bc206746e68505120251741298de916360d3468b813b21ea2cda129c1df002206746f2816b1bc237342828a8f01c661445e780a9207d06760ef8de502d637840ce8de90a0e366c11d945d069a5ef468b423b82d637846f48d9b01c62f3c40d81f387f211120cec1df1bca366c0b59851179e60d480a8d1706965172071c01102d637840ce8de90da6077c6f2874d0a062a3c10480e31b9a07ccc8a952f1ba60fe422f8cbb017612c4213823a83e705ac6f081df1bca0824aa888a72506073c0f980e481c7077c6f2819d0a0614fc0718d9b16365172071c19d1bd22a3c210853f01c62f3a07dc1df1bca05ac6f084cf0cf2376c44e8d1681c705ac6f0817f03be379410489d913b6554445088a7115a222c94182732f96032465d800d06b602ec28f80e301ca011c07d80a1014a4f3c9aa419d833a15045e7853d1b9a090e05480028477003406441f384822cda0efc16b1bc24ff45e798730a0614cc29a8dcd1bd206549818d9a832b07f4012881b069e10b4a34416b832a08ec0ca93fd166e07cc6e6819d179e077c054816b1b3507ce0ca81f3047762346f441f3833a077c6cd874f032a4c3c6e980bd166e27d406441dfaf7206560ca8de50aa237a40f9819d1b9a108c0ef8bce832b37940ca8d9b03e615446f48527047639ac5e7423b8a2a47020f9c1951b3607cc6f4852904671b8c3ec41f383be2f3c1a496411afd077e0ca8d9b036f14ac813419586ca06542a88de916360d3429581b5af7e345a0cac19d1bca08243aa8785106e22a4bef85511bd2548cb808bcf032a37320cec011151d05ae5e782030e9e1bcc1b28b1b0f0a20dc0088a8f12723734a1a816b017a374a0b5c2030e9e1bcc1b28b1b0f0a20dc3e28bcf1aae4c3c6f285150362149c9fa8d7e824f100c40d8c70822b0cf419b82d11c9d04060a3869d092a195417440fd8c9e194c24a40f9812610cc2d0819d29c503de0b4907e81e3313c61c908523665172045d3cb00a901fe10494c3257d015602a800707d901661568362806f44bc01b40578022022a026c1150e1d012607e8100801f012402c800f00923ccc026957f23610136024800f0d210126024800f249a000c04e801b006a09dc319804d0476435492185b707ae4a6a026c0030092003c8828093238a423c02b935904fe493404e801b08ae004c3198fb107b60134a71807f0336435449a89a9067101360078049249a027400d8fb107b64714847805726b209fc009842125b203c41128585009a0fdcab940f1813a4b64210800f002e08ca02bc00f0092493404e801b08ae000c98a8e1f2296428c7d8910507b6024ca7188ff090e48ec7bd92428093003c04e801b08ae000c01a8277050218cc2198049262a3a2c70f827f002a015c04992930be623247ae879b2b5663d4bf540578036004c88197131ed243ac03f90af1352414c20d84308093000c04e801b0866003c22b80350c6609fc08690652e26441c87583911ff24a2a01bca3128ba28ea007c59500b2014431980030016027400d8433116a00ac458900f20c2441c1b590ea800b01441f640038092410c7f285f3201200447fe800501ee003c7e79315208a269437e82bf0aea3fd446e88e51c7617844228325000624da007c01101ee40247f290431ffa001402b90410b3a03e408b8037057a03c41c9938326ba4e1441e88432076003c2f088b9090e412c093904481ef015c002838b07925c244b683cc81e300141c5903f11fe112415040498026015c82080051fca4024024832501e2) (ReplayFast.packedGroup 6 0x4ff468480df05de12c4577803d001e342c0f9986d03223414b8884cf19fe2824121c3f928d507ce9fe8d0901be12c401e800f1a1607cc14740df807a112c007853f0a56021201ecd03001e00f4c398243243e00f206ec5b329dd00f626085851a1200f40078d0b0c5e035c06f8b9115de0374c449531263e632c22f8d050742101c2028149099e5bfc452888109721194099853f29ba127206ecd0101ba16146848511001e342c30283a50cda12c49de859b0ba2580c4539283114a22043dc95470c2a184c3928aef0ea200f44c88993181601c494494c10146029c0e880b905aa3414364981f06450b5626781712cb612ea06fc00f01be54c201eccff001e342c01e85d9181500f62588cff15de01cc0078d0b05de34343a5838f10ae235496b8c8105aa34242698293289a0e2431c83e3007a02dc30186050336042a16ac4b100e60b521c7c4b119fe01cc0078d0b05de34343a588a72de6342416ad21f1a02003c68584b105de34343028aed27fa2e42121c521311a340425882d504862e4216acd011a16341c68686d309620b5426f8c81010a34046858d0d0c0a12c47428c0b15de2c142f142d5a7fa3422042cd010962342c6838d031cea219c467808513aa3432042c4b11a0e342c6808d031cea219c4508ead1a1221c43d4853b010a2e420f7c0bd05a9057e05e926a81bf12c468581ef015234041d08d090ea216140af8d03017a185cb5d85150a12037a0afc15f19fe1ef46848d0b02be33fc1d78d050ea226444c98d0d2a46229c46a81b5071e133c577438f82be33fc1d78d050742342468585852992052457741b58e4a1a7c34d863b0c7a16642ff81b5001a53ba0f7c19b1a12342c3a884b105de343428a9287071e17ba0afcd091a160e846058e2715dd03761778d0c807b09dc5c881f11a1600f40af81cf03aa07bc06e415f8ea2548cb5680df9a1a1544683403d85de342c3a884b10ab22bbc0f88d0d0a2a51cc06f815f034600f4679438f95de12c4038838e83df12c405e8d0303a2229c9418d0b0ea22bbc0f7995928b23414c3f8cfe83df342c258855925ca038468081a303de0e0e180917682bf229c94188a106ae05f42588aef0a92057407240dd9a161d442588aef070602ec0af816902ba15942e388ac807b12c468685151a164e3c45192eb0e9a116c01e816700e2037222dc4b11a1a1454685938f1142219cbb480a91a0212ac683845b245d12ae258852727ea4fcca1c8d0288b7342c68684b10a2a4e3c450888b0232047cbb48d07280612c49c788a7250626441c7807129824afc32041efaed207bc57784b113262644686811f023206c46798515271e228c46688a111161d3408b96411a0e2da436984650e0e19b4992849e836314549c788a3119a4bac450881f115a1d341ab852d2aaa05f40d886d5104e0284383864d0eea171c2a480b9060d0bbe34588690026418c17742ff80e20cd2177c68b09561b7c37082ef2a36614c04683230dca5e8c22d8757013a0bfcada860885ff24a417f81eb0b49188618889008c3f52fc064461d933e158a306c7431d9517ae1a3875c8a1b4204243419580d6612a0b2c50d032902160fd8164807300e404242b18bd60ac2098c207026113060078282803f1cf400f42898ab20a2210fc21f0981060634e818082ab00cc0aa41bd806606f2303c6b31c6507e60fc96e888131024152417780e605da300c605248517ee3028b2885c71c7c00442e1933e4e3a10ac35b05c20b8c10a45f58ef624ca041c693010508de11b828287130e24aa445efa542073c3e5447f83d611fa200c06301921e14a2e97df106e20d428187a710de23542f7861713e21004b2f85870ba20f741e78397088e4f7c1f945ef80d62ac45b58c551596133c0c88c6088035174035850330c2552c9ed89f1005a0fe42008c5328d6317a200c0950a0e147420045ed801e16922edc08d0505171e1ad80bb0a3d170602884a28b5f2ce4629807107ad00460089370806f004401b412d802204b2055c011015516b600886ee85a7004416940cd802203321cfc011073d0216008808485bb004416e45a98022232a144c011051107c600881f086db00441b645a580224a5a022c0110089168e00890fa8b3f0044a54459d80224d822cac0112329164e0088d548b230044b72458d802222ca2c5c0110f05162600896b08b0f0044b92458580222f9a2c0c0112d0d15fe00886ae8afb0044899457580223a7a2b5c01121f915a600890868acf00448724553802244ba2a1c01121d904a600881288a83004447e453980222982294c011269d14960088eb08a3700444a1450b80222502280c0112e150a0e008828289f3004448844f58022243a10cc011043113c60088a1289db004448344eb80222412274c0111229139e00889128993004448644c78022242a25fc01114ad12ce0088a688963004452c44ad80222952250c01114c9125e00889fe891f004451b4487802228a2241c011146912060088a2a88e7004451644718022285a234c011146111660088a72888b00445364441802229ba218c011145d108e0088a02883f0044526441d8022286220dc0111485105e0088a40882b00445294413802229221fac01114890fc60088a4e87d3004450543e7802229ea1edc01114290f660088a7687af004454843cf802228ca1e6c011140d))) (q (ReplayFast.packedGroup 6 0x8da200c00f0801038e00780e28023003c008404f801e013a064c00f019116a600785a88d1b003c38e435d801e0d721b6c00f06d91a2e00798048d0b003c494459f801e167a341c00f0e291a060078ee88b3b003c2ce467f801e2e7233ec00f2e85161e00785868cef003cb404675801e34ca339c00f2ec9199600799348cc3003c8f5465d801e601a278c00f09e119560078b9e88b3003c22c4653801e2c62327c00f196119360078c8e8c8f003c5734643801e36c2320c00f168d18ce0078cca8c63003c5f5462b801e33421bdc00f06f50dbe007836e86d7003c1b542df801e0b7a313c00f178518260078afc8bf7003c6a845f1801e34f22f3c00f1b85178e0078b4c8bc3003c58545db801e2ae22d8c00f1b7d0b2600782c8857f003c15f42bd801e0af215bc00f056d16960078d628b2f003c6a0458f801e336a2c2c00f1711157e0078ba88a9b003c5a9454b801e279a29dc00f13d114de0078c9c8a6b003c4a4452d801e35a2289c00f1389142e0078b2889bf003c6dc44bb801e331a25cc00f1a4512c60078df28957003c5ad4491801e371a22dc00f1c2111460078e0c889b003c709443f801e3812216c00f1ad910260078cde8517003c14543c7801e34e21e0c00f19ad0b06c8285cb058260ca1c7c00f0bb50dde00785fb16550d0610c844c85ff46a436442398442088c11c859682bf096c0af42d598862b140bb846885630bfc60741e583ca3122152c46900ee0ab213bc51308a106d605c80e482bf3614b86413f95fe12cc0388c1a81bf0f1c93c40d1885a5992003c599000e3e1c242917f092612448b2907522de639c1e040b38d561d8c05986ca819701c4189812101960344100807105de35940a3816f0f6a4bc440580de827b048406040df8b0609cc66440c1818241fa068c19b040202141a5833f0a1607449f340cb86a20abc0cd8071052a030609f8f86810b0024065988d027a032c06f8217054a02146cf8c3b00e2080495f82771b520a940428d9f017a03446d08149187601c410080cb13621e8c3cf87a70f72203c43388d913ca07e408c803d01821e646d38b5502be352430b93db311e174c2ea83590d460404a8285f113e657da042c00f010a032c15280d11b4230ec13b93fd042e61cc0a48071040255a41fc80df036a14846d48da302fe500c44788950f72171c0fc8ca9007a0a0e3cc920a84ef0a9461d820101a236846c8827b1b3e0bbc0078da716aa61c46548277281e3a1213bc2a501a236846c8827b1b3e08040078da718760bbc5aa98712a6232a20dac5352be103460da8057054a364461d8075027a03441778f8706825c544cd41b581a2032c7ed84652a260e842ab8d9f027a085c1528291311a368c6d497cb112221b497e8da729a209dc24296b931f504f69fe80ca81a3352406582a518760a446d18009081253141008147027a03441418ca905621e7c16a8da91b4606d410b42d58a6e0702158c009187653141528d49028e032c14884090402368c1418ca9054a482c95f8d9e85070d6405d93fd042e05fc2a5854d0fee203c2c142798f461e7c40792f10b0506d60bf8d4906b20a944458549280602f41fc92091b3d03460a382a504020d6408b816f0f6a4bc4405858301a232a209ed88d019503461528201022e05bc3da888b01960a446d18da9036a00f409d813d026a085c5cd80d302fe278cbe594030a9235c423283f9017a652c0688d9e836b1edc97580cb0522368c33c837682af0e8444b40cb8196102461d82a51b4a08240ab8d9f257e4a0c45381b530220a0c6d394f9033e00341d085d104f10a0e15286a9041224acc4282b10d2636a4191955129d6368a0dac2a51b4a0824b7c855f1b52140caf84157854a36941e48409001208244d789b1001e369c3a8815707420ebc6d0981102926564a6496ff060213cc45389b7250623546d481b501c1055e6d282a50012003c6d3810f19520f242048209135e26c40ab96ff0712229445381d1017202dc3dc928302ea05c4070830109e6061c141804f1c310a0e0198fbf1f36238c2d0883d29c604643b44157854a003c6d38409302261dc354981f31b6055c232953f1b460e647428da9313e6132065c409187600241528da50412364426982ef1b521d34065968d114e367c94180e5017632a413b8d911b4a369c6fd9530812f186405d835b04125bfc1c48807321617d445088ad00ca01a4978931b0b7617cc04980ad012e05ecb6e40ad8bba1524b0d80ad0fb505ee05d817a83f7057409081bd0a9105ee0be817b0f59043e13084c080fb17cc049802d00fa163c3c3878b0bc222bc9ec810f209507ce06984c082bf057c1778b5482bf00240af82a5081261f46d3415f935a0adc2d880c881bf13cc34985e6810b18bc141403d82be140c25880df172200f4225800f1a1602f40f98d01010a02a42908d090ea21f2a0f9c15f0a0612c406f8b9103f600f40078d0b017a14cc68487510ac6229c9418aef2982302a0afd87303e6057caf88d0c851f090c147415f82be61cc0f983971a12037c5c8803d0962003c6858515051e0fe421f41f39a1212c406f8b9103f6003c685803d0c2e02f467f82ef1a1a1454bd48e1707aa4e820afc4b101be2e440fd803d001e342c68080a905de057c68640df801e342c1778d0d01be4ff468481f31a021814288924883e7) (q (ReplayFast.packedGroup 6 0x11601d803904e600f4105985109660dac1a186d503060cd4b69939d0a720644096403b808a1304177803b15fe018405d836b0072306c09f91e503720e2467885d10ec60c7c27d4061807601141778c90807700e4030804502562ddca9188a725061d8c5f8820915ae01c4a6092bf03a2321c0af971906020c3401d8c7c82bf134c2678c83191215bcc44412b8ec601140308bf100720dac3a8892315ae023418081b700e26564645839919121194354988b262a4bea030c03904120dac3a886190176551c030812b12c625846078abf0a7e070489c8097099e49bc0c48c0d18260edcc3b412b80c200e4104836b0de61d44a38955100720dac104875128e24e3cc6881b719d6479457c4061825602ec1b58619007208243a88b5f30e201845c987f911b216ec96a863d048e09145c6831f0d6904ae01c820906d6186405d835b0ea21454a9180552602595ccad88a1115a51c405280a10bfe4bc44b1896102f616ec0568abe823f047c08c8fd680c30dac01c88a910de4e3ca91850302560184bad404584e60112095c5031a7e08cc559406180c251ac5c9406187f2100c2374045807a01140cd82ef02be04ac01c850906d650a469d819b1a7e1d449fc8d2d017a27d457f404585de00f41b5812b00721d4402281b10a0e306c0308cfd312a20dc45483d31a5a12841a941b1825600f41b58039182a018467e9895106e0f4c694862f2b1e38a42678d13311234ba030c31515f1011601e812b00c2057c69f8039154a011418a807f27f22e5a030c03d06d604ac01c82090ea206c40da8cfd312a20cc3dc82b12aae07440308aff0a220022030c5030072133c0b781172b22412468e851100c10ac609f8511056200220dac039007a13cc288806b062a2bfa0d8d641007a06440da81b118120c5436c41b1807a06440da836b00720824bef93ef112620dc90e886f036106d61b5803919fa625441b889310de06c40668af1279234420d8c12b0a060dac01c93f928d60fe49ed85aa82bf00e430f8c1a825700e41b58273007a4e6c9c788ad10720bbc67e8301025659040b0953702be245c18d4161a66a0144c29412b807a0dac60489170db1047e9c788a325d608240d8811f0709022e98b88a125e222b430c93bf2cc21d44980965728e24c6c2dd802d02560ca419585c70116058418b92952c35019e03381b4870702a4322436b870600f41b58665017609cc326466580720bbc2cb874d0c120dac104800f2506229cb7c85632aa2548c33a8503078e101c32a45f1828e09e21c1c60900720e0c33a90a701910e0e1b280390706154482494eb0b2e078c0ed8665131a44a432a438380720d941e38383097214142f84383878e0d9401c86af0caa50a42848597070619fa357c3c706ca00e4c2885970a0e17c633f8315019112862d78060880f1aa4937952884bf3b1c12f41bb894206ea202c45f001a0fe42038405071654bc281939089f72d2c03044a189f6123422343d380721d4410488a90f4e21bc2b28563257e4bf49ed85031eb60f4c1fc946b1a2511be193865527b62e5a1a9c16b25c62bfa01cc35300720c043578afa86a700e41808c1701660d4a01dc6ab0d6100e62f884a1182e00ec01c800d0d6e115c01e846f0942305c01d96af1f6111be57d875300e211bc4fa90791f0e02dc0d1843302151ade2f884a115f609cc35b41e18c32227c48482470b7500ee01c85f10942305c01d8afb03c21ade64691e5063e33b20f0c2730077043401cc0391efe0784250403980761adc01c8afb12461aba35bc21522fe41d47bf816915f51abe357803c8d6b00ec7bf46af8942305c95380710d4b08547bf4583b11a4c0cc3993fd243e12cc01e8521064e160c19a45afb112621c2b7c56f28c9160e0b282808a9f074c40d4529819a11b61a885a287af4ff475442158076015a09bc1170381022e30c80bb06b6085409b40558c324d8a01dc03b00a2015201dc03b0a522c14045833f80261b24397808d0b39073659c81cd0d4a05ac6f381cd06021faa11dc54f27dd07362d7823b08da0c7468c816b1bce1d841eb80e30482367467e88370f8a4b0cc398bd1127e140c19f81cd2a4911b61eb80e30482367467e88370f4e08042d792bf1baa314c41792f11066203c6ae81470b06482c65e424182d64c0c6f3423b80ae16bc7bf416b8b5e2ce4071875107ae1abcb4683891baa0744a2b83d7017632f431783010412038cb7f88a5110211b43b1823b1bba090434c816a84771aa411d46af88da1d8c59c8d8b0d521abc359c3010d63023436546af80ae3dfc59c8c5301c60f5c236831f1aba479452d423b84765b52236c46d0d4b246c629446d834a36720d5c7c502fa06ac03641a59672015c2d781a51efd01f621092aa808f1d44b5688a711aa4a0c450881f25e222b40bf850904120d6c30c91410176171c477931b132a595ca3895792caa011c2db8093014a1664056807c873b1c8c27b846d0c750696352815301c61d441eb82010602240496390792aae01fc281883303a202ec6ea87b9197a05bc08b81a517a25644c3b90490d620ef46f185051b9e0e742518447080a53721cec62f073a3aba352c0e30ea20c046ee85af32b11a5e3a884608d23080c1b888330f72579caab468f81921d2c26093f908be31041fc8a968c3f302ca148b5e801f003c30f4237801e) (ReplayFast.packedGroup 6 0xfa4063948d29220264b20948708461b442b68651107503f6278855107b60004168857f01fa0456a9188a3119a4bac450881f0a2a1b541a487c12aaa0e1499784ef00710336066855107b503f6b208422819b0334192852109e203f4302800105a2145c92440fd819a0c9448e8008819b0004168942904e60ab2000c4f1000204ac08a93fd019a164cc2883db01fa00e4156834d064a590421186d5030600249fc83e90c2e14bc3a893e32fbe20dc417886f0ada0644a35831907f26472095c115000261441ed80fd00720334156834d27fa164c19284f1067218649f19547106e14ac004886f01da51acb8e83e8819b0004c2883db09e24ff4192875104e639acc68833900120d7c17c86190c0a2c0ca4b40018256045427880010c0a01869ad800880034ff4192827d0a0e1b4c27880cd0cda05ec3b18061311600042e896fc80c309f4066866d022a1b4c9fe83250a0e05ec1d182f906b21d8c278875106321a8c0c480610a7e0e5c24c40618da64ff4192850702f6033433680fd00720e8c17c876309e21d4400485eb0846062c046951b06be0cec75a806083131844362417ba7fa0c9407e8039055a164c1a6941e8003045407e803904fa0334338866f27fa0c9428383c909d613b427884a509ae220c443876b2996210c0c4817b089621841d786ad036224dc0008035075240aa0d8c66d036212142449137057642320d8d0ab091a480a0c4c3c9084214fc1cb838d240505ee1f493fd064a09f42788751070e0022066d3fd064a141c066853f249103369fe83250a0e1b4c08881c509e21d4438188f7105a4eac23288a90aba164c0e588f1022a0024a0583e910c20c6425480cc82af186419c4115822a04aec2883da822b04ac46c886f1152055c0e48115041e4ff41e684f1064a1d440bd971f0aba0024281850704fa06340c8831927a60fa420181ba82f704543b188d1119a055c0e293fd079a13c419287510ab6133418c817b00121814924852b04fa1b4c381866d011a622a0bdc8cf103e236441680fd007214fc0c8827d275611947ed82f90662522c2114157a7fa0f3419284f102ae133418c812b11b222a4aa8960304fa06440044157a7fa0c94b7c88a711aa04ae08a83cd27fa0c94278827306be4edc19c4115855a61441ed93fd079a0c9407e8039069a5f7cb80945d099a00242838319032209f207ed7bd007b00f49c583da807b624401e40cd892a1864139833880c3083c27882730ae20ce405a9496807b00249fe83250a2213c430282ad007a228c466934b084604ec349836305320be4480830906bd01160c58114807b13c419285932c0500ee0648bf5296630ba01cc039008a00f201cc0390076487c066403b82561d4c03080fd00760d9401c988d30ca245c6c2412d80c6055a066c8370f4e0d9401c988d007604ac03080fd019a04b44cd8d8500e20c5435a92e5021a2e843028fb0825b20dc030803b007262340968ba11a4a15dcb13412d80721d84030812b0076081c09682170c0a4f34128412d80721d8441888cd106e20b4417812b0ea601841aa944f132e26640968d1f0da6143c1f595212f964acc1dd864b2bd24f5ca6588dc825b188c01c412b8076018401c988d0b2e19541a7812d106e04ac3e284b90a2e55ac0bf8623078d04b601c988d0b2e00ec32a834f0e9e6194030412b819a00e401d8655311a165c095891d078d04ae41b882d03a6500a07ec039311a2bfc30480390ec200ec0308aa5289e0b8a066c0fd025a04ac066806100762d7ca278c0e827f02f430b8753040e0d5441b882f106a1e9c43788d5257e1154c4780650b6a180c2ff94ef0bbe1b4445d84950ed61a6c1d6412d819a00e4c468c1a82570324066c061040e00e4c4680fd019a165c25c874f0c120c544fa81cf0c524ff432a40cd80c200e4c46812b19fa20d446a80cd20f204fc054803b025a2e8209fc0cd00c204ac67e88370f4e20bc978883511aa078407e8365190a00241b68d0f0cb218d2096c061289e1814bd78b9282570c0401c836505ae2bda07ed21f007101862c18038808b4c0c01c403ba7fa00e607e803b027e0c9c1b5803930a2011425984170c32551c19a8061025a39ac0c8803d0a725f7c380880680c3018407ec03b0072081424b40618076120401c836b262e22844458061007604fc1938045082e1864c2884b32a8e02bc3c993bf0bfe180c19a966106b613e427a87510ba61304457812b1cd603f425f9727050104fe030803b06d600e40ff813f007a09cc20b84810c320bbc25985152a46551c9df96631142180c2e885d925e26444256822904ca057e1e8800c827f00ec01c942905de12ca030c0390076018419381ff09f213d41b5875105de12cc28a95230986229445088a7101e4bc446a8497027e00f41398417011a12041ad861925ae4efc2cc85d30bfe6444256839f020208a496a87d304ca02fc3f8904a827f50a401c40618076011401c8497040a0184260812b86d600ec02284170c3261442598039041e4ffcaa3833480c300e401d8497040a0dac02284170c32614425984bf00c200f4107876331a208f40db84ad0902551c0968229066a14fc7ec406180766144259803906865174b8097df025a0cd40c88538808b00ecc288273007a125c0308045097d018601d80392c8204b40308900808b0114030c3150901))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc212879f0f4e015c44588d909ee23ac6e08521052206d47dd41bd83620e2c0de821505e106f6c4682a1010a047c302804f1f6106ee0d8811f0376013c9fe8085071662345e286051d8106ee10a8fae8373181457641b589a236ea0d8c00d0189059e30b929e823f047c2d8829109be14840b3808506de031400280e300ea623424893fd00ae142c31384d10ef9059e08f85b1000a038c1b7930f0c86142c148827b09bd047e1b780c5000a038c03a988d0922015c28593fd0c4e143c08f84d109be487c9fe8627311a12441b7808525ca1e7c445905f2f95047e9fe862706de3eec299808501523d22011c2751b5a2c9403894f8800b001490f8084800b03140d493fd023e1d843118421000a553c96c81dd0982632c905862f0d561e643b98745004641cca6e87ae800b047c3b08623000a235c0b341898c2e0e1a0b3c42125b25834265804f07dd001621092d90996001208fc62308421aa43b085570e62047cc5b8ea325b1047e21086a90ec2155c39880fb0982047c1ae92d8823f1afc2f285e90d521d84a89987731b6338c19181eb13ba58f4b9697310cf5041e2f4963d20aa17f2080c1172e6d031606482ef188e040461d8605018a0b4c02b8fb0818b11a456282010192040461d806b020e310c98b88a111160bbc6238605277a0e942cd866d0ba2031461586d50306392caa386150c2611745b2896912d60f24a77864b2e4e04ec70c8c4106c6546c18e852b031a56bc27e410781920bbc6238469018a30ac0808c3b08ba4ff45b241018202503408383972e360402083cc430202066c21080c905de311c3a58ac512d225ac2348c39052644e4a268033017202dcbde9651023600e2080c0c908d225ac4b48ac5018a30ac1778c4716ca46bc083817d0e9614543e0811e818b590462084690192031461e8101188662343b093fd188e2d9436981ef0e3e0212080c0c9018a30f430b8469017a2b141008751227230e40808b650a120e0c70b93a12d7640140424101819211a40628c3d158a02f43a891391872185c100949f188e141caa380850a7e0a3a062c469158a08040648101187601ac0c48c43018a2d94a4f8c470c0a4ef41d285d10cda546ca9b40c588d22b1410080c900d64c5c45192eb0ea205fcb3483831e8a059c0e88169018a45fa0c4c4690192040461d806b158a0804c4693fd188e2d942be874b0c0a12bc5d5882b0f3248241fc84390ede500a080c101020f487c6214101820e30fc2d78100820f03242348421158a25a44b584cf2a92025c4518bf725d63a140838039202a311cbde868f16c9041e157818916ca54dc4dd872b0dd25cdc083961726f24c541ca4189958a19e41778c46820330e423482ef188e03243a88559158a015c16a82930602045c23b40f5875e03cea9884c0818b0b4c23482050ea2156407980c51dce03d449987cb250601ac45382ef010a311caa88515188206445b240f58ab23b9c23480bb017a0622062c0f308d201cc169806500d225a44b5820506021d442ac84530bea16b405b8c3d01ea00e4191811b303e1de43b68c3f117e1f5406294c92c420eac2dc9652818b1c9434f97e7018a516a07ac4692a92229c46a88a5101e2284180875108a60b4c102831d183e040408c80f516ca0ba44f798510e4a30ecaa38c4681e711a406d82d300ca01a44b4896b040a0c043a881b52a92114c45088a7115a06c440f88d50ba2642c31c96530e4e184428f84dd0bd2179407981bd1dbe273c3738307055e30ac725942d188106d623480db05a608143a885591dce1aa40da812f303e53aca898c3d18820e8497496bb0ba2141cc268c46836b3b9c30c8617031306245fb41b181b601cc169806500d225a44b5820902d2552445288a1114e22b440788d503621c9439386170c2a147c61e80f3012204043b6981f0faa30fc1d594c8836305a4aa488ad01b608240d880f30236177401c831d183d06c60b49549114e23543a8863b114a203c45082d302020c743558039309a04846238b650c0a4d6c0424189b0fe30f2080c06500d225a44b582090602307c1ac81b901b6152404887790fb622fc080990b0362594a080c35900ca01a4978875108c208240da86190312201c47781010be6166410d41b5836206d20dcc06500d21d4423082090bea0a2405b87790fb622fc0d897e7036b18ec2cc9693109e177a0d8c7250c2a08c20c4d3a52a9105ee29f946a82af0acc095c363007103360468e18818f059c2f740999272236447b93ec8003000417783da800313c4063800903120c94000812b01321bcc302817b0a8a3cdc139815701990626c4683db260605ee0638009013209f400082d102ca0ab2063c0c7055a04ac00082d102f640541ed834f243e5174192417b82f6487c192417b80020b4406382ad00720d2c095945c818f031c095c09904fa000416885090a1e0c94c4683da818f031c0bd83db02564fdc192417b8dca531a095c4f104e60ce430c835b019903f6046821528c5033604c827d0da600042bf84f10ea20b44b5688a1092a1a6404687632cc24efc36583bb06424e8c01c40c780020b449fb858b0846000416882ef07b613c49fb811506490266278855107b61d2c06683390c32136c00082d109d613b407e832526060ab40f8834f283250cca478837105e180c30285ff10de4bc440f8009261e) (ReplayFast.packedGroup 6 0x19dc2c895490bb201d445288a70712215494188d5016e0f8c0ba91b52f5d06e62108131033603440148661018a157445288a710aa4a0c46a81b90b62370413a85d9034201d40ba838907c602dc08541b9805216342108131033602bc001417580ea0382057c0290cc215744539283114a215406280af06de124403a86d3257e039432180b5039e02ec05b952f0c9e0fe4317846307420f841ef85d7021502be01486610aba229c46a88a1111603142ec93b72f5e5f9c30b817509d2139c15080af07ea0f9c0d087931032532c1ff8e9108ca119c15588e91d0905d62ec97e70c26185c2ae88a711aa13dc452885500ea0e241f181cf016e54bca4288592bc504c6002819b01a200a433080c507b204c40b58ef71b2e1b4c0ba81b5884202520d0c5d50c0618e204ac00d0006115ca718091012a54ba0bac1cb01c504de03a81b481a30344001411d802600e2068c0d10981039e3308491054232cc984954881a3034407380c5023a4fe4042813703720b9209bc0711109047600280d12ed2098407384db0052198406285651142219c08e807101b62aac595850b16420e0ca09808507f223b44138369161d04760738029018a0dbc15082e50ad200041f386172cc6174412491dd0cb600e2068c0e709b600a43308005018a066c08e859309d2139c1b782a12c8211141ab86d5026e10849fc80af07ce1e4c2b286172df61dac40c88a12fce125430185ff01a2219c2e988af0a62113a09bc6d506de02140c183472d5200e208ec19b005a136c330820900e2159445388d51656142cb208b0f0daa047459093f9010a060cb5486d8823b082430b951f2df6275428e80d081cf00a433080c501ce0474104968d0982077409b84910c864fe4042971f114a229c3dc928301ca074422f8411081e142c8f3817102ea00e408b8301061a51042fd81a12e5208e209bc02901ce047426081dd0cc25a341049549071222940e887b903c2021429793f9164204dc0b841e180520474aa488a725060384062800d0866490a0eec6612d1a189c5dd8bc527f2072e3008084823b039c15082e509820dbc0148005023a14bc9fc859307ce5bec10a8fbb0e023e1a08ec0292c82111436a836f010a181476a8347039600e2073c0e70372047404241b985420dbc0cd8029257a59042a0411d8052039c0cd85690a4e08547dd40e780521984062811f010a013e006838b257100a600280c50552179c027851b005236642ec82ef00ea37140dc874b010a2fa4c388daf195e039c08e41d38c2a08bc42f846b0fa10476a9893f908be0e846de83f907c2500c446885281cf001415480291b3203142f3804f0a360bbc6e2874b30e232bc5f48daf0bb201d40dc8085033627044df80e70072486400693f908be115c6de983b07f205fca0193af1122225405280a125061f1c9528067023a4f3a073c005018a013c28d82a9005236642f382ef1b8a1d2c5f48daf30e232bc2ec80750372021443282210d52039c3179531077a3aba014c00503ba074c01c80050bce1d2c062804f00520aa46d780bd0c2e146c5938071298253e433187a70742181446c80850c7a1744349839705fe0fca0e9c1e1055e0014062930d0552074c35a41e1800a2c9c18082af000a0aa40148daf017a013c28d85e7018a01c409094c1064653e43d183a10f72544c0b781491b6d00a6027819b000a179c15480c5005200e4593930d00e21ad419182ef1b8a483404c8085303e36dc0a481f90f6e4bac33c80ed1b7907761778dc481331d2c3028517013100a600282a9018a00a40e9c071164d00a601481d30d6900a6002804f033608641778dc50bce0aa40868029010a181428b845d1f8635ccb20854480531a4c1cb82210dee0fbc1d984c10052035c3b841d3800a0bbc6e2804f0bce0aa418084bd2f3238642e881b9010a0e5c98f86f7044255c2027c0050bce0aa40628b27178201c4c288dc503a607740f086b513de04ec70c8085009e0a9a0f0c01303bb074c00285e7178261446e2874b05522c9c10080c500e207746d792bf0cc61e7c3028867010a4f6c29f824283bb001459381d305520314038930d0d6a0c8c0868bc130a2077426041d3800a179c5e098511b8a1d2c1548b27040203140388d9900ae2fa4c388daf195e074c02d832303bb3e1c6c6818b03c1016e349805a83a700140e98b271b320aa42f38bc130a237143a580c504022fa46d781e900ae01c47bf84bd261a52f43458e1883a700142f38bc130a237141548b27018a01c40e98d9900ae176431280511f79074e0028bc130a20aa40628b2700e2074c98686b5021a0c8c7c38d8d0316077426081e1866e0bb474241dd855208042f38daf257e53e43d183a10f72544ca0d8db683a700145e08b270552031403898511b8a072e34982150c49072628386d302fe212c5c780a91e8a4e0c21d412d9c2e4bf409692be837b117c26041bb801a10cc00141b18da65f2c99784650cda3b7208fc20904ed001608f8005018a06c41ec81b580e22c720d8c0c500ea0a9208fd21f023e0014c4680c5010a06c42e885d907b20734098874b0c0a198c6c993fd176e02a497294b30a2e1e843d38ca710c6233446c84390c760fe4391847911561c0a0d8c005023e0214c4681b107b207340dc93fd176d06c6002811f010a06c4c4681bb037a06e457692e51656)) (q (ReplayFast.packedGroup 6 0x149c06880d70d5253ac2b9832302c1035e06880d7007201642938029007a08241778661006a001406281e901da36ac098850b125e24c4147946b07f24f6c382886b10e2219c2e988090f52233cb2081710baa4afcaa5988f12962c3c33682490bfe0b14163828d02aa1f420b8c029007a04c4285800500b200d40f480ed072e36ac29380d101ae0a3c28a8aab217e54d4a13973d021211ec09c963d02665c3c9b5859c826300a401a8059000a07a40768dab072e034401c803d0412031403884cf0626137c35a94f9033e0434ab140d180b20bbc01a80050d26034474b85270d260132068c5270d5254fcb70857306ba546a02cc029007a08241778035000a031404280d100b2124474b8b2b0d5254fc03884d3074205aca7c83af1b650166104814d114e4a0c02c807109a6133c97292bf2d522eec5db8bbd01cf1aa412940598a220824349850b06ee551c9de87230ba2514cb208e192a363be418e847d2dc604ec02c40d185de00a4042803d0412035c28880d10a160ddcaa3872328a6590436c40d18052021401e820901ae05344539283114a1ee406282ef01a200e4038831301ca07444f281172125035e01c803d05de00d40148005018a3a5c59592b129d601c426983230d6a05aa068c039010a198491680d1109602a40f740d1841243e43138bc50c0a551c39194532c8224d201ec035005200f4155807d899e000201ec029006a00f413a80af07b20bbc15080050d520dbca9f83af076a164c1f386172a8e02141cb96e10dd6537201ec035005200f405783d8807b01f4172935b00fa0b9417782a106de00a43308035000a0214302803d03120f9a01ec0850da600f401c836f0b2600040c184cf068e0aac22292cd303e023ca20403d807a133c155813b28824b32057c4d3000101f601482ef0542001428d95511142219c3698661278a0fe41b78b8f08ca22a42838035037a0f9c30b96630ba21304746807d055663a447481eb0bd901f625384a908aa075426a403585de00a400280c50cc2034401a97691d7a158445287b901ae01f42d88bbf015e0744592807102e24a1c0d182151f0d02be3308ebd03ba158203ec0290cc2001401a976901a23af42b088a72506035c03e80af0c8602f4007850a815f01f424880290cc2001401a976901a23af42b088a11116189ca01809587f206f203ec0d70052198400280352ed2034475e85611142219c062807d141239d41fc81c5010901f604a807d01ae00a43308005006a5da40688ebd0ac2229c46a92831142222c4528855018a039c0ba97af0bb201d41f1843311f602bc41e96992805039e0148661000a00d4bb480d11d7a15844539283018a035c03380e70ed620f400692430c0a649a073c3ab04ae16e43e74095898203140148005006a5da406b81310cc2034475e85611142219c97e807d111602545dd940307f248fc0e28544812b01f4369802901a200d475e80052ed21984062845f07f24f149218605012901f606b80290cc2001401a976901a23af42b088a711aa228443380c5139627245e280e7036a36ec0f092fd096e36cc233845f07f24f14006923f248613dc36d84570a8a174c03e41e1818a00a40738035178a1984002976901a23af42b088a72506035c03388d5074207845f4968d1c2e05ac031889683c30e844e486611b661c641fc93c509ee1b5c36d85d50ba617642bc41b581ae00d406880290cc2001406281b50742544c5958e9b1136354a0dac0e70cc25da475e85611142219c97e81311b6661fc0b5413180ea550206bc2a106de00a4002803501a23af406b80850a8a181492a40d781a209d401a82e50052198400297691d7a1584450888b0542500c1fc81c5018900d6098819b01a200a43308005018a00d415082750b221574450888b01ae06d40e5c3f9038b5cac00641b588421b4c1e49401038a025206bc0290cc2001406880350b22157445388d511462334450888b054209d436981b5010a181431d96fd0e06130430886170ba219b41f3833307f25094a008e85088a05e4a9b83371352393a01ac1b501a200a406295491142229c433888b250600d40738dc1039602148a28e751b66035c317903103c107be9448b2a83c3082433094251aee54dc59586cf2982073ca9741cba6b604c201ac13101a200a401a935b228900d606281b50052552445388d5034204c41e4819b01a200d40e5842103c202dc00694e300050786aa481dd914e4a0ca608b2483970824330954928e232b445388d5010a551c4ea86050c2236b4b7e85d1010a198419983f9086e0e2c0dcc21507ed00d606281b50052552445388d50342082494180670cc251c409883c903720214aa389d50c22184c26081cb136a0034001803501fd072e04286052a92228444583c90396028c053833307f2509421b825f2219072e302904e837300a406284210da608241e4819b012906d609883c9033603440148661018a0dbc24885b10cee082436981b500520dbc28980c503724a2428541b9810a031401482092aa2229c94180670792029c00680ffaaa2228444586d3084e10cc748940120da03fc366413181a200a433080c5026206e40429145001a157445088a711164a0c46a81cb06de12442d8820900ea05d40728427039e50020e5d7af0c0a10cc0ba82a0837304c4002819b01a200a406284210372) (q (ReplayFast.packedGroup 6 0x3423b80c90ea61bc45654085811a130402080d3026a4d0203fc05101d6010c03f8681116a02340ab865d0226167203fc0eb008622d45d7961901d612742d38681008622d421e8eb70a7a14cc281928d071602340ab865d264a167425e8005053e5174006847729e901f65868b0928522a9a03ac65d0d0a09c2033c9232439018606489750906025c5fd405b86a2071a02cc2731809013e03a8077000100f69638004806b0164019803d0ba2013c28197bf006901660a98005312a0c04b1a83030d26088419f40358a0600f401a839b0272170201ac6a91e3a00f4260803500a2588c06c404f800a082c480931706026144453963511aa0c0c74d863913de1814a62403d800a00d411f89010982140c3548e8d007a036400a8f1c807b130474680d90266070201ac4c1000a58d4abb83011202140c44c89dd2c7a3a342f64031800a082c2ac88e908ea00c42e898510b8a183cc0f935b01d24c5cb3088a70c2e235462a8e7918d100c607a86a9006a183c93c93570702078c0ed803107d900d6c2888e908ea13041368559000a544c11b8235074200d407489010602037c6a28e192f425cb475f8688806b1564bde817b00720fe401a80d50456517201ac7550ab20c44310859516fe2ac2019c023019200140198001062a614415f935b2f560ada019c0c9000a00d401e800501920c540389851009e001406487550ab20c542ca88370f4e20cc3dc80710d6a082c0cd89f5120201fc03380e103a202dc281816f2f7e00cc01c83230162046cc0f87930a76152c3b4404f92025eac03f8505087e039c22d403d81920014c288035099e0c54228935b2f5612c201ad851095600d401c939900c100d64f7869300125eacb80830106120d0cc2985e12e72194a014c001099e0dea011c0230192038c26984cd000201d42f180c9000a015cc2884ab00b600e4014830f06462404a7585070a99008e0118035015e01f41c8403580460014105800109a60f3c0559851122e069441b88a92c060f0c0c895510795008e0028023006a0c0467e88330f72240428187550416015c01e955703a25efc1918fdb0382045c246816f0892474c004403d800a0c044808559007a04a40c89851010d00f648097ab0a0a01ac0388075034a49f45994035800a015cc288035007a013c02c89012f5601ac03a816a80b3001402b8035007a013cc28816d010a0c3c03a80392686056402c40858d1a2b1c03583dd2779016603a93431c321a1434a404fb0a200a47d8813b0c0a11dc0dd8ad4807b015c09480091efe134ca994035800a614402b85592f7a00e40c88029010e24049cd8621061e08aa014c03930a200147bf8f87061e0c441154023800a156402b829730a20fec011803500724e641a6830f1e2a4e6c0148f7e806b1564c2883fb2f7a386478a85d102a1008e2ac800530a20fec18097ab1e2a0a5c67e883511aa06840028301120261442ac819b004600a6027808680470c043aa90792aae02dc085800c800b0164014803d04120bbc01a8005004607a474b8085012a2c942858507271e2284453886711164a0c0968b2126b606f47208aaa812b0bbc00280351d2e00f401480c500e2133c6da84df0a0e4e3c9d088a1039e02f44459401012a0bf2042c2ef000a00d40118e9710ca0164014803d041219840628085228a03440a688a72506019c06b8071099e4a240728db509be26e405380ff0176181421b94b11955035e01e80c5005208241778005006a008c74b8085029a229c46a88a3119a218c9758059228a2194592850b06ee4f040d093bd074a07242e8866d15561b24a8d953700261b62011c059005200f410482ef0cc200d40628023010a45142b188a711aa034406b8b2b0a160ddc9de83a52f5e17443368b1d0d92607c09740d7889600a401e820905de45143308563114e235494188a1111622944078085006a031403884d3251203940e781d1017604c423280d71b82365c2d88cad303e551c6a68725061a04de32c82ea826300f4014820905de45143308563114e4a0c062807101ca02ec01a84d311d221847428ca681af4eac27184e1073a1242068c209228a19842b188a72506019c4508867010a035c00683c901a201c494492bf014e36b46d989b501fd0346592850b1cea2c82011c029007a08241778661006a0314011850301a2158c45088a710ce4a0c06b81310a1604b45904131805200f410482ef0cc2158c45392831142222c02c80c500e24afc0728dad1b66073c0e5940081af082409b92bf1642134c6c940d1804614fc2818059005200f410482ef0cc2031422585af026e158c45088a711164a0c46a806701ca03840e780d116562c94285892f12622c745558399280206842ec97af014a59542ff81d307fd034601e85af0052082428182ef0cc2158c453928301ca02ec0e78059006a0314269816b1b2e329c369840480470164014803d05de00d400280c5004616bc02b813701a23eb2011c059007a0bbc00280c50046015c09b800d1f5a0e2cb8d8a708047001402c803d05de00a4062813114e2035c4f7802300e20662011c2ef005219dc01e8209018a1ad41919513074253e401185071b6504c610486610ac62284453888b250604c403892bf01ca36b46d981cf04865002098c50b051e2c8206bca7113de25e401c40d19dee134c0cc405980b2) (ReplayFast.packedGroup 6 0x5cdc9379122812b003402980af072e02bc0558071010e1a9405886b909820c7c006805326060e3c05380950135029e26086a5063e080405385af028e325c05b8536815f02ac04381770e9a130403886a5064200e4006837300a6015c7c38351068e2df49ff80ae814f13043528321007208042d780a7016e5c6c01c8b8106a204f205bc4c1017a53e49d083a10a2a141cc3b83f32a7e15545c240a78402130431992bf0f464a0c3dc88a703f255442c28e6b07810256055808702ee1d341008071001a014c1c780a7016e133c04a92b4816f02ac038808702ee1d3405386a509820c8401c800d00a60e3c2c09737052a2e0a058c4c1015601c404386a5064200e418f800d06e6014c17793030ec60e3cc45809b01461d340bb80a7072e5c3c28c951b042a3b6c3128ecb050e133c65140a7b2b232da051c0390982333c0078e6b27fe551466a400f8072003c5c3409b8a6e326c64c874b32b1021e055820109824c0c3b1838f06020c34189892300724b7c0ec80850a6e2de464d81151926520c34982231cd90216260838f18c5003e042813c801b1304981838f015600343238ae50c0a017c0a895472c06144439288a5074a203c3368d2715b2003c55196692a5a07443ad400f871e130400686470c0a4c0c572805f0a220e943368d272a8e1c8c0c198910072023c1a38ada801b130417793030ec60e3c0558071001a003c30280a3010e083c4919891063e00e40478ca5047a0d1c10a8f04811f023c5cc40878146130498180ab00e2003400782ef170e026404d80870072275c2cf8c9b061a1ad2051c0ab00e20034007860504020e3c26095472c061444b34928727421c9439188a5074a029c05181d10172060c407866d1a4e02c44a98b79061a0ba410f91fa8163248cc48830100720b0c8fd400f84021304981858f0e9a047c0a68585114a229c49187b925060c0400792bf32b20744319862b02de4b3408b9440801b02ac03884c12606015c0068fb1085e181421993390b1d02be0558adb19420c4c23040ab8982000498183f100be0bbc0558415015e014c05b808d016102de28a8507083a39ac20f40b18002130498183f100be02ac0578053057a1d442b188a50f7202c42679911068a106c44e8147061a00e40b781f9022e5cdc20e40b1857a130498183f10ea202c41a2814932b2479c18080b59c3200e2058c2bd26060fc43a88763169664441809703083502be26082ef082a4c0c1f882bd0c0a551cb018511074a1c9439188a5114e19b40c1880f11aa5ebc04683bf1a4e106c0a3830d05d21ad415c8321007102ae26082ef26060fc402f8001057a02ac029807f0c0a551c39296030a220e9404688a5114e19b440788d51a4e18e420d81470eb502ae02783bf0982023403194628137066c66e8085013102561d08f74810f32941a48b86810b33741a88b8680ff10540388ae880bf0824102800080a7104c024800900e2014c10b84c1011a017cc888c9501960c3401c83210d69017e0248413001201c425d8cb500ae0cba029c4c100a64c0c66240538092104c260800900e212ec3a882ef31226344664809b02ee656465a8cc10d5206dc661850707324e8423280bd2e7632fa028d3e3273620dc281886f287251aa026c50f03610126260804926063002024c4c100a2012455e81b70099012626082ef180a01441e48487041203243a88b5d0a2a548c4518863157a01245fd850d023e551c302884b087601a439193bd0af60442028c48701921d445fc805116ba2af402b944d00e6014c149405185de30145fc848712462af41808176809b13045ff8487040201345fa805105de3012028c1850dba03243a885072a5e0fe408a8b5d312205ec01c8bfb068e060a026cbff01921d44243855904020bbc60286d32aa2141c45288a3101e4bac0268b5d009205fc33c8bfb0a1a15140d68039023e0c844c5404d85de30143b1848701920804c488e3500726344180948b17e614fc0a38bfb2a8e18140c1872502220ae4174404996ba50a407e800480871124004401b8a06007c0f684350015005610a801f07de010400a81df00a23b4c04684c105de005400f9379007e04d42ce94d724f2017c06f86f70d560b5c17d981f0822006c8ed4041802a04ec9bc401b85de006c00a85452c82122471d80511da605842f2866b2c7a041c20796388037085400f83ee802b01440208015055e08541e4801f08ee4bfc00d80030002002405493850b95010600a821500a202340ab81611da6088426085e50bd2007c1f7844300821aa4c4483b70d0e010cb1e83c5081a55c2021c2210cd20a8c89f859c80834bdcb1c837f05464e5a00ac01500720854028801f08ee0b040044015842a00e402885e9003e17441f782250886023400a83f9000a0104ac996d50e9211dc042830f2f2d01061f78157075e54e200fc05100fe248417783e50716614c00f838f2a6254dc19e964103b2078c0c9954f30ee0e5c0c38545083263fc006804d1fe1007e046807f07ca03cc946807f124202342d385d10086010426089210b4e61ccaad86a713ba007c24981568083164c00282ef071600340438477009246bc02087fe810f03243a9800115962b4456a94f5276250a42004085819200043828aca8087248403f9853011a0014946838b0ba202d4260808500864d0423f810707f2)))) (q (q (ReplayFast.packedGroup 6 0xbdc03f8482806b4ff40074031801e4ff41e78051000a003c17782f70ace11c4064820327de20dc3e2803100721d8434987990aea633c13f81650a1e56ec863893b090500c60648753024219e413f829102e6123a012c3972c51003e17780510062003c01a8c79000a2dc4a0c88370f8a0d3c1b08203004a00e495381210cf231c401b8c2500a630cc06081ab29d620a2029c83511aa20cc3dc897b12fa0d840648e0929ee31ac6328d9500a500de02882ef0062003c01a8b7118f20014a0c88370f8a00e433c8c7102424a9c10182db028e0c8c03190752eaa463a012c03518f200145b89419106e1f141a7897b06c2080c01b8c25028e018cb20972118e2009440d90c7123e51a40528119017202f4117406398f2506441b8361186601b405d80bd001a482c6324037806a31e40028b71069e0d84210820301921aac18e809f2c623b64619828502fa4fc47f5823b017602f4020800d324a31940938478806b001410180c9006e0c04188830b0072018c2b3803525964fba031c00500c64e6c8d7809f185250a45b0409f8532483c0f1833680c7032400287530d26010407884d305265f7c0d3865716e900de002820301925f8c4198837101222a475d803524564e3c07884cf0a06096caa694272abe0e5c336869305ea126c01c8117058d00d600280c904061d4c16e8562801f00141778051019200d400783611c6e4d2401b8cfd1066203c4dd9537031e0a1414c873704421674612822705cd00de0c594832da20c0401b84bc801f001402880630046625400783110071003e0318005312a003c1808045808a063c260822103e601d2007c2ef006a154c002805100626254180831106ce00e435584c122ae00740074063a6b600c2007c0c9044255c49fd809f08160fe45048ab118d2003c6184037af2608e448140358192001402880310ea600d401b856b0d2201cc9ad8f0c806f00c4028935b00ae008c1b08c4f00e63e1a01ac051000a0c4401c97bd0063001417780350072018c01b8c5f006250a4a6282170b7e5584bef945d18ae140c20380e88117315c030403780c600d401c8051000a080c064875305de01ac055830b28ba00dc8d785672c8213042a28261011602a45ba8b610c0a551c1d282990c2609648ac40a98152031cb34408b80d64402020c0151c3100de01a803900a20014101806301560c04035945d006e066c064808b001a455c32d804100e900de028800505de080c03180ab00d600d401c80370b7e15d2055c0c900d64c5c45688392fc60012031c03500720144002820305de032433e8c5b18f20d84035944f04a22dc49a4818b0b7e0cdc25e8c25050a4f4467e81470e4a463201ac051000a080c17780c9055e0c44018806b006a19f463c8e3704a100d631080048063001417780510192120c62f8c5b2ffe48ac714806318ae0794018803480c3316c4bb8060814f02ec043409b92ce259404b408784e6003202ec0c908e225444a7809680a3014402e8273010d017602880c90002026c568805f124e24941778ad500ba2a84a9181151586028e1398085933e003202ec05105de2b543b18ac700ae032404d8ad10ea2017cc48892304e600e4180808d063e1e940068ac1158618641a386d52a8e543c0048acd010a07040ce988a80a30144002809b15a20004493892501920bbc56a94291542008c91597df060201741158a23001a54dc39b915704e21a140224051800a026c568805105de2b541159429154227bc028800505de08ac02e809b15a2032456a942915425b440c594832c7a017c004868d00d65eac1d283010cda393ca9b405185de026c56880c900020014a2e806b00124f8c56a80d50f2a00349fc80511595026e98180c9311a2b543a58001000a026c05180a730ca503455080ab0a9e2b3a055c0c90002148c98794511595028e002988d15aa000406480090146513c02e82111541026ec46800501562b5406480010012513c04d40ab819200045638005311a2b54053986115964c3c2608acf08be50341fc881b1541029e002988d15aa0d3c10940a38002081c56a80c90d1a0024035825081374ff4550409580ae2cd41dc8c4f00e20c547bf408986a214a45e69657059d021e17780c926062b4402f800d0c322b54aa380090002249c492808701122a84a918115133e2b0a044c0c915a2017c006861915aa551cbde8008810f2b540648ad10ea2017c0428087041e39ac0bd948b037e2b3c06a8b1507f20de2043cad501920004568875100be249c4928aa12112145430e4085819200045688927124a140c0a5853f2111012643a8000801b0034024407f8c0a07f40fa40638a220222029c13f02cd003e1a1939a801b1304055930305de0034204807f19ba2ba43a8800f00a659a45c5892306020c7c2309959193e07346698147036e336428291fb2742045c05e9441259a3332007c4c126060bbc0068cdd00be02ac574807f071e003c35284c105de0c7c64f8147064200e49818cdd08121d44cac8cd308c207341cb85af199a4afca7c87a307421ee41f9987703f215545c5400f85de0034574830d0626327c0428038801b13041c7800d00a6003c323806301fa015c1978ade80c7003c0068053071e018c027946315bd003e26080ab00e2021c352831f001a0dcc190805305de4c0c05886b9012a326c00780a30a7e) (q (ReplayFast.packedGroup 6 0x3c02780e52506229c26082ef095600c6aa895230a9a06dc2ed40258d52003400792cd075e2184c0f814103b6178426080010176017c3b1808d25be1b0c1808279091653ea007c00f006200943b1831f0d56005436540258062003c020804d008e00ec01b80250062003c1778051010e140406486192a8e014c5b0935b1845014e01c8053099e032428086192a8e09841e48055042e44f45b18b6d072e0a1c08294cd011a42c489291c3045a477a02ac0c9036e4d6c2418c2f032a31649c780bb030a2e8a029c0c90a021864aa382610e96017403089230602014c0a395bf2e6d014e064809b08e5013600780310082003c139800d008e032401d874b006e0144012850105de0134238894f12a2187428184ff04b50136007827329160134064803b00a200942808047001a1864aa3853f0115013604687630d521b0c4dd865f0b79011e064803b0e9600dc02880250062003c1778b71041e62443b1827312460234c688039001a0c04612835b0c32051c0c0808f0192003430c8c25007225ec4be874b079230cc76c823d068e0a1ca8791c318d6041489890b10bfe180c11694ee80770144177800f004a31e401b8b750076013417b80c9271e228497888ad130a261c2808047186e0d5c029800d0c3202ec9809657263616ecb30809300d202b2026c0c905ee26144c38047186e061463a8e6b18be021c0bc938f114e235445092f10ea24c0498d9579065a473c71d83a6808f052c043403b85de01ac62f850327d200c201bc02500620bbc028819b006e00ec61b835702fa0134035804718bd01361778037004a0bdc0648c79001e013462f914100b1013601282ef006e31e417b80c9271e22b401d8c3702fa26144c380510a02003c2108059012e171c0b19656808f0e5c06482f718f21d4412d80ed18d202f49968c6f2a9a5b843758a2729b900ee1778037004a0bdc0648c79130a261c01883c9001e09cc00691411446011c62f8ff11c1231d201bc19b00a2009428080310792003c17780c9006e00ec1b082dd2a460454451843125d609cc006835b0c3259849df804d072e010401c81b30cf25494048815b04fe149c8d0404186420102026c0c90c0617fca9188a10992131c3a583510df200e424a89d70b6611cc34e94ee807700dc064874b0336014401285010062003c177803b12fa014c006861901760154031806d18e21b4c0328c33009a451c4eb8c2527122274635404d819214044be86d300ca02ec30c835b12f61d2c1e4942b0142029402680730f7e233c47881af0c7a55e499792b303ce16cc2ff864929dd01ce05d861906b64bc44458549263613940a185f70f59013628080c901ca1f0c3cf87a1022e222c466804c80cb02ec30c835b0e960d2403280e50f3e1e84978881f0ada15244668269028a01ca036c0bb06b625f428080c92c8230cc76c806501ca1e7c215854880cb0d2405d861906b61d2c032806d0ff2209447b82b504d201ce959825480db1f140eb815d0709018e012817f02fa21ec6384055819218640cd85010a06096c0768c65085601540be887a80ab02ec1ad824329fd014e139800e80770f240648115010e548c45388d525062284978874b0c3201544ca80bb263655e413485990b6e566c95187e8806f01440128501001e032401b8c5b090625d44bb9523022a09cc042803a806f03243a58605001e00940288501006e03241b082732e5e003201bd42f010d00c6007930300a21404018800f05de00dc0648c4f079e07345b3896f12e2548c08a80a3185900de17780c9006e31e43a88062806f014401b80730062015c00782ef01921d2c0318053064201b2029c03101921d2c0318b7100a200dc039800f0ec6015c03f8f8725be0d240ec8053186501fe028803700e600c402b82ef00db451c7c34063806e003c02880a7227100de007876300a21404018805705de032417b836108e2134c08a843104e6003404686190c1600d401b806300720d4414a8525033a52ba031c76325be0764029d4830446020a01bc051001e0bbc17b84d3006a03243a592e3114a220435291dd07aa00e44eb8473287a2274247403586020c848ee80388063003c177805101920094280803106c20f3c269827312466344006830108e6201c0a3858702020ff2018c02500a2140402b800f05de032404680311f0e470c0398c4f039a25bc4b8875104e6624449198d1001a00e41808c2106b618640db814703023134aa886d3245e22a415a85ff0c060372018c00f004a0bbc02880c904e6624449198d1001a0c0430c8031006a1a5c63c403580720d1c0bb808f186500c601c8051004a1404007820f05de032462781cd068e551c2628c2c804b4c0c007c00f27fa003c90f802500a2001410182ef019200d49f78837006e2dd40188c5e806f00140288203004a00d401b821712ee25d406493ef106e1f1441784c106aa014c96e806300ca036c0fd90c7070a3164b208c2e80c700140288203004a00dc06493ef106e1e9c007875301ca4afc0e78c5522f60a0c1eb40538aee003a01bc0c900d60a7201ac4c100a2001410182ef019236148d7809f006a0d3c10b8b610c0a0c2c0a393d12fc624b4392883316d6203c09b403585de36148d784c1013e009400280c918be3a6c25a920b18d100c60359626804b003c1778031006a11c401280c9000a) (ReplayFast.packedGroup 6 0x401d80490ea261c2009c0270026011c0078027021e00140108215009e3e1c17780030016006c02e80b5008201d2009c215001e013c7c382ef0006002c002810f06120c5400a804500aa0d9c00f8227004a008c90388a50fc2093c2ec8012804b5b0c5ac401f8062000c039805680332c440388440802b0bbc77c807900f90036002800f062a50a455640038016000c00f808d021e22c445a865d0d1601d400c85c303d661dc3c6400b8016005401c400b807202340868039116200e435f83c9001a047474e94412b921b04087800b004a00fa005c11d021e1b04b4f802b00325724007800b0d7e0c0400f85d1044e26a402c824d20e207dc3f185a1106a00f49d684a51df5003601c806d001a5a7c015800b0d7e38fc3608005003e0f2425180250a0641c40fb8df90b420e4c02888430052221ca2e84d8804b00e42f4801f23b256d403780651dbe01aa006c05f00721afc09580250bd2179400f849f006a014cb968edf0bf2003201cc07b0371001e10a81c7000d00d601a8038801b041c0064045808a00e203ac075001901e604f803880cf0abc033407780f200e2039c9dd001901be157978e80db09841c7406b855e183200ec01d001901a613085a880cb41540064063855e2052030c6670019017e130859f007101760c7803880b30bcc0064057801a181c01c4055801a455c01c4053859600e2028c2af126901361579378808f56cc01c4043af7a00e2020c0d3001900fec34800c806f0a6c01c4031844600e2017c0cf0019009618e80388043088401c40179ff600b47fd90e1238645b4781915d2d821664ac64007a386000c7bf9075005e3fec870916d000e17cc59187cd086a427a008c005061e003a001c047246e00840014009808609cc012400385de047415780470022000c04e8375063e205404782af048200243c093150d72005c8e7818d03365cdc3b98f1325b20d1c6bc4009863e003c157970f0c6e066cb648f1305725602001c2ef023a0abc008831f102a003c9818047048202741ba830104e600c408b95012c8e4cdc98a803f311604242e485031b02345478280092cfe000c3414031802209cc006811d055e0c7c40a9303008e090404e80e306ea00c428180370f0200ac0448040806f0c7c98182af2e1e546c24f8ecb0386360468a907100520022018c01104e6003408e82af063e20540079303008e090404e80e3006e36041a884ff12ae25641678bcd134e0b82008c011004302741784011823a011c0089851039a00141a6809d03363c4a008c11d055e0c041778005001e00840198f870a860d2c1a68673157624f431a8bdf044e0042010c11d055e0c8c35584c100424c5401f81032b9e09ac1a04021808e0bbc08e82af127e3e1c2d181cd01c60c8c355800f000a027483f8295005e000404c942902522cd40108533088e55bc3b082370061011e10a826e808711341a886308083003c08e907f1e0a0ec4010800305b100ee5ac8351156d00867c3907f1a6e3c145e583b102d2008201bd1c31f0e41fc69b8f0521823f4c5e5859902d2097201ad32b06c500ce027800e80631d14a6e401b8b12006a014c0f71f0d006e7c3863f1efd004e32983430955000e00d84490a06017c012931711424bc4007800d0c325984a4a84211d86004c001401b842a1124281805f004a4c5c45092f1001e003430c96610baa4efca4a80092522091c001801b04ce3d9c05f815a803710840af800e80270034012861925e2099413481d1001e002494883010ea2017c2e885d50ba6085400983d1007247d400d806f0246092c3dd816e8037003430c92f104ca17cc10e82690186526446083470daa15b42e68bcb0ca2173c2bc919880130c0400680250c321d4402f800f000202eca38938f0a06002446c88cf0f4e4bc44ca80e50b76091c04e80430a06006c8e54009804a0004007800d0ea2017ca38938f2af200a43fc87a7132a10d400481a9004a0004006800f00be1d44a388989271d00a60128001001e00343a892d700be51c49c785030c3216ec1238215013a10a40214025801e13040148025060200c401c830501661782018c301019900962608025004f00e419080cc804b00a426082ef09561d8c012800d001e009c3528923009e176c0718351002a644499a854722d5009e17784ab0e9a000405d85e30a6a0c7c2f08229029e1a8c01387f51026203440887230c3622a446687f704c600c42ed884b06a20202018c05f036e55442a6402989820094006805f001e00cc014837b05de00c415f917f006a0c8418f82df00720b240138813036e22a4106828a80671304006805f001e01c417780310d4a0c7c0204031801e0c0418980cd00710096006805f001e009401880050eaa0c548538371106e00cc3d382ef0c5a0afc4c682de80631aa4012800d00be003c177876312e600dc01d8031064200e402082bf05920e3c3a682290d86054c166804705be1f04090812508b2065c1454047864200e417782bf036e0a2c35089bb08b101063169283114e17c421695512a460534296855f1cd6169201dc025006e25cc177800d001e015c071807709a61a941b987b31ec608a41648177085900de3b186a90d6500c635480150d961d8c2604025898200dc07180250c82003402f800f05de25cc25585e11f961fe44548030806f003400080bb00be))) (q (ReplayFast.packedGroup 3 0x14087800901f601840068ffb22da43848af802d043a5b041be804b0fde0c1c42280ef11c601048ae807500ee001a006c033001e0d3c1a185a304220062004c00b042a000c0008f7f0066009c00280950b260bbc0e680e30e96165441b88a92c0604a4a9180430b45000610a80030016003c00080092d4a0c4c03382ef011a2ab402d81cc8013002c000800905de0732004c0210002003c10a8003001600243f58069000a4d0c18a86ab00f22c4400e8343006e071c017807480130004001800b004e003c0029343062a025403c800d1622008c8cb4001801e0854001804f05de3e1c00980110626248c98180870012) (q (ReplayFast.packedGroup 1 0x45acc888062800b639c10a8f7f000a043c1aa834d1ff645b4870801722ba174402680f920e9001e0108215000600047bf8033001e002c1778027039a) (ReplayFast.packedGroup 0 0x215000600047bf800b001e00cc1778007039a0014046892308da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37487 : (runProg 6 (evenMask 217) (s37487,get4 s37487 0) p37487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s37487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3557,(R Z6978 u70 70),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4738 u76 76),Z7763,(R u15 Z763 15)⟩,⟨Z1896,(R Z5218 u84 84),Z1896,Z1896⟩,⟨Z2756,Z5815,Z2756,Z2756⟩⟩,⟨⟨Z180,Z3719,(R (R Z7123 u94 94) u108 108),Z180⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4855,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2121,Z5420,Z2121,Z2121⟩,⟨(R u124 (R u106 Z2994 106) 124),Z6256,(R u124 (R u106 Z2994 106) 124),(R u124 (R u106 Z2994 106) 124)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R (R (R Z7470 u40 40) u85 85) u104 104),(R u1 Z426 1)⟩,⟨Z1394,(R Z4979 u76 76),Z1394,Z1394⟩,⟨Z2347,Z5533,Z2347,Z2347⟩,⟨Z3197,Z6606,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z630 15),(R Z4241 u84 84),(R (R Z7669 u40 40) u104 104),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5094,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z5671,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3331,(R Z6824 u108 108),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R Z6998 u70 70),(R u65 Z27 65)⟩,⟨(R u86 (R u82 Z907 82) 86),Z4758,(R (R Z7799 u40 40) u104 104),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1924,(R Z5237 u84 84),Z1924,Z1924⟩,⟨(R u127 Z2837 127),Z5980,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z249,Z3758,(R (R Z7155 u40 40) u104 104),Z249⟩,⟨Z1268,(R (R Z4904 u76 76) u84 84),Z1268,Z1268⟩,⟨(R u106 Z2187 106),Z5444,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3036 63),(R Z6406 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z471,Z4036,(R Z7576 u118 118),Z471⟩,⟨(R u124 Z1433 124),(R Z5004 u76 76),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u106 Z2375 106),Z5555,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3237 63),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z682,Z4448,(R Z7693 u94 94),Z682⟩,⟨Z1765,Z5114,Z1765,Z1765⟩,⟨(R u49 Z2547 49),Z5719,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,(R (R Z6849 u40 40) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R (R (R Z7019 u40 40) u70 70) u104 104),(R u65 Z70 65)⟩,⟨(R (R Z967 u81 81) u84 84),Z4799,(R (R (R Z7824 u40 40) u104 104) u108 108),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5263 u84 84),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u88 Z2892 88),(R Z6054 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z315 15),Z3800,(R Z7349 u94 94),(R u15 Z315 15)⟩,⟨Z1304,(R (R Z4924 u76 76) u84 84),Z1304,Z1304⟩,⟨Z2230,Z5475,Z2230,Z2230⟩,⟨(R u124 Z3115 124),(R Z6474 u108 108),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z512,(R Z4100 u76 76),(R Z7607 u108 108),Z512⟩,⟨Z1503,(R Z5025 u76 76),Z1503,Z1503⟩,⟨(R u106 Z2393 106),Z5585,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3259 127),(R (R Z6720 u70 70) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4539,(R (R (R Z7714 u40 40) u94 94) u104 104),(R (R Z722 u70 70) u94 94)⟩,⟨Z1813,Z5144,Z1813,Z1813⟩,⟨(R u113 Z2622 113),Z5746,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,(R Z6877 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3670,(R (R (R Z7075 u40 40) u85 85) u104 104),Z139⟩,⟨Z1129,Z4820,Z1129,Z1129⟩,⟨(R Z2028 u104 104),(R Z5286 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),Z6120,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3845,(R (R Z7423 u85 85) u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1350,(R Z4957 u76 76),Z1350,Z1350⟩,⟨Z2317,Z5509,Z2317,Z2317⟩,⟨(R u127 Z3152 127),(R (R Z6542 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z573,(R Z4197 u84 84),(R Z7635 u94 94),Z573⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5060 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2477,Z5621,Z2477,Z2477⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z6772 u40 40) u104 104),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4600,(R Z7739 u118 118),(R u79 Z746 79)⟩,⟨(R Z1843 u40 40),Z5178,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2673 u60 60),Z5780,(R Z2673 u60 60),(R Z2673 u60 60)⟩,⟨Z3510,(R (R (R Z6935 u70 70) u85 85) u94 94),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R u1 Z7 1)⟩,⟨(R u15 Z767 15),(R Z4742 u76 76),Z7770,(R u15 Z767 15)⟩,⟨Z1905,(R Z5223 u84 84),Z1905,Z1905⟩,⟨(R Z2776 u22 22),Z5854,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3730,Z7129,(R (R Z191 u76 76) u84 84)⟩,⟨Z1239,Z4862,Z1239,Z1239⟩,⟨(R u106 Z2169 106),Z5425,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u124 Z3002 124),Z6272,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3976 u76 76),(R (R Z7477 u85 85) u118 118),(R u65 Z441 65)⟩,⟨Z1399,(R Z4987 u76 76),Z1399,Z1399⟩,⟨Z2352,Z5538,Z2352,Z2352⟩,⟨Z3201,(R (R Z6630 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z646 79),Z4328,(R Z7673 u108 108),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5099,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z5697,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z6833 u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3598,(R (R (R Z7002 u40 40) u70 70) u104 104),(R (R u65 Z34 65) u81 81)⟩,⟨Z922,(R Z4769 u84 84),(R Z7806 u118 118),Z922⟩,⟨Z1932,(R Z5246 u84 84),Z1932,Z1932⟩,⟨(R u127 Z2847 127),Z5992,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z262,Z3762,(R Z7166 u108 108),Z262⟩,⟨(R Z1285 u81 81),(R Z4909 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2192,Z5455,Z2192,Z2192⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6422 u40 40) u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4056 u76 76) u84 84),(R Z7580 u94 94),(R Z482 u42 42)⟩,⟨Z1455,(R Z5009 u76 76),Z1455,Z1455⟩,⟨(R u106 Z2380 106),Z5561,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z691,Z4500,(R Z7697 u94 94),Z691⟩,⟨Z1787,Z5124,Z1787,Z1787⟩,⟨(R u113 (R u82 Z2571 82) 113),Z5724,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3399,(R (R Z6863 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R (R Z7025 u70 70) u118 118),(R u1 Z91 1)⟩,⟨Z990,Z4804,(R (R (R Z7828 u40 40) u104 104) u118 118),Z990⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z5268 u84 84),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2914 49),(R Z6068 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3816,(R (R Z7363 u40 40) u104 104),(R u79 Z328 79)⟩,⟨(R u82 Z1316 82),(R (R Z4928 u76 76) u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2240 u108 108),Z5480,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R Z3121 u108 108) 124),(R Z6496 u94 94),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4111 u76 76),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u15 Z519 15)⟩,⟨Z1510,(R Z5035 u76 76),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5599,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3264,(R (R Z6726 u70 70) u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),Z4549,(R (R Z7721 u94 94) u118 118),(R u15 Z728 15)⟩,⟨Z1818,Z5151,Z1818,Z1818⟩,⟨(R u113 Z2633 113),Z5755,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3460,(R Z6889 u70 70),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z152,Z3682,Z7097,Z152⟩,⟨(R Z1154 u24 24),Z4825,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2099,(R Z5291 u84 84),Z2099,Z2099⟩,⟨(R u113 Z2958 113),Z6132,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3854,(R (R Z7436 u85 85) u94 94),(R u88 Z385 88)⟩,⟨Z1364,(R Z4965 u76 76),Z1364,Z1364⟩,⟨Z2327,Z5515,Z2327,Z2327⟩,⟨(R u127 Z3163 127),(R Z6552 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z580,(R Z4209 u84 84),(R Z7639 u94 94),Z580⟩,⟨(R Z1627 u24 24),(R Z5064 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5644,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3317,(R (R (R Z6786 u40 40) u85 85) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z4639,(R Z7746 u118 118),(R u79 Z750 79)⟩,⟨Z1854,Z5186,Z1854,Z1854⟩,⟨(R u124 Z2687 124),Z5787,(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3519,(R (R (R Z6944 u70 70) u85 85) u118 118),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R (R Z6989 u70 70) u94 94),(R u1 Z15 1)⟩,⟨(R u79 Z788 79),(R Z4747 u76 76),(R (R Z7778 u40 40) u104 104),(R u79 Z788 79)⟩,⟨Z1912,(R Z5227 u84 84),Z1912,Z1912⟩,⟨Z2806,Z5867,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z199 1),Z3738,(R (R Z7138 u40 40) u104 104),(R u1 Z199 1)⟩,⟨Z1256,Z4867,Z1256,Z1256⟩,⟨(R u106 Z2179 106),Z5430,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u124 Z3006 124),(R Z6302 u85 85),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z450 65),Z3995,(R (R Z7484 u85 85) u118 118),(R u65 Z450 65)⟩,⟨Z1406,(R Z4992 u76 76),Z1406,Z1406⟩,⟨Z2362,Z5545,Z2362,Z2362⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R (R Z6635 u40 40) u104 104) u108 108),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4377,(R Z7681 u108 108),(R u79 Z657 79)⟩,⟨Z1735,Z5104,Z1735,Z1735⟩,⟨(R u113 Z2534 113),Z5708,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R (R Z6837 u94 94) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7010 u70 70),(R u1 Z39 1)⟩,⟨Z940,(R Z4773 u84 84),(R Z7815 u118 118),Z940⟩,⟨Z1942,(R Z5250 u84 84),Z1942,Z1942⟩,⟨Z2855,Z6008,Z2855,Z2855⟩⟩,⟨⟨(R Z272 u22 22),Z3767,(R Z7321 u94 94),(R Z272 u22 22)⟩,⟨Z1289,(R Z4913 u76 76),Z1289,Z1289⟩,⟨Z2199,Z5461,Z2199,Z2199⟩,⟨(R u127 Z3061 127),(R Z6444 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,(R Z4079 u76 76),(R (R Z7586 u94 94) u118 118),Z491⟩,⟨Z1470,(R Z5015 u76 76),Z1470,Z1470⟩,⟨Z2384,Z5573,Z2384,Z2384⟩,⟨(R u127 Z3251 127),(R Z6676 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,Z4519,(R Z7704 u94 94),Z695⟩,⟨Z1797,Z5134,Z1797,Z1797⟩,⟨Z2594,Z5729,Z2594,Z2594⟩,⟨Z3418,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R (R Z7030 u70 70) u108 108),(R u65 Z116 65)⟩,⟨(R Z995 u24 24),Z4810,(R (R (R Z7832 u40 40) u104 104) u118 118),(R Z995 u24 24)⟩,⟨(R Z1999 u40 40),(R Z5274 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2927 49),(R (R (R Z6075 u40 40) u70 70) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3827,(R (R Z7379 u40 40) u104 104),(R u79 Z341 79)⟩,⟨(R u82 Z1323 82),(R (R Z4933 u76 76) u84 84),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2251,Z5496,Z2251,Z2251⟩,⟨(R u63 Z3125 63),(R Z6512 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4123 u84 84),(R (R Z7617 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1519,(R Z5047 u76 76),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5605,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6730 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4560,(R Z7727 u94 94),(R u15 Z735 15)⟩,⟨Z1826,Z5156,Z1826,Z1826⟩,⟨Z2647,Z5764,Z2647,Z2647⟩,⟨Z3465,(R (R Z6899 u70 70) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z158,Z3688,(R Z7102 u108 108),Z158⟩,⟨(R Z1181 u85 85),Z4840,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z2107 u42 42),(R Z5303 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2983,(R (R Z6144 u40 40) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R (R Z7451 u85 85) u118 118),(R u1 Z408 1)⟩,⟨Z1371,(R Z4969 u76 76),Z1371,Z1371⟩,⟨Z2338,Z5520,Z2338,Z2338⟩,⟨Z3175,(R (R Z6575 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z587,(R Z4215 u84 84),(R (R Z7645 u40 40) u104 104),Z587⟩,⟨(R Z1631 u24 24),(R Z5069 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2509 49),Z5654,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R Z6807 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z754 79),Z4692,(R (R Z7750 u40 40) u104 104),(R u79 Z754 79)⟩,⟨(R Z1867 u104 104),(R Z5208 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2706 49),Z5803,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R Z6962 u70 70),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,(R (R (R Z6994 u40 40) u70 70) u104 104),(R u65 Z21 65)⟩,⟨(R Z810 u76 76),Z4753,(R Z7788 u108 108),(R Z810 u76 76)⟩,⟨Z1919,(R Z5232 u84 84),Z1919,Z1919⟩,⟨(R u63 Z2815 63),(R Z5934 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3745,(R Z7150 u118 118),(R u1 Z213 1)⟩,⟨Z1262,Z4873,Z1262,Z1262⟩,⟨(R (R u106 Z2183 106) u108 108),Z5437,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3018,(R (R (R Z6322 u40 40) u85 85) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z460,Z4009,Z7568,Z460⟩,⟨(R Z1420 u60 60),(R Z4999 u76 76),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R Z2369 u42 42),Z5550,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z6640 u40 40) u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z669,Z4387,(R Z7688 u94 94),Z669⟩,⟨(R u106 Z1752 106),Z5109,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2542 49),Z5713,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3376,(R (R Z6841 u40 40) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R Z7015 u70 70),(R u65 Z63 65)⟩,⟨Z963,(R Z4779 u84 84),(R (R Z7820 u40 40) u104 104),Z963⟩,⟨(R Z1948 u40 40),(R Z5258 u84 84),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6032 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3774,(R Z7338 u108 108),(R u15 Z305 15)⟩,⟨Z1295,(R Z4918 u76 76),Z1295,Z1295⟩,⟨Z2211,Z5469,Z2211,Z2211⟩,⟨(R u124 Z3101 124),Z6460,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4085 u76 76),(R (R Z7598 u40 40) u104 104),(R u106 Z503 106)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5020 u76 76),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2389,Z5578,Z2389,Z2389⟩,⟨(R u127 Z3255 127),Z6700,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4529,(R Z7708 u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1801,Z5139,Z1801,Z1801⟩,⟨(R u49 Z2606 49),Z5740,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3434,Z6873,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R Z7035 u70 70),(R u65 Z127 65)⟩,⟨(R Z1045 u22 22),Z4815,(R (R Z7848 u108 108) u118 118),(R Z1045 u22 22)⟩,⟨Z2022,(R Z5280 u84 84),Z2022,Z2022⟩,⟨(R u113 Z2940 113),(R (R Z6096 u70 70) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z3831,(R Z7389 u108 108),Z353⟩,⟨(R Z1337 u94 94),(R Z4953 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2268 u42 42) u60 60),Z5502,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u63 Z3137 63),(R (R Z6528 u94 94) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4151,(R Z7628 u118 118),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5053 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,Z5613,Z2454,Z2454⟩,⟨(R u127 Z3292 127),Z6745,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4577,(R (R Z7732 u94 94) u118 118),(R u79 Z742 79)⟩,⟨Z1833,Z5161,Z1833,Z1833⟩,⟨Z2666,Z5775,Z2666,Z2666⟩,⟨Z3501,(R Z6928 u70 70),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z163,Z3703,Z7117,Z163⟩,⟨(R u88 Z1216 88),Z4850,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2113 106),(R Z5309 u84 84),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2989 u42 42) u60 60),Z6168,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z420 1),Z3879,(R Z7460 u85 85),(R u1 Z420 1)⟩,⟨Z1389,(R Z4974 u76 76),Z1389,Z1389⟩,⟨Z2342,Z5528,Z2342,Z2342⟩,⟨Z3186,Z6600,Z3186,Z3186⟩⟩,⟨⟨Z618,(R Z4232 u84 84),(R (R Z7660 u40 40) u104 104),Z618⟩,⟨Z1659,Z5089,Z1659,Z1659⟩,⟨(R u49 Z2514 49),Z5663,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z6816 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R Z4733 u76 76),(R Z7757 u118 118),(R u15 Z759 15)⟩,⟨Z1871,(R Z5212 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z5808,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z6970 u70 70),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R (R Z6982 u70 70) u94 94),(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R Z4739 u76 76),(R Z7764 u118 118),(R u15 Z764 15)⟩,⟨Z1899,(R Z5219 u84 84),Z1899,Z1899⟩,⟨Z2764,Z5824,Z2764,Z2764⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3725,(R Z7124 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4856,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,Z5421,Z2135,Z2135⟩,⟨(R u124 Z2995 124),Z6260,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3934,(R (R (R Z7471 u40 40) u85 85) u104 104),(R u65 Z434 65)⟩,⟨Z1395,(R Z4980 u76 76),Z1395,Z1395⟩,⟨Z2348,Z5534,Z2348,Z2348⟩,⟨Z3198,(R Z6622 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z632 15),(R Z4243 u84 84),(R (R Z7670 u40 40) u104 104),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5096,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z5676,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3335,(R Z6829 u94 94),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R (R Z6999 u70 70) u118 118),(R u65 Z28 65)⟩,⟨(R u86 (R u82 Z908 82) 86),Z4759,(R (R Z7800 u40 40) u104 104),(R u86 (R u82 Z908 82) 86)⟩,⟨Z1929,(R Z5238 u84 84),Z1929,Z1929⟩,⟨(R u127 Z2840 127),Z5984,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z251,Z3759,(R (R (R Z7156 u40 40) u104 104) u118 118),Z251⟩,⟨Z1271,(R Z4906 u76 76),Z1271,Z1271⟩,⟨(R (R u106 Z2188 106) u108 108),Z5448,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3037 63),(R Z6408 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z473,(R Z4052 u76 76),Z7577,Z473⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5006 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2376,Z5556,Z2376,Z2376⟩,⟨(R u63 Z3238 63),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z688,Z4456,(R Z7694 u94 94),Z688⟩,⟨Z1770,Z5116,Z1770,Z1770⟩,⟨(R u49 Z2549 49),Z5720,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R Z6851 u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3637,(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u82 (R u65 Z71 65) 82)⟩,⟨Z978,Z4800,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),Z978⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5264 u84 84),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u88 Z2903 88),(R (R Z6058 u70 70) u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z317 15),Z3810,(R (R Z7351 u94 94) u118 118),(R u15 Z317 15)⟩,⟨Z1307,(R (R Z4925 u76 76) u84 84),Z1307,Z1307⟩,⟨(R Z2236 u108 108),Z5476,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z6476 u108 108),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4104 u76 76),(R Z7610 u118 118),(R u15 Z513 15)⟩,⟨Z1504,(R Z5026 u76 76),Z1504,Z1504⟩,⟨Z2394,Z5587,Z2394,Z2394⟩,⟨(R u127 Z3260 127),(R Z6721 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4540,(R (R (R Z7715 u40 40) u94 94) u104 104),(R (R Z723 u70 70) u94 94)⟩,⟨Z1814,Z5145,Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z5747,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3455,(R Z6879 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R Z7076 u85 85),Z141⟩,⟨(R Z1150 u24 24),Z4821,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2029,(R Z5287 u84 84),Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6124,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3847,(R (R (R Z7427 u40 40) u85 85) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1351,(R Z4958 u76 76),Z1351,Z1351⟩,⟨Z2318,Z5510,Z2318,Z2318⟩,⟨(R u127 Z3153 127),(R (R Z6543 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z574,(R Z4199 u84 84),(R (R (R Z7636 u40 40) u94 94) u104 104),Z574⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5061 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2478 u40 40),Z5622,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6774 u108 108),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4608,(R (R Z7741 u40 40) u104 104),(R u79 Z747 79)⟩,⟨(R Z1844 u40 40),Z5179,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u124 Z2678 124),Z5782,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3512,(R (R Z6936 u70 70) u85 85),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R (R Z6986 u70 70) u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R Z4743 u76 76),(R Z7774 u118 118),(R u15 Z768 15)⟩,⟨Z1906,(R Z5224 u84 84),Z1906,Z1906⟩,⟨(R Z2777 u22 22),Z5859,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3733,(R (R Z7130 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1241,Z4863,Z1241,Z1241⟩,⟨(R u106 Z2170 106),Z5426,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u124 (R u106 Z3003 106) 124),(R Z6276 u108 108),(R u124 (R u106 Z3003 106) 124),(R u124 (R u106 Z3003 106) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3981 u84 84),(R (R Z7480 u85 85) u108 108),(R u65 Z446 65)⟩,⟨Z1400,(R Z4988 u76 76),Z1400,Z1400⟩,⟨Z2356,Z5539,Z2356,Z2356⟩,⟨Z3209,(R (R Z6631 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),Z4332,(R Z7678 u108 108),(R u79 Z647 79)⟩,⟨Z1712,Z5101,Z1712,Z1712⟩,⟨(R u113 Z2530 113),Z5701,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,(R (R Z6834 u94 94) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3602,(R (R Z7007 u70 70) u118 118),Z35⟩,⟨Z924,(R Z4770 u84 84),(R Z7809 u108 108),Z924⟩,⟨Z1933,(R Z5247 u84 84),Z1933,Z1933⟩,⟨(R u127 Z2849 127),Z5996,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3763,(R Z7168 u118 118),(R Z268 u22 22)⟩,⟨(R Z1286 u81 81),(R Z4910 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2193,Z5458,Z2193,Z2193⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6424 u40 40) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4064 u76 76),(R (R (R Z7581 u40 40) u94 94) u104 104),(R Z483 u42 42)⟩,⟨Z1456,(R Z5011 u76 76),Z1456,Z1456⟩,⟨(R u106 Z2381 106),Z5563,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3248 127),(R (R Z6652 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z692,Z4513,(R (R (R Z7698 u40 40) u94 94) u104 104),Z692⟩,⟨Z1788,Z5127,Z1788,Z1788⟩,⟨(R u113 Z2575 113),Z5726,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R (R (R Z6864 u40 40) u104 104) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R (R Z7027 u70 70) u108 108),(R u1 Z92 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z4807,(R (R Z7829 u40 40) u104 104),(R (R Z991 u18 18) u24 24)⟩,⟨Z1977,(R Z5271 u84 84),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z6070 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3817,(R Z7372 u108 108),(R u79 Z331 79)⟩,⟨Z1317,(R (R Z4929 u76 76) u84 84),Z1317,Z1317⟩,⟨Z2241,Z5485,Z2241,Z2241⟩,⟨(R u124 (R Z3122 u108 108) 124),(R Z6500 u94 94),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4112 u76 76),(R (R Z7614 u40 40) u104 104),(R u15 Z524 15)⟩,⟨Z1512,(R Z5042 u76 76),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5602,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R Z6727 u70 70),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4551,(R (R Z7724 u94 94) u108 108),(R u15 Z729 15)⟩,⟨Z1820,Z5152,Z1820,Z1820⟩,⟨(R u113 Z2634 113),Z5757,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3462,(R Z6891 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z153,Z3683,Z7098,Z153⟩,⟨(R u88 Z1161 88),Z4835,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2102,(R Z5299 u84 84),Z2102,Z2102⟩,⟨Z2961,Z6136,Z2961,Z2961⟩⟩,⟨⟨(R u88 Z396 88),Z3861,(R (R (R (R Z7437 u40 40) u85 85) u94 94) u104 104),(R u88 Z396 88)⟩,⟨Z1366,(R Z4966 u76 76),Z1366,Z1366⟩,⟨Z2328,Z5516,Z2328,Z2328⟩,⟨(R u127 Z3164 127),(R Z6564 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z581,(R Z4211 u84 84),(R Z7640 u94 94),Z581⟩,⟨(R Z1628 u24 24),(R Z5065 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2503 u108 108),Z5649,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3318,(R Z6790 u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),Z4676,Z7747,(R u79 Z751 79)⟩,⟨Z1860,Z5187,Z1860,Z1860⟩,⟨(R u124 Z2690 124),Z5792,(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3521,(R (R Z6945 u70 70) u85 85),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,(R (R (R Z6990 u70 70) u94 94) u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),(R Z4748 u76 76),(R (R Z7779 u40 40) u104 104),(R u79 Z792 79)⟩,⟨Z1913,(R Z5229 u84 84),Z1913,Z1913⟩,⟨(R u63 Z2808 63),Z5870,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R (R Z7145 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1257,Z4868,Z1257,Z1257⟩,⟨(R u106 Z2180 106),Z5431,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u124 (R u106 Z3007 106) 124),(R (R Z6306 u85 85) u94 94),(R u124 (R u106 Z3007 106) 124),(R u124 (R u106 Z3007 106) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4005,(R (R Z7486 u85 85) u118 118),(R u65 Z452 65)⟩,⟨Z1408,(R Z4993 u76 76),Z1408,Z1408⟩,⟨Z2363,Z5546,Z2363,Z2363⟩,⟨(R Z3226 u94 94),(R (R (R Z6636 u40 40) u104 104) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4379,(R Z7683 u118 118),(R u79 Z658 79)⟩,⟨(R Z1736 u42 42),Z5105,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2535 113),Z5709,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R Z6838 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R Z7011 u70 70) u108 108),(R u1 Z40 1)⟩,⟨Z941,(R Z4774 u84 84),(R Z7817 u118 118),Z941⟩,⟨Z1943,(R Z5254 u84 84),Z1943,Z1943⟩,⟨Z2859,(R Z6012 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z273 u22 22),Z3769,(R (R Z7325 u40 40) u104 104),(R Z273 u22 22)⟩,⟨Z1291,(R Z4915 u76 76),Z1291,Z1291⟩,⟨Z2204,Z5463,Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z6448,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4080 u76 76),(R Z7587 u94 94),(R u106 Z492 106)⟩,⟨Z1471,(R Z5016 u76 76),Z1471,Z1471⟩,⟨(R u106 Z2385 106),Z5574,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3252 127),(R (R Z6684 u108 108) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,Z4520,(R (R (R Z7705 u40 40) u94 94) u104 104),Z697⟩,⟨Z1798,Z5135,Z1798,Z1798⟩,⟨(R u49 Z2596 49),Z5731,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R (R Z6868 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,(R Z7031 u70 70),(R u65 Z117 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4812,(R (R Z7835 u108 108) u118 118),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2001 u40 40),(R Z5276 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2929 49),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3828,(R (R Z7380 u40 40) u104 104),(R u79 Z343 79)⟩,⟨(R u82 Z1328 82),(R (R Z4934 u76 76) u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2260,Z5498,Z2260,Z2260⟩,⟨(R u63 Z3127 63),(R (R Z6516 u94 94) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4131,(R Z7621 u118 118),(R u79 Z551 79)⟩,⟨(R Z1525 u22 22),(R Z5048 u76 76),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5607,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R Z6737 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4568,(R (R Z7728 u94 94) u118 118),(R u15 Z736 15)⟩,⟨Z1827,Z5157,Z1827,Z1827⟩,⟨Z2654,Z5765,Z2654,Z2654⟩,⟨Z3467,(R (R Z6921 u70 70) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3697,(R Z7107 u94 94),Z159⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4846,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2108 u42 42),(R Z5304 u84 84),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R (R Z2986 u42 42) u60 60),Z6148,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z411 1),Z3874,(R (R (R Z7454 u40 40) u85 85) u104 104),(R u1 Z411 1)⟩,⟨Z1376,(R Z4970 u76 76),Z1376,Z1376⟩,⟨Z2339,Z5521,Z2339,Z2339⟩,⟨Z3177,(R (R Z6576 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z588,(R Z4216 u84 84),(R Z7647 u108 108),Z588⟩,⟨(R u88 Z1649 88),(R Z5070 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2510 49),Z5659,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3322,(R (R Z6811 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z755 79),Z4696,(R (R Z7751 u40 40) u104 104),(R u79 Z755 79)⟩,⟨(R Z1868 u108 108),(R Z5209 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2707 49),Z5804,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R Z6963 u70 70),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R Z6995 u70 70),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4754,(R (R Z7789 u108 108) u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1920,(R Z5234 u84 84),Z1920,Z1920⟩,⟨(R u63 Z2824 63),(R Z5956 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3746,(R (R Z7152 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1264,Z4891,Z1264,Z1264⟩,⟨(R (R u106 Z2184 106) u108 108),Z5439,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3030 63),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z462,Z4011,(R (R Z7571 u40 40) u104 104),Z462⟩,⟨Z1421,(R Z5001 u76 76),Z1421,Z1421⟩,⟨(R Z2370 u42 42),Z5551,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z6643 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,Z4400,(R Z7689 u94 94),Z671⟩,⟨(R u106 Z1753 106),Z5110,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2543 49),Z5714,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z6843 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3620,(R (R (R Z7016 u40 40) u70 70) u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4780 u84 84),(R (R (R Z7821 u40 40) u104 104) u118 118),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z1950 u40 40),(R Z5259 u84 84),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6040 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3793,(R Z7343 u94 94),(R u15 Z308 15)⟩,⟨Z1298,(R Z4920 u76 76),Z1298,Z1298⟩,⟨Z2212,Z5470,Z2212,Z2212⟩,⟨(R u124 Z3106 124),(R (R Z6466 u40 40) u104 104),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4087 u76 76),(R Z7603 u118 118),(R u106 Z504 106)⟩,⟨(R Z1496 u94 94),(R Z5021 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2390,Z5580,Z2390,Z2390⟩,⟨(R u127 Z3256 127),(R Z6712 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4532,(R (R Z7710 u94 94) u118 118),(R Z719 u70 70)⟩,⟨Z1808,Z5140,Z1808,Z1808⟩,⟨(R u49 Z2609 49),Z5742,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3436,(R Z6874 u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R (R Z7036 u70 70) u118 118),(R u65 Z128 65)⟩,⟨(R Z1046 u22 22),Z4816,(R Z7849 u118 118),(R Z1046 u22 22)⟩,⟨(R Z2024 u104 104),(R Z5281 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6100 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z3832,(R (R Z7390 u108 108) u118 118),Z354⟩,⟨Z1341,(R Z4954 u76 76),Z1341,Z1341⟩,⟨Z2295,Z5503,Z2295,Z2295⟩,⟨(R u63 Z3138 63),(R Z6530 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4152,(R Z7630 u118 118),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5055 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2467,Z5614,Z2467,Z2467⟩,⟨(R u127 Z3293 127),(R Z6746 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4579,Z7733,(R u79 Z743 79)⟩,⟨Z1834,Z5162,Z1834,Z1834⟩,⟨(R Z2668 u60 60),Z5776,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3505,(R Z6931 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z164,Z3704,(R Z7118 u94 94),Z164⟩,⟨(R u88 Z1217 88),Z4851,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u106 Z2115 106),(R Z5311 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2990 u42 42),Z6244,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z421 1),Z3880,(R Z7462 u85 85),(R u1 Z421 1)⟩,⟨Z1390,(R Z4975 u76 76),Z1390,Z1390⟩,⟨Z2343,Z5529,Z2343,Z2343⟩,⟨Z3194,(R (R Z6602 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z619 15),(R Z4237 u84 84),(R Z7662 u108 108),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z5667,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,Z6817,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4734 u76 76) u84 84),(R Z7759 u108 108),(R u15 Z760 15)⟩,⟨Z1873,(R Z5213 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2743 113),Z5810,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,(R (R Z6971 u70 70) u94 94),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R (R Z6983 u70 70) u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4740 u76 76),(R Z7766 u118 118),(R u15 Z765 15)⟩,⟨Z1900,(R Z5221 u84 84),Z1900,Z1900⟩,⟨Z2767,Z5836,Z2767,Z2767⟩⟩,⟨⟨(R Z189 u76 76),Z3726,(R (R Z7126 u94 94) u118 118),(R Z189 u76 76)⟩,⟨Z1235,Z4858,Z1235,Z1235⟩,⟨(R u106 Z2167 106),Z5422,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2998,(R (R Z6266 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z437 65),(R Z3973 u76 76),(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R u65 Z437 65)⟩,⟨Z1396,(R Z4981 u76 76),Z1396,Z1396⟩,⟨Z2350,Z5536,Z2350,Z2350⟩,⟨Z3199,Z6626,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z634 15),(R Z4249 u84 84),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5097,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),Z5677,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3341,(R Z6830 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7000 u70 70),(R u65 Z30 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4765,(R (R (R Z7801 u40 40) u104 104) u118 118),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1930,(R Z5243 u84 84),Z1930,Z1930⟩,⟨(R u127 Z2841 127),(R Z5986 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z258,Z3760,(R (R Z7157 u40 40) u104 104),Z258⟩,⟨(R Z1282 u81 81),(R Z4907 u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2189,Z5450,Z2189,Z2189⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6412,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z480,(R (R Z4053 u76 76) u84 84),(R Z7578 u94 94),Z480⟩,⟨Z1447,(R Z5007 u76 76),Z1447,Z1447⟩,⟨Z2377,Z5558,Z2377,Z2377⟩,⟨(R u63 Z3241 63),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z689,Z4472,(R (R Z7695 u94 94) u118 118),Z689⟩,⟨Z1783,Z5118,Z1783,Z1783⟩,⟨(R u113 Z2569 113),Z5721,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,(R Z6854 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R (R (R Z7021 u40 40) u70 70) u104 104),Z88⟩,⟨Z979,Z4802,(R (R (R Z7826 u40 40) u104 104) u108 108),Z979⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5265 u84 84),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6060 u70 70) u94 94),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z318 15),Z3813,(R (R Z7355 u40 40) u104 104),(R u15 Z318 15)⟩,⟨(R Z1310 u18 18),(R (R Z4926 u76 76) u84 84),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2237 u108 108),Z5477,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3119 124),(R Z6488 u118 118),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4108 u76 76),Z7611,(R u15 Z517 15)⟩,⟨Z1506,(R Z5028 u76 76),Z1506,Z1506⟩,⟨Z2398,Z5589,Z2398,Z2398⟩,⟨(R u127 Z3261 127),(R Z6723 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4541,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),(R u15 Z726 15)⟩,⟨Z1815,Z5147,Z1815,Z1815⟩,⟨(R u113 Z2624 113),Z5749,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3456,(R Z6881 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z146,Z3675,Z7095,Z146⟩,⟨(R Z1151 u24 24),Z4822,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,(R Z5288 u84 84),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R Z6126 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3848,(R (R Z7429 u85 85) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,(R Z4962 u76 76),Z1356,Z1356⟩,⟨Z2319,Z5511,Z2319,Z2319⟩,⟨(R u127 Z3154 127),(R (R Z6544 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z576,(R Z4201 u84 84),(R Z7637 u94 94),Z576⟩,⟨Z1606,(R Z5062 u84 84),Z1606,Z1606⟩,⟨(R Z2479 u40 40),Z5624,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3298 127),(R (R Z6782 u85 85) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4628,Z7742,(R u79 Z748 79)⟩,⟨Z1847,Z5180,Z1847,Z1847⟩,⟨(R u124 Z2681 124),Z5783,(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3514,(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R (R (R Z6987 u70 70) u94 94) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z786 79),(R Z4745 u76 76),Z7775,(R u79 Z786 79)⟩,⟨Z1907,(R Z5225 u84 84),Z1907,Z1907⟩,⟨(R Z2778 u22 22),Z5861,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3735,(R Z7135 u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨Z1242,Z4864,Z1242,Z1242⟩,⟨(R u106 Z2171 106),Z5427,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3004 124),Z6292,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3983 u84 84),(R (R (R Z7481 u85 85) u108 108) u118 118),(R u65 Z447 65)⟩,⟨Z1402,(R Z4990 u76 76),Z1402,Z1402⟩,⟨Z2357,Z5541,Z2357,Z2357⟩,⟨Z3215,(R (R Z6632 u40 40) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),Z4348,(R Z7679 u108 108),(R u79 Z648 79)⟩,⟨(R Z1733 u42 42),Z5102,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2531 113),Z5704,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R Z6835 u94 94),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7008 u70 70),(R u1 Z36 1)⟩,⟨Z935,(R Z4771 u84 84),(R Z7811 u108 108),Z935⟩,⟨Z1934,(R Z5248 u84 84),Z1934,Z1934⟩,⟨(R u127 Z2850 127),(R (R Z6003 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3764,(R Z7170 u118 118),(R Z270 u22 22)⟩,⟨(R Z1287 u81 81),(R Z4911 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2197,Z5459,Z2197,Z2197⟩,⟨(R u127 Z3056 127),Z6428,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4068 u76 76),(R (R Z7583 u94 94) u108 108),(R Z484 u42 42)⟩,⟨Z1464,(R Z5012 u76 76),Z1464,Z1464⟩,⟨Z2382,Z5565,Z2382,Z2382⟩,⟨(R u127 Z3249 127),(R Z6656 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z693,Z4516,(R Z7701 u94 94),Z693⟩,⟨Z1789,Z5128,Z1789,Z1789⟩,⟨(R u113 (R u82 Z2576 82) 113),Z5727,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3413,(R (R Z6865 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R (R Z7028 u70 70) u108 108),(R u1 Z104 1)⟩,⟨(R (R Z992 u18 18) u24 24),Z4808,(R (R (R Z7830 u40 40) u104 104) u118 118),(R (R Z992 u18 18) u24 24)⟩,⟨Z1990,(R Z5272 u84 84),Z1990,Z1990⟩,⟨(R u49 Z2921 49),(R Z6072 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,(R (R Z7377 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1318,(R (R Z4931 u76 76) u84 84),Z1318,Z1318⟩,⟨Z2247,Z5487,Z2247,Z2247⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4120 u76 76),(R (R Z7615 u40 40) u104 104),(R u15 Z530 15)⟩,⟨Z1513,(R Z5044 u76 76),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5603,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6728 u70 70),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4552,(R (R (R Z7725 u94 94) u108 108) u118 118),(R u15 Z731 15)⟩,⟨Z1821,Z5153,Z1821,Z1821⟩,⟨(R u113 Z2635 113),Z5758,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3463,(R Z6893 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z154,Z3684,Z7099,Z154⟩,⟨(R u88 Z1162 88),Z4838,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2104 u42 42),(R Z5300 u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2965,Z6138,Z2965,Z2965⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3866,(R (R Z7440 u85 85) u94 94),(R (R Z401 u70 70) u104 104)⟩,⟨Z1369,(R Z4967 u76 76),Z1369,Z1369⟩,⟨Z2329,Z5517,Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z6568,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z585,(R Z4212 u84 84),(R (R Z7641 u94 94) u118 118),Z585⟩,⟨Z1629,(R Z5067 u84 84),Z1629,Z1629⟩,⟨(R Z2504 u104 104),Z5651,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3319,(R (R Z6791 u85 85) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),Z4680,(R (R Z7748 u40 40) u104 104),(R u79 Z752 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5189,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2696 u84 84),Z5793,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3522,(R Z6959 u70 70),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R Z6992 u70 70),(R u65 Z19 65)⟩,⟨(R u79 Z793 79),(R Z4750 u76 76),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u79 Z793 79)⟩,⟨Z1917,(R Z5230 u84 84),Z1917,Z1917⟩,⟨(R u63 Z2811 63),Z5874,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,Z7146,(R u1 Z201 1)⟩,⟨Z1259,Z4870,Z1259,Z1259⟩,⟨(R u106 Z2181 106),Z5434,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3009,(R (R Z6308 u85 85) u94 94),Z3009,Z3009⟩⟩,⟨⟨Z455,Z4007,(R (R Z7488 u85 85) u118 118),Z455⟩,⟨Z1411,(R Z4997 u76 76),Z1411,Z1411⟩,⟨Z2364,Z5547,Z2364,Z2364⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z6638 u40 40) u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4380,Z7684,(R u79 Z659 79)⟩,⟨(R Z1737 u42 42),Z5106,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2537 113),Z5711,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,Z6839,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R Z7012 u70 70),(R u1 Z42 1)⟩,⟨Z960,(R Z4775 u84 84),(R (R (R Z7818 u40 40) u104 104) u108 108),Z960⟩,⟨Z1944,(R Z5255 u84 84),Z1944,Z1944⟩,⟨Z2860,Z6016,Z2860,Z2860⟩⟩,⟨⟨Z300,Z3771,(R Z7332 u94 94),Z300⟩,⟨Z1292,(R Z4916 u76 76),Z1292,Z1292⟩,⟨Z2205,Z5464,Z2205,Z2205⟩,⟨(R u127 Z3063 127),(R Z6452 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4081 u76 76),(R (R Z7590 u40 40) u104 104),(R u106 Z495 106)⟩,⟨Z1492,(R Z5017 u76 76),Z1492,Z1492⟩,⟨(R u106 Z2386 106),Z5576,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3253 127),(R Z6688 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z704,Z4521,(R Z7706 u94 94),Z704⟩,⟨Z1799,Z5137,Z1799,Z1799⟩,⟨(R u49 Z2597 49),Z5738,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,(R Z6869 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R (R Z7032 u70 70) u118 118),(R u65 Z118 65)⟩,⟨Z1038,Z4813,(R (R Z7844 u108 108) u118 118),Z1038⟩,⟨(R Z2002 u40 40),(R Z5277 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2930 49),(R Z6080 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u79 Z344 79)⟩,⟨(R u82 Z1329 82),(R (R Z4936 u76 76) u84 84),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z2263 u42 42) u60 60),Z5499,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u63 Z3128 63),(R Z6518 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4148,(R (R Z7625 u108 108) u118 118),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5050 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5608,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z6741 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4572,(R Z7729 u94 94),(R u15 Z738 15)⟩,⟨Z1828,Z5159,Z1828,Z1828⟩,⟨Z2660,Z5767,Z2660,Z2660⟩,⟨Z3498,(R (R (R Z6925 u40 40) u70 70) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z160,Z3699,(R (R Z7111 u40 40) u104 104),Z160⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4848,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2110 106),(R Z5306 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2987 u60 60),(R Z6152 u108 108),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R Z7455 u85 85),(R u1 Z414 1)⟩,⟨Z1382,(R Z4971 u76 76),Z1382,Z1382⟩,⟨Z2340,Z5522,Z2340,Z2340⟩,⟨Z3182,Z6580,Z3182,Z3182⟩⟩,⟨⟨Z590,(R Z4217 u84 84),(R (R Z7653 u40 40) u104 104),Z590⟩,⟨(R u88 Z1650 88),(R Z5072 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2511 49),Z5660,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,Z6812,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z757 79),Z4712,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u79 Z757 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5210 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u49 Z2713 49),Z5806,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3539,(R (R (R Z6964 u40 40) u70 70) u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3587,(R (R Z6996 u70 70) u108 108),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4756,(R Z7796 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1922,(R Z5235 u84 84),Z1922,Z1922⟩,⟨(R u63 Z2826 63),Z5960,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3747,(R (R (R Z7153 u40 40) u104 104) u108 108),(R u65 Z238 65)⟩,⟨Z1265,Z4895,Z1265,Z1265⟩,⟨(R (R u106 Z2185 106) u108 108),Z5440,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3031 63),(R (R Z6344 u85 85) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z465,Z4012,(R Z7573 u108 108),Z465⟩,⟨(R u124 Z1424 124),(R Z5002 u76 76),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2372,Z5553,Z2372,Z2372⟩,⟨(R u63 Z3233 63),(R (R Z6644 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z676,Z4408,(R (R (R Z7690 u40 40) u94 94) u104 104),Z676⟩,⟨(R u106 Z1756 106),Z5111,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2544 49),Z5716,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z6844,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4781 u84 84),(R (R Z7822 u40 40) u104 104),(R (R Z965 u81 81) u84 84)⟩,⟨Z1955,(R Z5260 u84 84),Z1955,Z1955⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6044 u70 70) u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3794,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u15 Z309 15)⟩,⟨Z1300,(R (R Z4922 u76 76) u84 84),Z1300,Z1300⟩,⟨Z2214,Z5472,Z2214,Z2214⟩,⟨(R u124 Z3108 124),(R (R Z6468 u40 40) u104 104),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4088 u76 76),Z7604,(R u106 Z505 106)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5023 u76 76),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u106 Z2391 106),Z5581,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3257 127),(R Z6713 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4536,(R (R (R Z7712 u40 40) u94 94) u104 104),(R Z720 u94 94)⟩,⟨Z1809,Z5142,Z1809,Z1809⟩,⟨(R u49 Z2610 49),Z5743,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R Z6875 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R (R Z7061 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R Z1048 u22 22),Z4817,(R Z7851 u118 118),(R Z1048 u22 22)⟩,⟨(R Z2025 u104 104),(R Z5282 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),Z6108,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z364,Z3842,(R Z7411 u85 85),Z364⟩,⟨Z1343,(R Z4955 u76 76),Z1343,Z1343⟩,⟨Z2300,Z5505,Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z6532 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z567,Z4168,(R Z7633 u94 94),Z567⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5058 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2475 u40 40),Z5616,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3294 127),Z6767,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4580,(R (R Z7734 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1838,Z5164,Z1838,Z1838⟩,⟨Z2670,Z5778,Z2670,Z2670⟩,⟨Z3506,(R (R Z6933 u70 70) u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z165,Z3706,(R Z7120 u94 94),Z165⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4853,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2116 106),Z5418,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2991 u42 42) u60 60),Z6248,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z423 1),Z3881,(R (R (R Z7468 u40 40) u85 85) u104 104),(R u1 Z423 1)⟩,⟨Z1392,(R Z4976 u76 76),Z1392,Z1392⟩,⟨Z2344,Z5531,Z2344,Z2344⟩,⟨Z3195,(R (R Z6603 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),(R Z4239 u84 84),(R (R Z7667 u40 40) u104 104),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2518 49),Z5668,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R Z6818 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),(R Z4736 u76 76),(R Z7760 u108 108),(R u15 Z761 15)⟩,⟨Z1886,(R Z5214 u84 84),Z1886,Z1886⟩,⟨(R (R Z2750 u85 85) u118 118),Z5811,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3553,(R (R (R Z6975 u40 40) u70 70) u104 104),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,(R (R Z6984 u70 70) u94 94),(R u1 Z6 1)⟩,⟨(R u15 Z766 15),(R Z4741 u76 76),(R Z7768 u118 118),(R u15 Z766 15)⟩,⟨Z1901,(R Z5222 u84 84),Z1901,Z1901⟩,⟨(R Z2775 u22 22),Z5853,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z190 u84 84),Z3729,(R Z7127 u94 94),(R Z190 u84 84)⟩,⟨Z1236,Z4859,Z1236,Z1236⟩,⟨(R u106 Z2168 106),Z5423,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z3001 106),(R (R Z6268 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3975 u76 76),(R (R (R Z7473 u40 40) u85 85) u104 104),(R u65 Z440 65)⟩,⟨Z1397,(R Z4982 u76 76),Z1397,Z1397⟩,⟨Z2351,Z5537,Z2351,Z2351⟩,⟨Z3200,Z6628,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z645 79),(R Z4251 u84 84),(R (R Z7672 u40 40) u104 104),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5098,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),Z5679,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R (R Z6832 u40 40) u94 94) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7001 u70 70),(R u65 Z32 65)⟩,⟨Z917,Z4767,(R Z7803 u108 108),Z917⟩,⟨Z1931,(R Z5244 u84 84),Z1931,Z1931⟩,⟨(R u127 Z2846 127),(R Z5988 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z260,Z3761,(R (R Z7165 u108 108) u118 118),Z260⟩,⟨(R Z1283 u81 81),(R Z4908 u76 76),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2191,Z5454,Z2191,Z2191⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6416,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4055 u76 76) u84 84),(R Z7579 u94 94),(R Z481 u42 42)⟩,⟨Z1452,(R Z5008 u76 76),Z1452,Z1452⟩,⟨(R u106 Z2379 106),Z5560,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3245 63),(R (R Z6650 u40 40) u104 104),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z690,Z4492,(R Z7696 u94 94),Z690⟩,⟨Z1786,Z5123,Z1786,Z1786⟩,⟨(R u113 Z2570 113),Z5722,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,(R Z6861 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7024 u70 70),(R u1 Z90 1)⟩,⟨Z980,Z4803,(R (R Z7827 u40 40) u104 104),Z980⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z5267 u84 84),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨Z2912,(R Z6064 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z3814,(R Z7357 u108 108),(R u15 Z320 15)⟩,⟨(R Z1314 u18 18),(R (R Z4927 u76 76) u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2238 u108 108),Z5478,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6492,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4109 u76 76),(R (R Z7612 u40 40) u104 104),(R u15 Z518 15)⟩,⟨Z1507,(R Z5033 u76 76),Z1507,Z1507⟩,⟨Z2401,Z5598,Z2401,Z2401⟩,⟨(R u127 Z3263 127),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4544,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u15 Z727 15)⟩,⟨Z1817,Z5148,Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z5751,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3458,(R Z6883 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z147,Z3680,(R Z7096 u94 94),Z147⟩,⟨(R Z1153 u24 24),Z4823,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,(R Z5289 u84 84),Z2095,Z2095⟩,⟨(R u113 Z2956 113),(R Z6128 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3849,(R Z7430 u85 85),(R (R Z379 u24 24) u40 40)⟩,⟨Z1362,(R Z4963 u76 76),Z1362,Z1362⟩,⟨Z2326,Z5512,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6548,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R Z4203 u84 84),(R (R Z7638 u94 94) u108 108),Z579⟩,⟨Z1619,(R Z5063 u84 84),Z1619,Z1619⟩,⟨(R (R Z2501 u104 104) u108 108),Z5643,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3300 127),(R Z6783 u85 85),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4637,Z7744,(R u79 Z749 79)⟩,⟨Z1848,Z5183,Z1848,Z1848⟩,⟨(R u124 Z2684 124),Z5785,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3517,(R (R (R Z6941 u70 70) u85 85) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R (R Z6988 u70 70) u94 94),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),(R Z4746 u76 76),(R (R (R Z7777 u40 40) u104 104) u108 108),(R u79 Z787 79)⟩,⟨Z1911,(R Z5226 u84 84),Z1911,Z1911⟩,⟨(R Z2779 u22 22),Z5865,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z194,Z3737,Z7137,Z194⟩,⟨Z1254,Z4865,Z1254,Z1254⟩,⟨(R u106 Z2172 106),Z5428,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u124 (R u106 Z3005 106) 124),(R Z6300 u85 85),(R u124 (R u106 Z3005 106) 124),(R u124 (R u106 Z3005 106) 124)⟩⟩,⟨⟨(R u65 Z449 65),Z3993,(R (R Z7482 u85 85) u108 108),(R u65 Z449 65)⟩,⟨Z1405,(R Z4991 u76 76),Z1405,Z1405⟩,⟨Z2358,Z5542,Z2358,Z2358⟩,⟨(R Z3224 u118 118),(R (R (R Z6634 u40 40) u104 104) u108 108),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4356,(R (R Z7680 u108 108) u118 118),(R u79 Z656 79)⟩,⟨(R Z1734 u42 42),Z5103,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2532 113),Z5706,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,(R Z6836 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R (R (R Z7009 u40 40) u70 70) u104 104),(R u1 Z37 1)⟩,⟨Z937,(R Z4772 u84 84),(R Z7813 u118 118),Z937⟩,⟨Z1941,(R Z5249 u84 84),Z1941,Z1941⟩,⟨(R u127 Z2852 127),(R (R Z6004 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3765,(R (R (R Z7300 u40 40) u85 85) u104 104),(R Z271 u22 22)⟩,⟨Z1288,(R Z4912 u76 76),Z1288,Z1288⟩,⟨Z2198,Z5460,Z2198,Z2198⟩,⟨(R u127 Z3057 127),(R Z6432 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4077 u76 76),(R Z7584 u94 94),(R Z485 u42 42)⟩,⟨Z1469,(R Z5013 u76 76),Z1469,Z1469⟩,⟨Z2383,Z5572,Z2383,Z2383⟩,⟨(R u127 Z3250 127),Z6672,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,Z4517,(R (R Z7703 u94 94) u118 118),Z694⟩,⟨Z1796,Z5129,Z1796,Z1796⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5728,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3417,(R (R Z6866 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R (R (R Z7029 u70 70) u108 108) u118 118),(R u65 Z115 65)⟩,⟨(R (R Z993 u18 18) u24 24),Z4809,(R (R Z7831 u40 40) u104 104),(R (R Z993 u18 18) u24 24)⟩,⟨(R Z1998 u40 40),(R Z5273 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2926 49),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u79 Z340 79)⟩,⟨(R u82 Z1322 82),(R (R Z4932 u76 76) u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2249,Z5495,Z2249,Z2249⟩,⟨Z3124,(R (R (R Z6507 u40 40) u94 94) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R Z4121 u84 84),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u15 Z531 15)⟩,⟨Z1516,(R Z5046 u76 76),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5604,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z6729 u70 70) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4556,(R (R Z7726 u94 94) u108 108),(R u15 Z732 15)⟩,⟨Z1822,Z5154,Z1822,Z1822⟩,⟨(R u113 Z2636 113),Z5760,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3464,(R (R (R Z6894 u40 40) u70 70) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z155,Z3686,(R (R Z7100 u40 40) u104 104),Z155⟩,⟨(R u88 Z1165 88),Z4839,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2105 u42 42),(R Z5302 u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2972,(R (R Z6143 u40 40) u104 104),Z2972,Z2972⟩⟩,⟨⟨Z406,Z3868,(R (R (R Z7446 u40 40) u85 85) u104 104),Z406⟩,⟨Z1370,(R Z4968 u76 76),Z1370,Z1370⟩,⟨Z2330,Z5518,Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R (R Z6574 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z586,(R Z4213 u84 84),(R Z7642 u94 94),Z586⟩,⟨(R Z1630 u24 24),(R Z5068 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5653,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3320,(R Z6792 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),Z4684,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 Z753 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5191,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2700,Z5802,Z2700,Z2700⟩,⟨Z3524,(R Z6961 u70 70),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,(R Z6993 u70 70),(R u65 Z20 65)⟩,⟨(R u79 Z794 79),(R Z4751 u84 84),(R (R Z7781 u40 40) u104 104),(R u79 Z794 79)⟩,⟨Z1918,(R Z5231 u84 84),Z1918,Z1918⟩,⟨(R u63 Z2814 63),Z5930,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3742,(R Z7147 u108 108),(R u1 Z211 1)⟩,⟨Z1260,Z4872,Z1260,Z1260⟩,⟨(R u106 Z2182 106),Z5435,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3010 106),(R Z6312 u85 85),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z459,Z4008,(R Z7567 u94 94),Z459⟩,⟨(R Z1418 u60 60),(R Z4998 u76 76),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2368,Z5548,Z2368,Z2368⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z6639 u40 40) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4385,(R Z7685 u118 118),(R u79 Z660 79)⟩,⟨(R u106 Z1749 106),Z5107,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5712,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3375,Z6840,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R Z7014 u70 70) u118 118),(R u1 Z44 1)⟩,⟨Z961,(R Z4778 u84 84),(R (R Z7819 u40 40) u104 104),Z961⟩,⟨(R Z1945 u40 40),(R Z5257 u84 84),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2880 u40 40),Z6028,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z302 15),Z3773,(R (R Z7336 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1294,(R Z4917 u76 76),Z1294,Z1294⟩,⟨Z2210,Z5467,Z2210,Z2210⟩,⟨(R u124 Z3099 124),Z6456,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z502,(R Z4084 u76 76),(R Z7595 u118 118),Z502⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5018 u76 76),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u106 Z2387 106),Z5577,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3254 127),(R Z6693 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,Z4524,(R (R Z7707 u94 94) u108 108),Z710⟩,⟨Z1800,Z5138,Z1800,Z1800⟩,⟨(R u49 Z2598 49),Z5739,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,(R Z6872 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R (R Z7034 u70 70) u118 118),(R u65 Z126 65)⟩,⟨(R Z1044 u22 22),Z4814,(R (R Z7846 u108 108) u118 118),(R Z1044 u22 22)⟩,⟨Z2015,(R Z5279 u84 84),Z2015,Z2015⟩,⟨(R u49 Z2932 49),(R (R Z6084 u70 70) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R (R Z7382 u40 40) u104 104),(R u79 Z346 79)⟩,⟨(R u82 Z1334 82),(R Z4952 u76 76),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R Z2266 u42 42) u60 60),Z5500,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u63 Z3136 63),(R (R Z6526 u94 94) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4149,(R Z7626 u108 108),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5051 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5611,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6744,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4576,(R (R Z7730 u94 94) u118 118),(R u15 Z741 15)⟩,⟨Z1832,Z5160,Z1832,Z1832⟩,⟨Z2663,Z5774,Z2663,Z2663⟩,⟨Z3500,(R (R Z6927 u70 70) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z161,Z3701,Z7114,Z161⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4849,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2112 106),(R Z5307 u84 84),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2988 u42 42) u60 60),(R Z6164 u118 118),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u1 Z415 1),Z3878,(R (R Z7459 u85 85) u118 118),(R u1 Z415 1)⟩,⟨Z1388,(R Z4973 u76 76),Z1388,Z1388⟩,⟨Z2341,Z5523,Z2341,Z2341⟩,⟨Z3185,(R Z6584 u108 108),Z3185,Z3185⟩⟩,⟨⟨Z591,(R Z4219 u84 84),(R Z7655 u108 108),Z591⟩,⟨(R Z1655 u94 94),Z5088,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2513 49),Z5662,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3324,Z6815,Z3324,Z3324⟩⟩,⟨⟨Z758,Z4720,(R (R Z7753 u40 40) u104 104),Z758⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5211 u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2719 49),Z5807,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R (R Z6969 u70 70) u118 118),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z6997 u70 70),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4757,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,(R Z5236 u84 84),Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z5968,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3756,(R (R Z7154 u40 40) u104 104),(R (R Z244 u70 70) u85 85)⟩,⟨Z1267,Z4902,Z1267,Z1267⟩,⟨(R (R u106 Z2186 106) u108 108),Z5442,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3035 63),(R Z6348 u85 85),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z470,Z4028,Z7574,Z470⟩,⟨(R u124 Z1427 124),(R Z5003 u76 76),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2374 u42 42),Z5554,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3234 63),(R (R (R Z6645 u40 40) u104 104) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z679,Z4432,(R Z7691 u94 94),Z679⟩,⟨Z1761,Z5112,Z1761,Z1761⟩,⟨(R u49 Z2546 49),Z5717,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z6846 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3633,(R (R (R Z7018 u40 40) u70 70) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4783 u84 84),(R (R (R Z7823 u40 40) u104 104) u108 108),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5262 u84 84),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6052 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3799,(R (R Z7348 u94 94) u108 108),(R u15 Z314 15)⟩,⟨Z1301,(R (R Z4923 u76 76) u84 84),Z1301,Z1301⟩,⟨Z2229,Z5473,Z2229,Z2229⟩,⟨(R u124 Z3112 124),Z6472,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4092 u76 76),(R (R Z7605 u40 40) u104 104),(R Z506 u76 76)⟩,⟨Z1501,(R Z5024 u76 76),Z1501,Z1501⟩,⟨(R u106 Z2392 106),Z5583,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3258 127),(R (R Z6716 u70 70) u85 85),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4537,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R (R Z721 u70 70) u94 94)⟩,⟨Z1812,Z5143,Z1812,Z1812⟩,⟨(R u113 Z2621 113),Z5744,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3451,(R (R Z6876 u108 108) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R Z7063 u108 108),(R u65 Z130 65)⟩,⟨Z1049,Z4818,(R Z7852 u118 118),Z1049⟩,⟨(R Z2027 u104 104),(R Z5284 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6112 u85 85),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3843,(R (R (R Z7416 u40 40) u85 85) u104 104),(R Z375 u40 40)⟩,⟨Z1349,(R Z4956 u76 76),Z1349,Z1349⟩,⟨Z2316,Z5507,Z2316,Z2316⟩,⟨(R u127 Z3151 127),Z6536,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z569,Z4176,(R Z7634 u94 94),Z569⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5059 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2476 u40 40),Z5617,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6768 u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4588,(R Z7736 u108 108),(R u79 Z745 79)⟩,⟨(R Z1840 u40 40),Z5171,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z2671 u60 60),Z5779,(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3508,(R (R Z6934 u70 70) u85 85),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z174,Z3716,(R (R (R Z7121 u40 40) u94 94) u104 104),Z174⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4854,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2119 106),Z5419,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u124 Z2992 124),(R Z6252 u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z424 1),Z3885,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R u1 Z424 1)⟩,⟨Z1393,(R Z4978 u76 76),Z1393,Z1393⟩,⟨Z2345,Z5532,Z2345,Z2345⟩,⟨Z3196,(R (R Z6604 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R Z4240 u84 84),(R (R (R Z7668 u40 40) u104 104) u108 108),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5093,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2522 49),Z5669,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3328,(R (R Z6822 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),(R Z4737 u76 76),(R (R Z7761 u108 108) u118 118),(R u15 Z762 15)⟩,⟨Z1894,(R Z5217 u84 84),Z1894,Z1894⟩,⟨Z2755,Z5813,Z2755,Z2755⟩,⟨Z3555,(R (R Z6977 u70 70) u108 108),Z3555,Z3555⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37487 ok37487)
